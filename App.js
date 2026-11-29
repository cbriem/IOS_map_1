// App.js — "Where in Pittsburgh am I?" (home screen: "Where in Pgh")
// Author: Christopher Briem
// Identifies the Pittsburgh neighborhood or Allegheny County municipality
// the phone is currently in, using a bundled GeoJSON boundary file.

import { useEffect, useMemo, useRef, useState } from 'react';
import {
  StyleSheet, Text, View, Pressable, ActivityIndicator, Linking, SafeAreaView,
  Animated, Modal, SectionList, Alert,
} from 'react-native';
import { StatusBar } from 'expo-status-bar';
import * as Location from 'expo-location';
import * as Haptics from 'expo-haptics';
import AsyncStorage from '@react-native-async-storage/async-storage';
import MapView, { Polygon, Marker } from 'react-native-maps';
import * as turf from '@turf/turf';

// GeoJSON exported from R (st_write ... "boundaries.json").
// Each feature needs properties: name, type ("Municipality" or "Pittsburgh neighborhood").
import boundaries from './assets/boundaries.json';

const NEAR_MISS_METERS = 300;   // outside every polygon but close (bridges, rivers)
const MIN_BORDER_METERS = 30;   // floor for the "near the border" test
const BBOX_PAD_DEG = 0.01;      // ~1 km search window for candidate polygons
const VISIT_MAX_ACCURACY = 65;  // only count a visit when GPS is at least this good (meters)
const CONFIRM_FIXES = 2;        // consecutive readings needed before announcing a new place
const STORAGE_KEY = 'visited-v1';

const GOLD = '#FFB81C';
const BLACK = '#000000';
const INK = '#1F1F1F';
const MUTED = '#6B6B6B';
const PAPER = '#FFFFFF';

// ---------- geometry helpers ----------

function prepare(fc) {
  return fc.features.map((f) => ({ feature: f, bbox: turf.bbox(f) }));
}

function inBbox([lng, lat], [minX, minY, maxX, maxY], pad = 0) {
  return lng >= minX - pad && lng <= maxX + pad && lat >= minY - pad && lat <= maxY + pad;
}

// Shortest distance (meters) from a point to a polygon's boundary.
function distanceToBoundary(pt, feature) {
  const lines = turf.polygonToLine(feature);
  const list = lines.type === 'FeatureCollection' ? lines.features : [lines];
  let min = Infinity;
  for (const l of list) {
    const parts = l.geometry.type === 'MultiLineString'
      ? l.geometry.coordinates.map((c) => turf.lineString(c))
      : [l];
    for (const part of parts) {
      min = Math.min(min, turf.pointToLineDistance(pt, part, { units: 'meters' }));
    }
  }
  return min;
}

// Returns { status: 'inside' | 'river' | 'near' | 'outside', feature, neighbors[], nearest? }
function locate(prepared, coords) {
  const xy = [coords.longitude, coords.latitude];
  const pt = turf.point(xy);
  const radius = Math.max(coords.accuracy ?? 0, MIN_BORDER_METERS);

  const contains = (p) => inBbox(xy, p.bbox) && turf.booleanPointInPolygon(pt, p.feature);
  const isType = (p, t) => p.feature.properties.type === t;

  const candidates = prepared.filter((p) => inBbox(xy, p.bbox, BBOX_PAD_DEG));
  // The whole-city polygon is only a fallback for river areas no neighborhood covers.
  const cityShell = candidates.find((p) => isType(p, 'Pittsburgh city'));
  const areas = candidates.filter((p) => p !== cityShell);

  // Municipalities are checked first so the few tiny slivers where the city's
  // neighborhood lines and the Census municipal lines disagree resolve consistently.
  const match =
    areas.find((p) => isType(p, 'Municipality') && contains(p)) ||
    areas.find((p) => isType(p, 'Pittsburgh neighborhood') && contains(p));

  const others = areas
    .filter((p) => p !== match)
    .map((p) => ({ feature: p.feature, d: distanceToBoundary(pt, p.feature) }))
    .sort((a, b) => a.d - b.d);

  if (match) {
    // Neighbors whose boundary falls inside the GPS uncertainty circle
    const neighbors = others.filter((o) => o.d <= radius).map((o) => o.feature.properties.name);
    return { status: 'inside', feature: match.feature, neighbors };
  }
  if (cityShell && contains(cityShell)) {
    const nearest = others.find((o) => isType(o, 'Pittsburgh neighborhood'))
      ?.feature.properties.name;
    return { status: 'river', feature: cityShell.feature, neighbors: [], nearest };
  }
  if (others.length && others[0].d <= NEAR_MISS_METERS) {
    return { status: 'near', feature: others[0].feature, neighbors: [] };
  }
  return { status: 'outside', feature: null, neighbors: [] };
}

// GeoJSON [lng, lat] rings -> react-native-maps polygons
const toLatLng = (ring) => ring.map(([lng, lat]) => ({ latitude: lat, longitude: lng }));

function mapPolygons(feature) {
  const g = feature.geometry;
  const polys = g.type === 'Polygon' ? [g.coordinates] : g.type === 'MultiPolygon' ? g.coordinates : [];
  return polys.map(([outer, ...holes]) => ({
    coordinates: toLatLng(outer),
    holes: holes.map(toLatLng),
  }));
}

function describeType({ type, kind }) {
  if (type === 'Pittsburgh neighborhood') return 'Neighborhood in the City of Pittsburgh';
  if (type === 'Pittsburgh city') return 'On a river or bridge within city limits';
  return `${kind ?? 'Municipality'} in Allegheny County`; // Borough, Township, City, Municipality
}

const placeKey = (f) => `${f.properties.type}:${f.properties.name}`;

function formatDate(iso) {
  return new Date(iso).toLocaleDateString(undefined, { year: 'numeric', month: 'short', day: 'numeric' });
}

// ---------- app ----------

export default function App() {
  const prepared = useMemo(() => prepare(boundaries), []);

  // Full checklist of places, for the "Your places" screen
  const allPlaces = useMemo(() => {
    const byType = (t) => boundaries.features
      .filter((f) => f.properties.type === t)
      .map((f) => ({ key: placeKey(f), name: f.properties.name, kind: f.properties.kind }))
      .sort((a, b) => a.name.localeCompare(b.name));
    return { hoods: byType('Pittsburgh neighborhood'), munis: byType('Municipality') };
  }, []);

  const [permission, setPermission] = useState('pending'); // pending | granted | denied
  const [coords, setCoords] = useState(null);   // live phone position
  const [pinned, setPinned] = useState(null);   // a spot the person tapped on the map
  const [refreshing, setRefreshing] = useState(false);
  const [visited, setVisited] = useState({});   // placeKey -> ISO date of first visit
  const [showPlaces, setShowPlaces] = useState(false);
  const [banner, setBanner] = useState(null);   // { title, sub }

  const mapRef = useRef(null);
  const visitedRef = useRef({});
  const visitedLoaded = useRef(false);
  const confirmedKey = useRef(null);            // last place announced/settled
  const pending = useRef({ key: null, count: 0 });
  const bannerAnim = useRef(new Animated.Value(0)).current;

  // ----- location -----
  useEffect(() => {
    let sub;
    (async () => {
      const { status } = await Location.requestForegroundPermissionsAsync();
      if (status !== 'granted') {
        setPermission('denied');
        return;
      }
      setPermission('granted');
      sub = await Location.watchPositionAsync(
        { accuracy: Location.Accuracy.High, distanceInterval: 20 },
        (loc) => setCoords(loc.coords),
      );
    })();
    return () => sub?.remove();
  }, []);

  // ----- saved visits (stored only on this phone) -----
  useEffect(() => {
    AsyncStorage.getItem(STORAGE_KEY)
      .then((raw) => {
        const saved = raw ? JSON.parse(raw) : {};
        visitedRef.current = saved;
        setVisited(saved);
      })
      .catch(() => {})
      .finally(() => { visitedLoaded.current = true; });
  }, []);

  function saveVisits(next) {
    visitedRef.current = next;
    setVisited(next);
    AsyncStorage.setItem(STORAGE_KEY, JSON.stringify(next)).catch(() => {});
  }

  // Returns true if this is the first visit to the place
  function recordVisit(feature, accuracy) {
    if (!visitedLoaded.current || (accuracy ?? 999) > VISIT_MAX_ACCURACY) return false;
    const key = placeKey(feature);
    if (visitedRef.current[key]) return false;
    saveVisits({ ...visitedRef.current, [key]: new Date().toISOString() });
    return true;
  }

  function resetVisits() {
    Alert.alert('Clear your places?', 'This removes every visit recorded on this phone.', [
      { text: 'Cancel', style: 'cancel' },
      { text: 'Clear places', style: 'destructive', onPress: () => saveVisits({}) },
    ]);
  }

  // ----- results -----
  const liveResult = useMemo(() => (coords ? locate(prepared, coords) : null), [coords, prepared]);
  const shownCoords = pinned ?? coords;
  const result = useMemo(
    () => (pinned ? locate(prepared, pinned) : liveResult),
    [pinned, liveResult, prepared],
  );

  // ----- boundary-crossing alerts and visit recording (live position only) -----
  useEffect(() => {
    if (!liveResult || liveResult.status !== 'inside') return; // rivers and edges don't change place
    const feature = liveResult.feature;
    const key = placeKey(feature);

    if (key === confirmedKey.current) {
      pending.current = { key: null, count: 0 };
      recordVisit(feature, coords?.accuracy); // in case the first reading was too fuzzy to count
      return;
    }

    // Require a couple of agreeing readings so GPS jitter at a border doesn't flip-flop
    const p = pending.current;
    pending.current = p.key === key ? { key, count: p.count + 1 } : { key, count: 1 };
    const isFirstFix = confirmedKey.current === null;
    if (!isFirstFix && pending.current.count < CONFIRM_FIXES) return;

    confirmedKey.current = key;
    pending.current = { key: null, count: 0 };
    const firstVisit = recordVisit(feature, coords?.accuracy);
    if (!isFirstFix) announce(feature, firstVisit);
  }, [liveResult]);

  function announce(feature, firstVisit) {
    Haptics.notificationAsync(Haptics.NotificationFeedbackType.Success).catch(() => {});
    setBanner({
      title: `Welcome to ${feature.properties.name}`,
      sub: firstVisit ? 'First visit, added to your places' : describeType(feature.properties),
    });
    bannerAnim.setValue(0);
    Animated.sequence([
      Animated.timing(bannerAnim, { toValue: 1, duration: 250, useNativeDriver: true }),
      Animated.delay(3500),
      Animated.timing(bannerAnim, { toValue: 0, duration: 400, useNativeDriver: true }),
    ]).start(({ finished }) => finished && setBanner(null));
  }

  // ----- map behavior -----
  useEffect(() => {
    if (coords && !pinned && mapRef.current) {
      mapRef.current.animateToRegion({
        latitude: coords.latitude,
        longitude: coords.longitude,
        latitudeDelta: 0.03,
        longitudeDelta: 0.03,
      }, 400);
    }
  }, [coords?.latitude, coords?.longitude, pinned]);

  function onMapPress(e) {
    const { latitude, longitude } = e.nativeEvent.coordinate;
    Haptics.selectionAsync().catch(() => {});
    setPinned({ latitude, longitude, accuracy: 0 });
  }

  async function checkAgain() {
    setRefreshing(true);
    try {
      const loc = await Location.getCurrentPositionAsync({ accuracy: Location.Accuracy.Highest });
      setCoords(loc.coords);
    } finally {
      setRefreshing(false);
    }
  }

  const hoodsVisited = allPlaces.hoods.filter((p) => visited[p.key]).length;
  const munisVisited = allPlaces.munis.filter((p) => visited[p.key]).length;

  // ----- screens -----
  if (permission === 'denied') {
    return (
      <SafeAreaView style={styles.centered}>
        <Text style={styles.title}>Location is turned off for this app</Text>
        <Text style={styles.body}>
          Allow location access in Settings so the app can tell you which neighborhood or
          municipality you're in.
        </Text>
        <Pressable style={styles.button} onPress={() => Linking.openSettings()}>
          <Text style={styles.buttonText}>Open Settings</Text>
        </Pressable>
      </SafeAreaView>
    );
  }

  return (
    <View style={styles.container}>
      <StatusBar style="dark" />

      <MapView
        ref={mapRef}
        style={styles.map}
        showsUserLocation
        onPress={onMapPress}
        initialRegion={{ latitude: 40.4406, longitude: -79.9959, latitudeDelta: 0.3, longitudeDelta: 0.3 }}
      >
        {result?.feature &&
          mapPolygons(result.feature).map((p, i) => (
            <Polygon
              key={`${result.feature.properties.name}-${i}`}
              coordinates={p.coordinates}
              holes={p.holes}
              fillColor="rgba(255,184,28,0.28)"
              strokeColor={BLACK}
              strokeWidth={2}
            />
          ))}
        {pinned && <Marker coordinate={pinned} pinColor={GOLD} />}
      </MapView>

      {banner && (
        <Animated.View
          pointerEvents="none"
          style={[styles.banner, {
            opacity: bannerAnim,
            transform: [{ translateY: bannerAnim.interpolate({ inputRange: [0, 1], outputRange: [-20, 0] }) }],
          }]}
        >
          <Text style={styles.bannerTitle}>{banner.title}</Text>
          <Text style={styles.bannerSub}>{banner.sub}</Text>
        </Animated.View>
      )}

      <View style={styles.sheet}>
        <View style={styles.goldBar} />
        {!result ? (
          <View style={styles.row}>
            <ActivityIndicator color={INK} />
            <Text style={[styles.body, { marginLeft: 10 }]}>Finding your location…</Text>
          </View>
        ) : result.status === 'outside' ? (
          <>
            <Text style={styles.name}>Outside Allegheny County</Text>
            <Text style={styles.body}>This app covers Pittsburgh's neighborhoods and the county's municipalities.</Text>
          </>
        ) : (
          <>
            <Text style={styles.lead}>
              {pinned
                ? (result.status === 'near' ? 'That spot is closest to' : 'That spot is in')
                : (result.status === 'near' ? 'Closest to' : "You're in")}
            </Text>
            <Text style={styles.name} adjustsFontSizeToFit numberOfLines={2}>
              {result.feature.properties.name}
            </Text>
            <Text style={styles.type}>{describeType(result.feature.properties)}</Text>
            {result.status === 'river' && result.nearest && (
              <Text style={styles.note}>Nearest neighborhood: {result.nearest}</Text>
            )}
            {result.status === 'near' && (
              <Text style={styles.note}>This may be a bridge or river, just outside its boundary.</Text>
            )}
            {result.neighbors.length > 0 && (
              <Text style={styles.note}>
                Close to the border with {result.neighbors.join(' and ')}
              </Text>
            )}
          </>
        )}

        {shownCoords && (
          <View style={styles.footer}>
            <Text style={styles.coords}>
              {shownCoords.latitude.toFixed(5)}, {shownCoords.longitude.toFixed(5)}
              {shownCoords.accuracy ? `  (±${Math.round(shownCoords.accuracy)} m)` : ''}
            </Text>
            {pinned ? (
              <Pressable style={styles.button} onPress={() => setPinned(null)}>
                <Text style={styles.buttonText}>Back to me</Text>
              </Pressable>
            ) : (
              <Pressable style={styles.button} onPress={checkAgain} disabled={refreshing}>
                <Text style={styles.buttonText}>{refreshing ? 'Checking…' : 'Check again'}</Text>
              </Pressable>
            )}
          </View>
        )}

        {!pinned && coords && (
          <Text style={styles.hint}>Tap anywhere on the map to look up that spot.</Text>
        )}

        <Pressable style={styles.progress} onPress={() => setShowPlaces(true)}>
          <Text style={styles.progressTitle}>Your places</Text>
          <Text style={styles.progressText}>
            {hoodsVisited} of {allPlaces.hoods.length} neighborhoods, {munisVisited} of {allPlaces.munis.length} municipalities
          </Text>
        </Pressable>

        <Text style={styles.credit}>
          Where in Pittsburgh am I? by Christopher Briem. Boundaries: City of Pittsburgh
          Department of City Planning and U.S. Census Bureau.
        </Text>
      </View>

      <PlacesModal
        visible={showPlaces}
        onClose={() => setShowPlaces(false)}
        onReset={resetVisits}
        places={allPlaces}
        visited={visited}
        hoodsVisited={hoodsVisited}
        munisVisited={munisVisited}
      />
    </View>
  );
}

// ---------- "Your places" checklist ----------

function PlacesModal({ visible, onClose, onReset, places, visited, hoodsVisited, munisVisited }) {
  const sections = [
    { title: `Pittsburgh neighborhoods: ${hoodsVisited} of ${places.hoods.length}`, data: places.hoods },
    { title: `Allegheny County municipalities: ${munisVisited} of ${places.munis.length}`, data: places.munis },
  ];
  return (
    <Modal visible={visible} animationType="slide" presentationStyle="pageSheet" onRequestClose={onClose}>
      <View style={styles.modal}>
        <View style={styles.modalHeader}>
          <Pressable onPress={onReset} hitSlop={10}>
            <Text style={styles.resetText}>Clear</Text>
          </Pressable>
          <Text style={styles.modalTitle}>Your places</Text>
          <Pressable onPress={onClose} hitSlop={10}>
            <Text style={styles.doneText}>Done</Text>
          </Pressable>
        </View>
        <SectionList
          sections={sections}
          keyExtractor={(item) => item.key}
          stickySectionHeadersEnabled
          renderSectionHeader={({ section }) => (
            <Text style={styles.sectionHeader}>{section.title}</Text>
          )}
          renderItem={({ item }) => {
            const when = visited[item.key];
            return (
              <View style={styles.placeRow}>
                <View style={[styles.check, when && styles.checkOn]}>
                  {when && <Text style={styles.checkMark}>✓</Text>}
                </View>
                <View style={{ flex: 1 }}>
                  <Text style={[styles.placeName, !when && styles.placeNameOff]}>{item.name}</Text>
                  <Text style={styles.placeMeta}>
                    {[item.kind, when && `Visited ${formatDate(when)}`].filter(Boolean).join(', ')}
                  </Text>
                </View>
              </View>
            );
          }}
        />
      </View>
    </Modal>
  );
}

const styles = StyleSheet.create({
  container: { flex: 1, backgroundColor: PAPER },
  map: { flex: 1 },
  sheet: {
    backgroundColor: PAPER,
    paddingHorizontal: 24,
    paddingTop: 20,
    paddingBottom: 34,
    borderTopLeftRadius: 20,
    borderTopRightRadius: 20,
    marginTop: -20,
  },
  goldBar: { width: 44, height: 6, backgroundColor: GOLD, borderRadius: 3, marginBottom: 16 },
  lead: { fontSize: 16, color: MUTED },
  name: { fontSize: 38, fontWeight: '800', color: INK, letterSpacing: -0.5, marginTop: 2 },
  type: { fontSize: 17, color: INK, marginTop: 4 },
  note: { fontSize: 15, color: INK, marginTop: 12, paddingLeft: 10, borderLeftWidth: 3, borderLeftColor: GOLD },
  body: { fontSize: 16, color: MUTED, lineHeight: 22 },
  row: { flexDirection: 'row', alignItems: 'center' },
  footer: { flexDirection: 'row', alignItems: 'center', justifyContent: 'space-between', marginTop: 20 },
  coords: { fontSize: 13, color: MUTED, fontVariant: ['tabular-nums'], flexShrink: 1, marginRight: 8 },
  button: { backgroundColor: BLACK, paddingVertical: 12, paddingHorizontal: 18, borderRadius: 12 },
  buttonText: { color: GOLD, fontSize: 16, fontWeight: '700' },
  hint: { fontSize: 13, color: MUTED, marginTop: 10 },
  progress: {
    marginTop: 16, paddingVertical: 12, paddingHorizontal: 14,
    borderRadius: 12, borderWidth: 1, borderColor: '#E4E1D8',
  },
  progressTitle: { fontSize: 15, fontWeight: '700', color: INK },
  progressText: { fontSize: 13, color: MUTED, marginTop: 2, fontVariant: ['tabular-nums'] },
  credit: { fontSize: 11, color: MUTED, lineHeight: 15, marginTop: 14 },
  banner: {
    position: 'absolute', top: 60, left: 16, right: 16,
    backgroundColor: BLACK, borderRadius: 14, paddingVertical: 12, paddingHorizontal: 16,
  },
  bannerTitle: { color: GOLD, fontSize: 17, fontWeight: '800' },
  bannerSub: { color: PAPER, fontSize: 13, marginTop: 2 },
  modal: { flex: 1, backgroundColor: PAPER },
  modalHeader: {
    flexDirection: 'row', justifyContent: 'space-between', alignItems: 'center',
    paddingHorizontal: 20, paddingVertical: 16, borderBottomWidth: 1, borderBottomColor: '#E4E1D8',
  },
  modalTitle: { fontSize: 17, fontWeight: '700', color: INK },
  doneText: { fontSize: 17, fontWeight: '700', color: INK },
  resetText: { fontSize: 17, color: '#B3261E' },
  sectionHeader: {
    backgroundColor: '#F4F2EC', color: INK, fontSize: 13, fontWeight: '700',
    paddingHorizontal: 20, paddingVertical: 8,
  },
  placeRow: { flexDirection: 'row', alignItems: 'center', paddingHorizontal: 20, paddingVertical: 10 },
  check: {
    width: 24, height: 24, borderRadius: 12, borderWidth: 1.5, borderColor: '#C9C6BC',
    marginRight: 12, alignItems: 'center', justifyContent: 'center',
  },
  checkOn: { backgroundColor: GOLD, borderColor: GOLD },
  checkMark: { color: BLACK, fontSize: 14, fontWeight: '800' },
  placeName: { fontSize: 16, color: INK },
  placeNameOff: { color: MUTED },
  placeMeta: { fontSize: 12, color: MUTED, marginTop: 1 },
  centered: { flex: 1, justifyContent: 'center', padding: 28, backgroundColor: PAPER },
  title: { fontSize: 24, fontWeight: '800', color: INK, marginBottom: 10 },
});
