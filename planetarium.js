{
const A = window.Astronomy, $ = i => document.getElementById(i), PI = Math.PI, RAD = PI / 180, MIN = 6e4, HOUR = 36e5;
const calm = matchMedia('(prefers-reduced-motion: reduce)').matches;
const esc = s => String(s).replace(/[&<>"']/g, c => `&#${c.charCodeAt(0)};`);
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const mod = v => ((v % 360) + 360) % 360;
const turn = (a, b) => mod(b - a + 180) - 180;
const store = { get(k) { try { return JSON.parse(localStorage.getItem(k)); } catch { return null; } }, set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch {} } };
const eqVec = (ra, de) => [Math.cos(de * RAD) * Math.cos(ra * RAD), Math.cos(de * RAD) * Math.sin(ra * RAD), Math.sin(de * RAD)];

/* ---------- state ---------- */
const canvas = $('sky'), ctx = canvas.getContext('2d');
let W = 0, H = 0, dpr = 1, cx = 0, cy = 0;
let place, obs, now = Date.now(), t = now, live = true, night, rot, sunPos, bodies = [];
let view = { az: 180, alt: 35, fov: 100 }, flight = null, running = false, dirty = true;
let stars = [], cons = [], haze = [], conById = {}, index = [];
let tour = [], step = -1, sel = null, mode = 'tour', auto = false, autoTimer = 0;
const deviceTz = Intl.DateTimeFormat().resolvedOptions().timeZone;
let nightDate = null, guessed = false, forcedDark = false;
const LAYERS = [['lines', '星座線', true], ['names', '名前', true], ['haze', '天の川', true], ['grid', '高度と方位の目盛り', false], ['day', '昼の光と薄明', true], ['red', '赤いライト（暗さに慣れた目を保つ）', false], ['voice', '自動再生のとき音声で読み上げる', 'speechSynthesis' in window]];
const layers = Object.fromEntries(LAYERS.map(l => [l[0], l[2]]));

/* ---------- time and place ---------- */
const fmt = (ms, o) => new Intl.DateTimeFormat('ja-JP', { timeZone: place.tz, ...o }).format(ms);
const clock = ms => fmt(ms, { hour: 'numeric', minute: '2-digit' });
const tzOffset = (ms, tz) => {
  const p = Object.fromEntries(new Intl.DateTimeFormat('en-US', { timeZone: tz, hourCycle: 'h23', year: 'numeric', month: 'numeric', day: 'numeric', hour: 'numeric', minute: 'numeric', second: 'numeric' }).formatToParts(ms).map(x => [x.type, +x.value]));
  return Date.UTC(p.year, p.month - 1, p.day, p.hour, p.minute, p.second) - Math.floor(ms / 1000) * 1000;
};
const ymd = ms => new Date(ms + tzOffset(ms, place.tz)).toISOString().slice(0, 10); // already shifted to local time
const localTime = (date, h) => { const u = Date.parse(date + 'T00:00:00Z') + h * HOUR; return u - tzOffset(u - tzOffset(u, place.tz), place.tz); };

function guessPlace() {
  const tz = TZ_ALIAS[deviceTz] || deviceTz;
  const main = { 'Asia/Kolkata': 'デリー', 'America/New_York': 'ニューヨーク', 'America/Los_Angeles': 'ロサンゼルス', 'America/Chicago': 'シカゴ', 'Asia/Tokyo': '東京', 'Europe/Oslo': 'オスロ' }[tz];
  const hit = CITIES.find(c => c.name === main) || CITIES.find(c => c.tz === tz);
  if (hit) return hit;
  const lon = -new Date().getTimezoneOffset() / 4;
  return CITIES.reduce((a, b) => Math.abs(b.lon - lon) < Math.abs(a.lon - lon) ? b : a);
}

const rotAt = ms => A.Rotation_EQJ_HOR(A.MakeTime(new Date(ms)), obs).rot;
const spin = (r, v) => [r[0][0] * v[0] + r[1][0] * v[1] + r[2][0] * v[2], r[0][1] * v[0] + r[1][1] * v[1] + r[2][1] * v[2], r[0][2] * v[0] + r[1][2] * v[1] + r[2][2] * v[2]];
const toAltAz = h => ({ az: mod(Math.atan2(-h[1], h[0]) / RAD), alt: Math.asin(clamp(h[2], -1, 1)) / RAD });
const bodyVec = (name, ms) => { const e = A.Equator(name, A.MakeTime(new Date(ms)), obs, false, true); return [e.vec.x / e.dist, e.vec.y / e.dist, e.vec.z / e.dist]; };
const vecOf = (o, ms) => o.body ? bodyVec(o.body, ms) : o.v;
const where = (o, ms) => toAltAz(spin(rotAt(ms), vecOf(o, ms)));
const sunAlt = ms => where({ body: 'Sun' }, ms).alt;

function findNight(ms) {
  const T = x => A.MakeTime(new Date(x)), time = r => r && r.date.getTime();
  let set, rise;
  if (sunAlt(ms) < -.833) { set = time(A.SearchRiseSet('Sun', obs, -1, T(ms), -1.2)); rise = time(A.SearchRiseSet('Sun', obs, 1, T(ms), 1.2)); }
  else { set = time(A.SearchRiseSet('Sun', obs, -1, T(ms), 1.2)); rise = set && time(A.SearchRiseSet('Sun', obs, 1, T(set + MIN), 1.2)); }
  const polar = !set || !rise || rise - set > 23.5 * HOUR;
  if (polar) { const mid = A.SearchHourAngle('Sun', obs, 12, T(ms - 6 * HOUR), 1).time.date.getTime(); set = mid - 9 * HOUR; rise = mid + 9 * HOUR; }
  const from = Math.floor((set - 40 * MIN) / MIN) * MIN, to = Math.ceil((rise + 40 * MIN) / MIN) * MIN;
  const S = Array.from({ length: 121 }, (_, i) => { const m = from + (to - from) * i / 120; return [m, sunAlt(m)]; });
  const low = S.reduce((a, b) => b[1] < a[1] ? b : a);
  const cross = (lim, back) => {
    if (S[0][1] < lim && !back) return from;
    if (S[120][1] < lim && back) return to;
    const L = back ? [...S].reverse() : S;
    for (let i = 1; i < L.length; i++) if (L[i][1] < lim) { const [a, x] = L[i - 1], [b, y] = L[i]; return a + (b - a) * (lim - x) / (y - x); }
    return null;
  };
  return { set, rise, polar, from, to, S, low, dusk: cross(-13) ?? low[0], dawn: cross(-10, true) ?? low[0], dark: cross(-18), minSun: low[1] };
}

/* ---------- tour ---------- */
const DIRS = ['北', '北東', '東', '南東', '南', '南西', '西', '北西'];
const dir = az => DIRS[Math.round(az / 45) % 8];
const height = alt => alt > 74 ? 'ほぼ真上' : `こぶし約${Math.max(1, Math.round(alt / 10))}つ分の高さ`;
const whereText = p => p.alt > 74 ? height(p.alt) : `${dir(p.az)}の空、${height(p.alt)}`;
const moonInfo = ms => {
  const T = A.MakeTime(new Date(ms)), ph = A.MoonPhase(T), f = A.Illumination('Moon', T).phase_fraction;
  const name = f < .02 ? '新月' : f > .98 ? '満月' : Math.abs(ph - 90) < 7 ? '上弦の月' : Math.abs(ph - 270) < 7 ? '下弦の月' : ph < 90 ? '新月から上弦へ向かう月' : ph < 180 ? '上弦から満月へ向かう月' : ph < 270 ? '満月から下弦へ向かう月' : '下弦から新月へ向かう月';
  return { ph, f, name };
};
const conOf = v => { const s = A.EquatorFromVector(new A.Vector(v[0], v[1], v[2], A.MakeTime(new Date(t)))); return A.Constellation(s.ra, s.dec); };

const bodyName = b => b === 'Sun' ? '太陽' : b === 'Moon' ? MOON.ja : PLANETS[b].ja;

function buildTour() {
  const polarDay = night.minSun > -4;
  let t0 = clamp(now >= night.dusk && now <= night.dawn && live ? now : night.dusk, night.from, night.to);
  const dawn = night.dawn, moon = moonInfo(t0), moonUp = where({ body: 'Moon' }, t0).alt > 0;
  const stops = [], sights = [], seen = new Set();
  for (const [name, min, dusk] of [['Moon', 10, -4], ['Venus', 8, -4], ['Mercury', 5, -5], ['Jupiter', 12, -5], ['Saturn', 14, -8], ['Mars', 14, -8]]) {
    for (let m = t0; m <= night.to; m += 10 * MIN) {
      if (where({ body: name }, m).alt < min || (sunAlt(m) > dusk && !polarDay)) continue;
      const mag = name === 'Moon' ? 0 : A.Illumination(name, A.MakeTime(new Date(m))).mag;
      if (name === 'Moon' && moonInfo(m).f < .015) break;
      stops.push({ kind: 'body', body: name, name: bodyName(name), m, fov: name === 'Moon' ? 40 : 50, mag }); break;
    }
  }
  const pick = (m, n, fresh) => SIGHTS.map(s => ({ s, p: where({ v: eqVec(...s.at) }, m) }))
    .filter(x => !seen.has(x.s.id) && x.p.alt > (fresh ? 24 : 20) && (!fresh || where({ v: eqVec(...x.s.at) }, t0).alt < 20))
    .map(x => ({ ...x, score: x.s.rank + 3 * Math.sin(x.p.alt * RAD) - (moonUp && ['andromeda', 'beehive', 'lmc', 'hercules', 'sagittarius'].includes(x.s.id) ? moon.f * 4 : 0) }))
    .sort((a, b) => b.score - a.score).slice(0, n)
    .forEach(({ s }) => { seen.add(s.id); sights.push({ kind: 'sight', ...s, v: eqVec(...s.at), m }); });
  pick(t0, Math.max(3, 5 - stops.filter(s => s.m === t0).length));
  const mid = Math.min(t0 + 4 * HOUR, dawn - 20 * MIN);
  if (mid > t0 + HOUR) pick(mid, 2, true);
  stops.push(...sights);
  const shower = SHOWERS.map(s => {
    const y = +ymd(night.low[0]).slice(0, 4), best = [y - 1, y, y + 1].map(q => Math.round((Date.UTC(q, s[1] - 1, s[2]) - Date.parse(ymd(night.from))) / 864e5)).sort((a, b) => Math.abs(a) - Math.abs(b))[0];
    return { s, d: best };
  }).filter(x => Math.abs(x.d) <= 3).sort((a, b) => Math.abs(a.d) - Math.abs(b.d))[0];
  if (shower) {
    const v = eqVec(shower.s[3], shower.s[4]); let top = null;
    for (let m = t0; m <= dawn; m += 20 * MIN) { const p = where({ v }, m); if (!top || p.alt > top.alt) top = { ...p, m }; }
    if (top && top.alt > 20) stops.push({ kind: 'shower', name: shower.s[0], short: '流星群', shower: shower.s, days: shower.d, v, con: [shower.s[5]], fov: 80, m: top.m });
  }
  // Walk the stops in time order; within one moment, always turn to the nearest.
  stops.sort((a, b) => a.m - b.m);
  const ordered = []; let az = obs.latitude >= 0 ? 180 : 0;
  while (stops.length) {
    const same = stops.filter(s => s.m === stops[0].m).map(s => [Math.abs(turn(az, where(s, s.m).az)), s]).sort((a, b) => a[0] - b[0])[0][1];
    stops.splice(stops.indexOf(same), 1); az = where(same, same.m).az; ordered.push(same);
  }
  let last = ordered.at(-1)?.m ?? t0; while (last > t0 && sunAlt(last) > -14) last -= 10 * MIN; // finish on a dark sky
  last = Math.max(last, t0);
  tour = [{ kind: 'intro', name: `${place.name}の今夜の空`, m: t0, view: { az: obs.latitude >= 0 ? 180 : 0, alt: 38, fov: 105 } }, ...ordered,
    { kind: 'end', name: 'ここからはご自由に', m: last, view: { az: obs.latitude >= 0 ? 180 : 0, alt: 90, fov: 214 } }];
  drawMarks();
  if (polarDay && layers.day) { layers.day = false; forcedDark = true; drawLayers(); }
}

// 夜の帯の上に、見どころを名前つきのボタンで並べる。重なるときは横にずらし、入りきらなければまとめる
let marks = [];
function drawMarks() {
  const box = $('marks'), wide = box.offsetWidth, G = new Map();
  tour.forEach((s, i) => { if (!s.view) G.set(s.m, [...(G.get(s.m) || []), i]); });
  marks = [...G].map(([m, ids]) => ({ m, ids }));
  const text = g => (tour[g.ids[0]].short || tour[g.ids[0]].name) + (g.ids.length > 1 ? 'ほか' : '');
  ctx.save(); ctx.font = `500 ${W <= 700 ? 13 : 14}px Jost,"Zen Kaku Gothic New","Hiragino Sans","Noto Sans JP",sans-serif`;
  const size = () => marks.reduce((n, g) => n + (g.w = Math.ceil(ctx.measureText(text(g)).width) + 16) + 5, -5);
  while (size() > wide && marks.length > 1) {
    let j = 1; for (let i = 2; i < marks.length; i++) if (marks[i].m - marks[i - 1].m < marks[j].m - marks[j - 1].m) j = i;
    marks[j - 1].ids.push(...marks[j].ids); marks.splice(j, 1);
  }
  ctx.restore();
  let edge = 0; for (const g of marks) { g.at = pct(g.m) / 100 * wide; g.x = Math.max(edge, g.at - g.w / 2); edge = g.x + g.w + 5; }
  edge = wide; for (const g of [...marks].reverse()) { g.x = Math.min(g.x, edge - g.w); edge = g.x - 5; }
  const held = [...box.querySelectorAll('button')].indexOf(document.activeElement);
  box.innerHTML = marks.map(g => `<button data-go="${g.ids[0]}" style="left:${g.x}px;width:${g.w}px" aria-label="${esc(`${clock(g.m)}の${g.ids.map(i => tour[i].name).join('、')}を見る`)}" title="${esc(`${clock(g.m)} ${g.ids.map(i => tour[i].name).join('、')}`)}">${esc(text(g))}</button>`).join('') + `<svg aria-hidden="true">${marks.map(g => `<path d="M${clamp(g.at, g.x + 6, g.x + g.w - 6)} 32L${g.at} 44"/>`).join('')}</svg>`;
  if (held >= 0) box.querySelectorAll('button')[Math.min(held, marks.length - 1)]?.focus();
  lightMark();
}
const lightMark = () => $('marks').querySelectorAll('button').forEach((b, i) => { const on = mode === 'tour' && marks[i].ids.includes(step); b.classList.toggle('on', on); on ? b.setAttribute('aria-current', 'step') : b.removeAttribute('aria-current'); });
$('marks').onclick = e => { const b = e.target.closest('button'); if (b) go(+b.dataset.go); };

function words(s) {
  if (s.kind === 'intro') {
    const mo = moonInfo(s.m), up = where({ body: 'Moon' }, s.m).alt > 0, later = tour.some(x => x.body === 'Moon'), lit = Math.round(mo.f * 100);
    const dark = night.minSun > -4 ? 'この時期、ここでは空が暗くなりません。昼の光を消して、その向こうの星を映しています。'
      : night.polar ? '太陽は一日じゅう地平線の下にあります。'
      : `日の入りは${clock(night.set)}。${night.dark ? `${clock(night.dark)}に空がすっかり暗くなります。` : '今夜は空がすっかり暗くはなりません。'}`;
    const glow = mo.f > .5 && up ? `${lit}%まで照らされた月が出ているので、暗い星は見えにくくなります。` : later ? `月は${lit}%が照らされていて、${up ? 'いま空に出ています。' : 'あとから昇ってきます。'}` : '月明かりのじゃまはありません。';
    return { sub: `${fmt(night.set, { year: 'numeric', month: 'long', day: 'numeric', weekday: 'long' })}の夜`, text: `${dark}${glow}`, tip: guessed ? '場所はタイムゾーンから推測しました。画面の上で変更できます。' : '高さは握りこぶしで測ります。腕をいっぱいに伸ばしたこぶし1つ分が、約10度です。' };
  }
  if (s.kind === 'end') return { sub: night.polar ? '' : `日の出は${clock(night.rise)}`, text: '地平線を縁にして、空全体を一度に映しています。ドラッグで見回し、星や名前をタップすると、昇る時刻と沈む時刻がわかります。下の帯を動かすと、夜の時間が進みます。', tip: '外に出たら、目が暗さに慣れるまで20分ほど待ちましょう。「表示」の赤いライトなら、慣れた目を保ちやすくなります。' };
  const p = where(s, s.m), look = whereText(p);
  if (s.body === 'Moon') {
    const mo = moonInfo(s.m), d = Math.round(A.Equator('Moon', A.MakeTime(new Date(s.m)), obs, true, true).dist * 149597.8707);
    return { look, text: `今夜は${mo.name}で、${Math.round(mo.f * 100)}%が照らされています。距離は約${Math.floor(d / 10)}万${d % 10 ? `${d % 10}000` : ''}kmです。${mo.f > .9 ? '正面から光が当たるためクレーターの影は消え、かわりに、昔の溶岩が広がった暗い平原が目立ちます。' : '明るい側と暗い側の境目に注目しましょう。太陽が低く、クレーターの影が長く伸びています。'}`, tip: mo.f > .9 ? 'ティコというクレーターから、明るい筋が四方に伸びています。双眼鏡で見えます。' : '双眼鏡があれば、境目に並ぶクレーターが見えます。' };
  }
  if (s.body) {
    const il = A.Illumination(s.body, A.MakeTime(new Date(s.m))), min = Math.round(il.geo_dist * 8.317);
    const extra = s.body === 'Saturn' ? `今夜、環は${Math.round(Math.abs(il.ring_tilt))}度傾いて見えます。` : '';
    return { look, text: `${PLANETS[s.body].text}${extra}今夜見える光は、約${min}分前に出たものです。`, tip: PLANETS[s.body].tip };
  }
  if (s.kind === 'shower') {
    const [, , , , , c, zhr, parent] = s.shower, mo = moonInfo(s.m), mUp = where({ body: 'Moon' }, s.m).alt > 0;
    const whenIs = s.days === 0 ? '今夜ごろに' : s.days > 0 ? `${s.days}日後に` : `${-s.days}日前に`;
    return { look, text: `${whenIs}もっとも活発に${s.days < 0 ? 'なった' : 'なる'}流星群です。流れ星は、${conById[c].name}のこのあたりから飛び出すように見えます。もとになっているちりの出どころは、${parent}です。理想的な空なら最盛期に1時間あたり約${zhr}個ですが、実際に見える数はずっと少なくなります。`, tip: mo.f > .5 && mUp ? '暗い流れ星は月明かりに隠れます。月が直接見えない場所で、月と反対側の空を見ましょう。' : '寝転んで、空をできるだけ広くながめましょう。望遠鏡はいりません。' };
  }
  return { look, text: s.text, tip: s.tip };
}

function go(i, instant) {
  step = clamp(i, 0, tour.length - 1); mode = 'tour'; const s = tour[step]; sel = s.v || s.body ? s : null;
  live = s.m === now; closeSheets(); setRun(false);
  const p = s.view || where(s, s.m), target = s.view ? { ...s.view } : { az: p.az, alt: clamp(p.alt, 12, 88), fov: s.fov };
  drawPanel(); layout(); fly(target, s.m, instant ? 0 : 1); if (auto) narrate();
}

/* ---------- narration ---------- */
function quiet() { clearTimeout(autoTimer); if ('speechSynthesis' in window) speechSynthesis.cancel(); }
function narrate() {
  quiet(); const at = step, w = words(tour[step]), say = [tour[step].name + '。', w.look && w.look + '。', w.text, w.tip].filter(Boolean).join('');
  const next = () => { if (!auto || step !== at || mode !== 'tour') return; if (step < tour.length - 1) go(step + 1); else setAuto(false); };
  const timed = () => { clearTimeout(autoTimer); autoTimer = setTimeout(next, 3000 + say.length * 130); };
  timed(); // reading pace; the voice takes over if it starts
  if (!layers.voice || !('speechSynthesis' in window)) return;
  const u = new SpeechSynthesisUtterance(say.replace(/%/g, 'パーセント').replace(/km/g, 'キロメートル')); u.lang = 'ja-JP';
  u.onstart = () => { clearTimeout(autoTimer); autoTimer = setTimeout(next, 8000 + say.length * 320); }; u.onend = () => { clearTimeout(autoTimer); autoTimer = setTimeout(next, 1200); };
  setTimeout(() => { if (auto && step === at) speechSynthesis.speak(u); }, 700);
}
function setAuto(on) { auto = on; if (on) narrate(); else quiet(); const b = $('b-auto'); if (b) b.textContent = on ? '一時停止' : '自動再生'; }

/* ---------- panel ---------- */
let more = false; // 「くわしく」を開いているか
const CROSS = '<svg viewBox="0 0 24 24"><path d="M6 6l12 12M18 6L6 18"/></svg>';
const brief = text => `${esc(more ? text : text.slice(0, text.indexOf('。') + 1))} <button class="link" data-more aria-expanded="${more}">${more ? '短くする' : 'くわしく'}</button>`;
let shown = -1; // 直前に見せたページ。めくる向きを決める
function drawPanel() {
  const P = $('panel'); $('b-tour').hidden = mode !== 'free'; P.hidden = mode === 'free'; lightMark();
  if (mode === 'free') return;
  if (mode === 'info') { drawInfo(); return; }
  const s = tour[step], w = words(s), last = step === tour.length - 1, held = P.contains(document.activeElement) && document.activeElement.dataset.nav;
  P.innerHTML = `<div class="head"><div class="steps">${tour.map((x, i) => `<button data-go="${i}" class="${i <= step ? 'on' : ''}" aria-label="${esc(x.name)}"${i === step ? ' aria-current="step"' : ''} title="${esc(x.name)}"></button>`).join('')}</div>
    <span class="count">${step + 1} / ${tour.length}</span>${last ? '' : `<button id="b-auto">${auto ? '一時停止' : '自動再生'}</button>`}<button class="x" data-free aria-label="説明を隠して空を広く見る" title="説明を隠す">${CROSS}</button></div>
    <div class="page"><button class="turn" data-nav="-1" data-go="${step - 1}" aria-label="前のページ"${step ? '' : ' disabled'}><svg viewBox="0 0 24 24"><path d="M15 5l-7 7 7 7"/></svg></button>
    <div class="words"><h2>${esc(s.name)}</h2>${w.look ? `<p class="where">${esc(clock(s.m))}、${esc(w.look)}</p>` : ''}${more && w.sub ? `<p class="sub">${esc(w.sub)}</p>` : ''}
    <p>${brief(w.text)}</p>${more ? `<p class="tip">${esc(w.tip)}</p>` : ''}</div>
    <button class="turn" data-nav="1" data-go="${step + 1}" aria-label="次のページ"${last ? ' disabled' : ''}><svg viewBox="0 0 24 24"><path d="M9 5l7 7-7 7"/></svg></button></div>
    ${step === 0 ? '<div class="row"><button class="go" data-go="1">ツアーを始める</button></div>' : last ? '<div class="row"><button class="go" data-go="0">最初から</button><button data-free>自由に見る</button></div>' : ''}`;
  P.scrollTop = 0;
  if (shown !== step) { const t = P.querySelector('.words'); t.style.setProperty('--d', step < shown ? -1 : 1); if (shown >= 0) t.classList.add('in'); shown = step; }
  if (held) (P.querySelector(`[data-nav="${held}"]:not(:disabled)`) || P.querySelector('[data-nav]:not(:disabled)'))?.focus();
}
function drawInfo() {
  const o = sel, p = where(o, t), T = A.MakeTime(new Date(t)); let key = o.body;
  if (!key) { const e = A.EquatorFromVector(new A.Vector(...o.v, T)); A.DefineStar('Star1', e.ra, e.dec, 1000); key = 'Star1'; }
  const r = A.SearchRiseSet(key, obs, 1, T, 1.5), s = A.SearchRiseSet(key, obs, -1, T, 1.5), top = A.SearchHourAngle(key, obs, 0, T, 1);
  const rows = [], up = p.alt > 0, day = ms => ymd(ms) === ymd(t) ? clock(ms) : `${fmt(ms, { weekday: 'short' })}曜 ${clock(ms)}`;
  if (more && o.mag != null) rows.push(['明るさ', `${o.mag.toFixed(1).replace('-', '−')}等`]);
  if (more && o.bv != null) rows.push(['色', o.bv < 0 ? '青白' : o.bv < .3 ? '白' : o.bv < .6 ? '黄白' : o.bv < .9 ? '黄' : o.bv < 1.4 ? 'オレンジ' : '赤みの強いオレンジ']);
  if (r) rows.push(['昇る', day(r.date.getTime())]);
  if (up || r) rows.push(['もっとも高い', `${day(top.time.date.getTime())}（高度${Math.round(top.hor.altitude)}°）`]);
  if (s) rows.push(['沈む', day(s.date.getTime())]); else if (up && !r) rows.push(['沈む', 'ここでは沈みません']);
  let later = null; if (p.alt < 8) for (let m = night.dusk; m <= night.dawn; m += 10 * MIN) if (where(o, m).alt > 15) { later = m; break; }
  const nowText = up ? `${clock(t)}、${whereText(p)}` : !r && !s ? 'ここでは昇りません' : `${clock(t)}には地平線の下`;
  $('panel').innerHTML = `<div class="head"><h2>${esc(o.name)}</h2><button class="x" data-free aria-label="閉じる">${CROSS}</button></div><p class="sub">${esc(o.sub || '')}</p><p class="where">${esc(nowText)}</p><p>${o.text ? brief(o.text) : `<button class="link" data-more aria-expanded="${more}">${more ? '短くする' : 'くわしく'}</button>`}</p>
    <dl>${rows.map(([a, b]) => `<dt>${a}</dt><dd>${esc(b)}</dd>`).join('')}</dl>
    <div class="row">${later ? `<button class="go" data-at="${later}">${esc(clock(later))}の空で見る</button>` : ''}<button data-tour>ツアーに戻る</button></div>`;
}
function select(o, move) {
  setAuto(false); setRun(false); mode = 'info'; sel = o; drawPanel(); layout();
  const p = where(o, t); if (move && p.alt > 0) fly({ az: p.az, alt: clamp(p.alt, 12, 88), fov: Math.min(view.fov, o.fov || 55) }, t, 1); dirty = true;
}
$('panel').addEventListener('click', e => {
  const b = e.target.closest('button'); if (!b) return;
  if ('more' in b.dataset) { more = !more; drawPanel(); $('panel').querySelector('[data-more]').focus({ preventScroll: true }); }
  else if (b.dataset.go) go(+b.dataset.go);
  else if (b.id === 'b-auto') setAuto(!auto);
  else if (b.dataset.at) { const m = +b.dataset.at, p = where(sel, m); live = false; fly({ az: p.az, alt: clamp(p.alt, 12, 88), fov: sel.fov || 55 }, m, 1, () => mode === 'info' && drawPanel()); }
  else if ('tour' in b.dataset) go(Math.max(0, step));
  else if ('free' in b.dataset) { setAuto(false); mode = 'free'; sel = null; drawPanel(); layout(); dirty = true; canvas.focus({ preventScroll: true }); }
});
// 説明パネルを左右にスライドしてページをめくる
let swipe = null, swiped = 0;
{
  const P = $('panel'), text = () => P.querySelector('.words'), rest = () => { const w = text(); if (w) { w.style.transition = calm ? '' : 'transform .18s'; w.style.transform = ''; } swipe = null; };
  P.addEventListener('pointerdown', e => { if (e.pointerType !== 'mouse' && mode === 'tour' && e.isPrimary) swipe = { id: e.pointerId, x: e.clientX, y: e.clientY, dx: 0 }; });
  P.addEventListener('pointermove', e => {
    if (!swipe || e.pointerId !== swipe.id) return; const dx = e.clientX - swipe.x, dy = e.clientY - swipe.y;
    if (!swipe.on) { if (Math.abs(dx) < 10 || Math.abs(dx) < Math.abs(dy)) return; swipe.on = true; }
    swipe.dx = dx; const end = dx > 0 ? step === 0 : step === tour.length - 1, w = text(); w.style.transition = 'none'; w.style.transform = `translateX(${dx * (end ? .2 : .8)}px)`;
  });
  P.addEventListener('pointerup', e => {
    if (!swipe || e.pointerId !== swipe.id) return; const { dx, on } = swipe; if (on) swiped = performance.now();
    const to = step - Math.sign(dx); if (on && Math.abs(dx) > 45 && to >= 0 && to < tour.length) { swipe = null; go(to); } else rest();
  });
  P.addEventListener('pointercancel', rest);
  P.addEventListener('click', e => { if (performance.now() - swiped < 350) { e.stopPropagation(); e.preventDefault(); } }, true); // スライドの終わりでボタンを押さない
  P.addEventListener('keydown', e => { const d = { ArrowLeft: -1, ArrowRight: 1 }[e.key]; if (d && mode === 'tour' && tour[step + d]) { e.preventDefault(); go(step + d); } });
}
$('b-tour').onclick = () => go(step === tour.length - 1 ? 0 : step);

/* ---------- camera ---------- */
let chrome = [], R, F, U, k, freeW, freeH, wantX = 0, wantY = 0;
function layout() {
  W = innerWidth; H = innerHeight; dpr = Math.min(2, devicePixelRatio || 1);
  if (canvas.width !== Math.round(W * dpr) || canvas.height !== Math.round(H * dpr)) { canvas.width = Math.round(W * dpr); canvas.height = Math.round(H * dpr); }
  const P = $('panel'), r = P.hidden ? null : P.getBoundingClientRect(), phone = W <= 700, foot = document.querySelector('footer').offsetHeight;
  const left = r && !phone ? r.right : 0, bottom = r && phone ? r.top : H - foot, top = phone ? (H <= 740 ? 138 : 60) : 40;
  chrome = ['title', 'b-place', 'b-find', 'b-show', 'zoom', 'panel', 'b-tour'].map(i => $(i).getBoundingClientRect()).filter(b => b.width).map(b => [b.left - 6, b.top - 4, b.right + 6, b.bottom + 4]);
  freeW = W - left; freeH = bottom - top; wantX = left + freeW / 2; wantY = top + freeH / 2;
  if (!cx || calm) { cx = wantX; cy = wantY; } dirty = true;
}
function aim() {
  const a = view.az * RAD, h = view.alt * RAD, ca = Math.cos(a), sa = Math.sin(a), ch = Math.cos(h), sh = Math.sin(h);
  F = [ch * ca, -ch * sa, sh]; R = [-sa, -ca, 0]; U = [-sh * ca, sh * sa, ch];
  k = Math.min(freeW, freeH * 1.15) / (4 * Math.tan(view.fov * RAD / 4));
}
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const project = h => { const d = dot(F, h), s = 2 * k / Math.max(1 + d, .004); return { x: cx + s * dot(R, h), y: cy - s * dot(U, h), s, d }; };
const horVec = (az, alt) => [Math.cos(alt * RAD) * Math.cos(az * RAD), -Math.cos(alt * RAD) * Math.sin(az * RAD), Math.sin(alt * RAD)];

function fly(to, m, slow, done) {
  const jump = Math.abs(m - t);
  if (calm || !slow) { view = { ...to }; setTime(m); done?.(); dirty = true; return; }
  flight = { from: { ...view }, to, dAz: turn(view.az, to.az), t0: t, t1: m, start: performance.now(), ms: slow === 1 ? clamp(1500 + Math.abs(turn(view.az, to.az)) * 7 + jump / HOUR * 450, 1500, 4500) : slow, done };
}
function setTime(m) { t = clamp(m, night.from, night.to); rot = rotAt(t); update(); dirty = true; }
let lastBodies = 0;
function update() {
  // The Moon and planets drift slowly against the stars, so their places are refreshed only now and then.
  if (!bodies.length || Math.abs(t - lastBodies) > 5 * MIN) {
    lastBodies = t; const T = A.MakeTime(new Date(t));
    bodies = ['Sun', 'Moon', ...Object.keys(PLANETS)].map(name => ({ body: name, name: bodyName(name), v: bodyVec(name, t), mag: name === 'Sun' ? -26.7 : A.Illumination(name, T).mag }));
    bodies.moon = moonInfo(t);
  }
  sunPos = spin(rot, bodies[0].v); $('time').textContent = clock(t);
  const r = $('i-time'); r.value = t; r.setAttribute('aria-valuetext', clock(t));
  $('b-now').hidden = live || now < night.from || now > night.to;
}

/* ---------- colours ---------- */
// Sun height, colour overhead, colour at the horizon
const SKY = [[-18, [4, 13, 24], [13, 42, 54]], [-12, [7, 24, 42], [30, 74, 90]], [-7, [18, 48, 78], [125, 126, 132]], [-2, [48, 96, 136], [226, 160, 128]], [4, [66, 130, 184], [205, 206, 188]], [15, [52, 124, 190], [165, 208, 224]]];
const mix = (a, b, f) => a.map((v, i) => v + (b[i] - v) * f), css = (c, a = 1) => `rgba(${c.map(v => v | 0)},${a})`;
function skyAt(alt) {
  if (alt <= -18) return SKY[0].slice(1); if (alt >= 15) return SKY[5].slice(1);
  const i = SKY.findIndex(s => s[0] > alt), a = SKY[i - 1], b = SKY[i], f = (alt - a[0]) / (b[0] - a[0]); return [mix(a[1], b[1], f), mix(a[2], b[2], f)];
}
const LIM = [[-18, 6.4], [-12, 5.6], [-6, 2.2], [-1, -2.5], [5, -4.5]];
function limitAt(alt) { if (alt <= -18) return 6.4; for (let i = 1; i < 5; i++) if (alt < LIM[i][0]) { const [a, x] = LIM[i - 1], [b, y] = LIM[i]; return x + (y - x) * (alt - a) / (b - a); } return -5; }
const TINTS = ['#a3beff', '#cddbff', '#f5f3ff', '#fff0d9', '#ffd8a6', '#ffb179'], tint = bv => bv < -.1 ? 0 : bv < .2 ? 1 : bv < .55 ? 2 : bv < .95 ? 3 : bv < 1.4 ? 4 : 5;
const glow = (col, hard) => { const c = document.createElement('canvas'), S = c.width = c.height = 64, g = c.getContext('2d'), q = g.createRadialGradient(32, 32, 0, 32, 32, 32), hex = a => col + Math.round(a * 255).toString(16).padStart(2, '0'); (hard ? [[0, .75], [.18, .32], [.45, .08], [1, 0]] : [[0, .5], [.35, .3], [.7, .09], [1, 0]]).forEach(([p, a]) => q.addColorStop(p, hex(a))); g.fillStyle = q; g.fillRect(0, 0, S, S); return c; };
const HALO = TINTS.map(c => glow(c, true)), SOFT = glow('#c4dce0'), WARM = glow('#ffb184'), PHALO = Object.fromEntries(Object.entries(PLANETS).map(([n, p]) => [n, glow(p.col, true)]));

/* ---------- skyline ---------- */
const hash = n => { const x = Math.sin(n * 127.1) * 43758.5; return x - Math.floor(x); };
const far = [], near = [];
for (let i = 0; i < 1440; i++) {
  const a = i / 4 * RAD, wave = Math.sin(a * 2 + 1) * .5 + Math.sin(a * 5 + .4) * .45 + Math.sin(a * 11) * .2;
  far.push([i / 4, 2.7 + wave * 1.1 + Math.sin(a * 23) * .16]);
  const c = Math.floor(i / 4), f = i % 4, tall = hash(c) * 1.35 * (Math.sin(a * 3 + 2) > -.35 ? 1 : .15); // one tree per degree
  let h = 1.1 + Math.sin(a * 3) * .4 + Math.sin(a * 7 + 2) * .25 + tall * [0, .55, 1, .5][f];
  const d = (i / 4 - 222); if (Math.abs(d) < 5) h = 1.4; if (Math.abs(d) < 2.4) h = 2 + 1.9 * Math.sqrt(1 - (d / 2.4) ** 2); // the observatory
  near.push([i / 4, h]);
}
const FAR = far.map(p => horVec(...p)), NEAR = near.map(p => horVec(...p));
function ground(pts, fill) {
  ctx.beginPath(); ctx.rect(-9, -9, W + 18, H + 18);
  pts.forEach((h, i) => { const p = project(h); i ? ctx.lineTo(p.x, p.y) : ctx.moveTo(p.x, p.y); }); ctx.closePath(); ctx.fillStyle = fill; ctx.fill('evenodd');
}

/* ---------- drawing ---------- */
let hits = [], boxes = [];
function label(text, x, y, o = {}) {
  ctx.font = `${o.w || 400} ${o.size || 15}px Jost,"Zen Kaku Gothic New","Hiragino Sans","Noto Sans JP",sans-serif`; const w = ctx.measureText(text).width, h = (o.size || 15) + 2, left = o.mid ? x - w / 2 : x;
  if (left < 4 || left + w > W - 4 || y < 4 || y > H - 40) return false;
  if (!o.force && boxes.some(b => left < b[2] && left + w > b[0] && y - h / 2 < b[3] && y + h / 2 > b[1])) return false;
  boxes.push([left - 4, y - h / 2 - 1, left + w + 4, y + h / 2 + 1]); ctx.textBaseline = 'middle'; ctx.textAlign = 'left'; ctx.fillStyle = o.col || '#dfe9e4'; ctx.globalAlpha = o.a ?? 1; ctx.fillText(text, left, y); ctx.globalAlpha = 1; return [left, y, w];
}
function drawMoon(b, p, R0) {
  const f = bodies.moon.f, toward = v => { const w = [0, 1, 2].map(i => b.h[i] + v[i] * .02), n = Math.hypot(...w), q = project(w.map(x => x / n)); return Math.atan2(q.y - p.y, q.x - p.x); };
  ctx.globalAlpha = .2 + .35 * f; ctx.globalCompositeOperation = 'lighter'; ctx.drawImage(SOFT, p.x - R0 * 6, p.y - R0 * 6, R0 * 12, R0 * 12); ctx.globalCompositeOperation = 'source-over'; ctx.globalAlpha = 1;
  ctx.save(); ctx.translate(p.x, p.y); ctx.fillStyle = '#22333a'; ctx.beginPath(); ctx.arc(0, 0, R0, 0, 7); ctx.fill();
  const a = toward(sunPos), n = toward(spin(rot, [0, 0, 1])) + PI / 2;
  ctx.rotate(a); ctx.beginPath(); ctx.arc(0, 0, R0, -PI / 2, PI / 2); ctx.ellipse(0, 0, Math.abs(1 - 2 * f) * R0, R0, 0, PI / 2, -PI / 2, f < .5); ctx.fillStyle = '#f7f3e4'; ctx.fill(); ctx.clip(); ctx.rotate(n - a);
  ctx.fillStyle = 'rgba(122,132,134,.42)'; for (const [x, y, r] of [[-.28, -.42, .29], [.22, -.4, .18], [.38, -.12, .22], [.72, -.28, .1], [-.6, -.02, .27], [-.2, .4, .19], [.62, .12, .14]]) { ctx.beginPath(); ctx.arc(x * R0, y * R0, r * R0, 0, 7); ctx.fill(); }
  ctx.restore();
}
function curve(points) { let pen = false; for (const h of points) { const p = project(h); if (p.d < -.85) { pen = false; continue; } pen ? ctx.lineTo(p.x, p.y) : ctx.moveTo(p.x, p.y); pen = true; } }

function draw(time) {
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0); aim(); hits = []; boxes = chrome.slice();
  const sAlt = layers.day ? Math.asin(sunPos[2]) / RAD : -30, [zen, hor] = skyAt(sAlt), moon = bodies[1]; bodies.forEach(b => { b.h = spin(rot, b.v); });
  const moonlight = Math.max(0, Math.min(1, moon.h[2] * 4)) * bodies.moon.f;
  let lim = limitAt(sAlt) - moonlight * .5 + clamp(Math.log2(70 / view.fov) * .35, -.35, .8); lim = Math.min(lim, 6.7);
  const top = mix(zen, [30, 54, 72], moonlight * .35), low = mix(hor, [44, 78, 92], moonlight * .35);
  // Circles of equal height stay circles in this projection, so the sky is one gradient from the zenith to the horizon ring.
  const z = project([0, 0, 1]), h = Math.max(view.alt, 3) * RAD, y1 = cy + 2 * k * Math.tan(h / 2), y0 = cy - 2 * k / Math.tan(h / 2), g = ctx.createRadialGradient(z.x, z.y, 0, cx, (y0 + y1) / 2, (y1 - y0) / 2);
  g.addColorStop(0, css(top)); g.addColorStop(.35, css(mix(top, low, .12))); g.addColorStop(.75, css(mix(top, low, .5))); g.addColorStop(1, css(low)); ctx.fillStyle = css(low); ctx.fillRect(0, 0, W, H); ctx.fillStyle = g; ctx.fillRect(0, 0, W, H);
  if (sAlt > -17 && sAlt < 8) { const a = toAltAz(sunPos), p = project(horVec(a.az, Math.max(a.alt, -3))); if (p.d > -.6) { const r = p.s * .85; ctx.globalAlpha = .75 * (1 - Math.abs(sAlt + 3) / 14 * (sAlt < -3 ? 1 : .8)); ctx.drawImage(WARM, p.x - r, p.y - r, r * 2, r * 2); ctx.globalAlpha = 1; } }

  if (layers.haze && lim > 3.8) {
    ctx.globalCompositeOperation = 'lighter'; const f = clamp((lim - 3.8) / 2.6, 0, 1);
    for (const m of haze) { const q = spin(rot, m.v); if (q[2] < -.03) continue; const p = project(q), r = p.s * .062; if (p.d < -.5 || p.x < -r || p.x > W + r || p.y < -r || p.y > H + r) continue; ctx.globalAlpha = f * m.a; ctx.drawImage(SOFT, p.x - r, p.y - r, r * 2, r * 2); }
    for (const o of GL) { const q = spin(rot, o.v); if (q[2] < 0) continue; const p = project(q), r = Math.max(p.s * o.size * RAD * .7, 4); if (p.d < -.5) continue; ctx.globalAlpha = f * (o.size > 3 ? .5 : .75); ctx.drawImage(SOFT, p.x - r, p.y - r, r * 2, r * 2); }
    ctx.globalCompositeOperation = 'source-over'; ctx.globalAlpha = 1;
  }
  if (layers.grid) {
    ctx.strokeStyle = 'rgba(169,193,193,.28)'; ctx.lineWidth = 1; ctx.beginPath(); for (let a = 0; a < 360; a += 30) curve(Array.from({ length: 19 }, (_, i) => horVec(a, i * 5 - 5))); for (const e of [15, 30, 45, 60, 75]) curve(Array.from({ length: 73 }, (_, i) => horVec(i * 5, e))); ctx.stroke();
  }
  const lit = new Set(mode === 'free' ? [] : sel?.con || []), faint = clamp((lim - 1) / 3, 0, 1);
  for (const c of cons) {
    const on = lit.has(c.id); if (!on && (!layers.lines || !faint)) continue;
    ctx.beginPath(); for (const l of c.lines) curve(l.map(v => spin(rot, v))); ctx.strokeStyle = on ? 'rgba(255,190,184,.85)' : `rgba(140,184,192,${.34 * faint})`; ctx.lineWidth = on ? 1.7 : 1; ctx.stroke();
  }
  const named = [], grow = clamp(1 + Math.log2(70 / view.fov) * .16, .8, 1.6), m0 = rot;
  for (const s of stars) {
    if (s.mag > lim) break; const q = spin(m0, s.v); if (q[2] < -.01) continue;
    const d = dot(F, q); if (d < -.6) continue; const sc = 2 * k / (1 + d), x = cx + sc * dot(R, q), y = cy - sc * dot(U, q); if (x < -9 || x > W + 9 || y < -9 || y > H + 9) continue;
    const diff = lim - s.mag - .18 * (1 / Math.max(q[2], .07) - 1) * .7; if (diff < 0) continue;
    const r = (.62 + .15 * diff + .062 * diff * diff) * grow; ctx.globalAlpha = Math.min(1, .45 + diff * .3);
    if (r > 1.6) { const e = r * 5; ctx.drawImage(HALO[s.c], x - e, y - e, e * 2, e * 2); }
    ctx.fillStyle = TINTS[s.c]; ctx.beginPath(); ctx.arc(x, y, r, 0, 7); ctx.fill();
    hits.push({ x, y, o: s, w: r }); if (s.name && s.mag < (view.fov < 45 ? 3.6 : view.fov < 80 ? 2.2 : 1.5)) named.push([s, x, y, r]);
  }
  ctx.globalAlpha = 1; const tags = [];
  for (const b of bodies) {
    if (b.h[2] < -.02) continue; const p = project(b.h); if (p.d < -.6) continue;
    if (b.body === 'Sun') { if (!layers.day) continue; const r = Math.max(p.s * .0047, 13); ctx.drawImage(HALO[3], p.x - r * 7, p.y - r * 7, r * 14, r * 14); ctx.fillStyle = '#fff8e0'; ctx.beginPath(); ctx.arc(p.x, p.y, r, 0, 7); ctx.fill(); tags.push([b, p, r]); continue; }
    if (b.body === 'Moon') { if (bodies.moon.f < .01) continue; const r = Math.max(p.s * .0046, view.fov > 140 ? 9 : 15); drawMoon(b, p, r); tags.push([b, p, r]); hits.push({ x: p.x, y: p.y, o: b, w: 12 }); continue; }
    if (b.mag > lim + (b.mag > 5 && view.fov < 40 ? 2 : 0)) continue;
    const r = clamp(4.4 - b.mag * .55, 1.6, 6) * grow, e = r * 6; ctx.drawImage(PHALO[b.body], p.x - e, p.y - e, e * 2, e * 2); ctx.fillStyle = PLANETS[b.body].col; ctx.beginPath(); ctx.arc(p.x, p.y, r, 0, 7); ctx.fill();
    if (b.body === 'Saturn' && view.fov < 60) { ctx.strokeStyle = '#f6dda4'; ctx.lineWidth = 1.3; ctx.beginPath(); ctx.ellipse(p.x, p.y, r * 2.1, r * .6, -.35, 0, 7); ctx.stroke(); }
    tags.push([b, p, r]); hits.push({ x: p.x, y: p.y, o: b, w: 9 });
  }
  if (lim > 4.5) for (const o of GL) { const q = spin(rot, o.v); if (q[2] < 0) continue; const p = project(q); if (p.d > -.5) { hits.push({ x: p.x, y: p.y, o, w: 5 }); if (view.fov < 62) tags.push([o, p, 7]); } }
  ground(FAR, css(mix(low, [6, 20, 27], .72))); ground(NEAR, css(mix([3, 11, 16], low, sAlt > -6 ? .12 : .03)));

  DIRS.forEach((n, i) => { const p = project(horVec(i * 45, -2.6)); if (p.d > -.9 && (view.fov > 130 ? i % 2 === 0 : 1)) label(n, p.x, p.y, { mid: 1, size: i % 2 ? 15 : 20, w: 500, col: '#c9d9d6', a: i % 2 ? .75 : 1 }); });
  if (layers.grid) for (const e of [15, 30, 45, 60, 75]) { const p = project(horVec(view.az, e)); label(e + '°', p.x + 4, p.y, { size: 13, col: '#a9c1c1' }); }
  // The lecturer's light pointer
  if (sel && mode !== 'free') {
    const q = spin(rot, sel.body ? (bodies.find(b => b.body === sel.body) || sel).v : sel.v), p = project(q);
    if (q[2] > 0 && p.d > -.5) {
      const settle = flight && flight.ms > 900 ? clamp(((time - flight.start) / flight.ms - .55) * 2.6, 0, 1) : 1, gap = (sel.body === 'Moon' ? 22 : 13) + (1 - settle) * 60;
      ctx.save(); ctx.translate(p.x, p.y); ctx.rotate(p.x > W - 110 ? PI * .75 : PI * .25); ctx.translate(gap, 0); ctx.beginPath(); ctx.moveTo(0, 0); ctx.lineTo(21, -12); ctx.lineTo(18, -3.6); ctx.lineTo(56, -3.6); ctx.lineTo(56, 3.6); ctx.lineTo(18, 3.6); ctx.lineTo(21, 12); ctx.closePath();
      ctx.globalAlpha = settle; ctx.lineJoin = 'round'; ctx.strokeStyle = 'rgba(255,120,116,.22)'; ctx.lineWidth = 11; ctx.stroke(); ctx.fillStyle = '#ff9a94'; ctx.fill(); ctx.restore(); boxes.push([p.x + 8, p.y + 8, p.x + 56, p.y + 56]);
    }
  }
  if (layers.names) {
    for (const [b, p, r] of tags) { if (b.h && b.h[2] < .035) continue; // 木立に隠れた天体には名前を出さない
      const o = { size: b.body ? 16 : 14, w: b.body ? 500 : 400, col: b.body ? '#fff3dd' : '#b9d4d6' }; for (const [dx, dy, mid] of [[r + 8, -2], [0, -r - 14, 1], [0, r + 14, 1]]) if (label(b.name, p.x + dx, p.y + dy, { ...o, mid })) break; }
    if (lim > .5) for (const [s, x, y, r] of named) label(s.name, x + r + 6, y, { size: 14, col: '#d5e0de' });
  }
  for (const c of cons) {
    const on = lit.has(c.id); if (!on && (!layers.names || !faint || c.rank > (view.fov < 60 ? 3 : view.fov < 120 ? 2 : 1))) continue;
    const q = spin(rot, c.v), p = project(q); if (q[2] < .05 || p.d < -.4) continue;
    const l = label(c.name, p.x, p.y, { mid: 1, size: on ? 20 : 15, w: on ? 500 : 400, col: on ? '#ffc7c2' : '#86aeb6', a: on ? 1 : .9 * faint }); if (l) hits.push({ x: l[0] + l[2] / 2, y: l[1], o: c, w: 4, half: l[2] / 2 });
  }
}

/* ---------- frame loop ---------- */
let prev = 0;
function frame(time) {
  const dt = Math.min(100, time - prev); prev = time;
  if (flight) {
    const f = flight, u = clamp((time - f.start) / f.ms, 0, 1), e = u < .5 ? 4 * u ** 3 : 1 - ((2 - 2 * u) ** 3) / 2;
    view = { az: mod(f.from.az + f.dAz * e), alt: f.from.alt + (f.to.alt - f.from.alt) * e, fov: Math.exp(Math.log(f.from.fov) + Math.log(f.to.fov / f.from.fov) * e) };
    if (f.t0 !== f.t1) setTime(f.t0 + (f.t1 - f.t0) * e); if (u === 1) { flight = null; f.done?.(); } dirty = true;
  }
  if (running) { if (t >= night.to) setRun(false); else setTime(t + dt * 600); }
  if (Math.abs(cx - wantX) + Math.abs(cy - wantY) > .5) { const e = 1 - Math.exp(-dt / 160); cx += (wantX - cx) * e; cy += (wantY - cy) * e; dirty = true; }
  if (dirty && rot) { dirty = false; draw(time); }
  requestAnimationFrame(frame);
}
function setRun(on) { running = on; if (on) { flight = null; live = false; if (t >= night.to - MIN) setTime(night.from); } $('b-run').innerHTML = `<svg viewBox="0 0 24 24"><path d="${on ? 'M8 5v14M16 5v14' : 'M8 5l11 7-11 7z'}"/></svg>${on ? '止める' : '夜を進める'}`; if (!on && mode === 'info') drawPanel(); }

/* ---------- looking around ---------- */
const ptr = new Map(); let moved = 0, pinch = 0;
const look = (dx, dy) => { flight = null; view.az = mod(view.az - dx / k / RAD / Math.max(.18, Math.cos(view.alt * RAD))); view.alt = clamp(view.alt + dy / k / RAD, 8, 90); dirty = true; };
const zoom = f => { flight = null; view.fov = clamp(view.fov * f, 5, 220); dirty = true; };
canvas.addEventListener('pointerdown', e => { try { canvas.setPointerCapture(e.pointerId); } catch {} ptr.set(e.pointerId, [e.clientX, e.clientY]); if (ptr.size === 1) moved = 0; pinch = 0; closeSheets(); });
canvas.addEventListener('pointermove', e => {
  const p = ptr.get(e.pointerId); if (!p) return; const dx = e.clientX - p[0], dy = e.clientY - p[1]; ptr.set(e.pointerId, [e.clientX, e.clientY]); moved += Math.abs(dx) + Math.abs(dy);
  if (ptr.size === 1) { if (moved > 5) look(dx, dy); } else { const [a, b] = [...ptr.values()], d = Math.hypot(a[0] - b[0], a[1] - b[1]); if (pinch) zoom(pinch / d); pinch = d; moved = 99; }
});
canvas.addEventListener('pointerup', e => { if (ptr.delete(e.pointerId) && !ptr.size && moved <= 5) tap(e.clientX, e.clientY, e.pointerType === 'touch' ? 30 : 18); });
canvas.addEventListener('pointercancel', e => ptr.delete(e.pointerId));
canvas.addEventListener('wheel', e => { e.preventDefault(); zoom(Math.exp(clamp(e.deltaY * (e.deltaMode ? 30 : 1), -200, 200) * .0016)); }, { passive: false });
canvas.addEventListener('keydown', e => { const s = 50, m = { ArrowLeft: [s, 0], ArrowRight: [-s, 0], ArrowUp: [0, s], ArrowDown: [0, -s] }[e.key]; if (m) { look(...m); e.preventDefault(); } else if (e.key === '+' || e.key === '=') zoom(.8); else if (e.key === '-') zoom(1.25); });
function tap(x, y, reach) {
  let best = null, score = 1e9;
  for (const h of hits) { const dx = Math.max(0, Math.abs(h.x - x) - (h.half || 0)), d = Math.hypot(dx, h.y - y); if (d < reach && d - h.w * 2.5 < score) { score = d - h.w * 2.5; best = h.o; } }
  if (best) select(thing(best));
}
// Any object in the sky, with what the panel needs to say about it
function thing(o) {
  if (o.body) { const c = o.body === 'Moon' || PLANETS[o.body] ? conById[conOf(o.v).symbol].name : ''; return { ...o, name: bodyName(o.body), sub: o.body === 'Moon' ? `${bodies.moon.name}、${Math.round(bodies.moon.f * 100)}%が照らされ、${c}の方向にあります` : `惑星、今夜は${c}の方向にあります`, text: PLANETS[o.body]?.text, h: undefined }; }
  if (o.lines) { const s = SIGHTS.find(s => s.con[0] === o.id), b = stars.find(s => s.con === o.id); return { v: o.v, con: [o.id], fov: 60, name: o.name, sub: `星座（${o.latin}）、いちばん明るい星は${b.name || b.title}`, text: s?.text }; }
  if (o.kind) return { ...o, con: null, fov: 30, sub: o.kind, text: SIGHTS.find(s => s.id === o.sight)?.text };
  const c = conById[o.con], s = SIGHTS.find(s => s.name === o.name); return { v: o.v, mag: o.mag, bv: o.bv, con: o.con ? [o.con] : null, name: o.name || o.title, sub: `${c ? `${c.name}の` : ''}恒星${o.name && o.des ? `、${o.des}星` : ''}`, text: s?.text };
}

/* ---------- controls ---------- */
const sheets = [['b-place', 's-place', 'i-city'], ['b-find', 's-find', 'i-find'], ['b-show', 's-show']];
function closeSheets() { for (const [b, s] of sheets) { $(s).hidden = true; $(b).setAttribute('aria-expanded', 'false'); } }
for (const [b, s, f] of sheets) $(b).onclick = () => { const open = $(s).hidden; closeSheets(); if (!open) return; $(s).hidden = false; $(b).setAttribute('aria-expanded', 'true'); if (f) { $(f).focus(); if (f === 'i-city') listCities(); else listFind(); } };
const dismiss = () => { const o = sheets.find(s => !$(s[1]).hidden); closeSheets(); if (o) $(o[0]).focus(); };
addEventListener('keydown', e => { if (e.key === 'Escape') dismiss(); });
document.querySelectorAll('.x').forEach(b => { b.onclick = dismiss; });
$('z-in').onclick = () => { const v = { ...(flight?.to || view) }; fly({ ...v, fov: Math.max(5, v.fov * .66) }, flight?.t1 ?? t, 350); };
$('z-out').onclick = () => { const v = { ...(flight?.to || view) }; fly({ ...v, fov: Math.min(220, v.fov * 1.5) }, flight?.t1 ?? t, 350); };
$('z-dome').onclick = () => fly({ az: obs.latitude >= 0 ? 180 : 0, alt: 90, fov: 214 }, flight?.t1 ?? t, 1);
// ツアー中は今の場面へ、それ以外は最初の向きと時刻へ戻す
$('z-reset').onclick = () => { if (mode === 'tour') return go(step); setAuto(false); setRun(false); const s = tour[0]; live = s.m === now; fly({ ...s.view }, s.m, 1, () => { if (mode === 'info') drawPanel(); }); };
$('b-run').onclick = () => { setAuto(false); setRun(!running); };
$('i-time').addEventListener('input', e => { flight = null; setAuto(false); setRun(false); live = false; setTime(+e.target.value); });
$('i-time').addEventListener('change', () => mode === 'info' && drawPanel());
$('b-now').onclick = () => { now = Date.now(); live = true; setRun(false); fly({ ...view }, now, 1, () => { update(); if (mode === 'info') drawPanel(); }); };
const pct = m => (m - night.from) / (night.to - night.from) * 100;

function drawNight() {
  const r = $('i-time'); r.min = night.from; r.max = night.to;
  r.style.background = `linear-gradient(90deg,${night.S.filter((_, i) => i % 4 === 0).map(([m, a]) => { const [z, h] = skyAt(a); return `${css(mix(z, h, .62))} ${pct(m).toFixed(1)}%`; })})`;
  const gap = r.offsetWidth / ((night.to - night.from) / HOUR), every = [1, 2, 3, 6].find(n => n * gap > 52) || 6, off = tzOffset(night.from, place.tz), out = [];
  for (let m = Math.ceil((night.from + off) / HOUR) * HOUR - off; m < night.to; m += HOUR) { const h = new Date(m + off).getUTCHours(), p = pct(m); if (h % every === 0 && p > 3 && p < 97) out.push(`<span style="left:${p}%">${esc(fmt(m, { hour: 'numeric' }))}</span>`); }
  $('hours').innerHTML = out.join('');
}
function drawLayers() { $('layers').innerHTML = LAYERS.filter(l => l[0] !== 'voice' || 'speechSynthesis' in window).map(([id, n]) => `<label for="y-${id}"><input type="checkbox" id="y-${id}"${layers[id] ? ' checked' : ''}>${n}</label>`).join(''); $('red').hidden = !layers.red; }
$('layers').addEventListener('change', e => { layers[e.target.id.slice(2)] = e.target.checked; $('red').hidden = !layers.red; if (e.target.id === 'y-day') forcedDark = false; store.set('planetarium.layers', { ...layers, day: layers.day || forcedDark }); dirty = true; if (e.target.id === 'y-voice' && auto) narrate(); });

const coordName = (lat, lon) => `${lat < 0 ? '南緯' : '北緯'}${Math.abs(lat).toFixed(1)}° ${lon < 0 ? '西経' : '東経'}${Math.abs(lon).toFixed(1)}°`;
// 保存済みの場所は座標で照合し、いまの表示名に直す
const renamed = p => CITIES.find(c => c.lat === p.lat && c.lon === p.lon && c.tz === p.tz) || { ...p, name: coordName(p.lat, p.lon) };
function listCities() { const q = plain($('i-city').value); $('l-city').innerHTML = CITIES.map((c, i) => [c, i]).filter(([c]) => plain(`${c.name} ${c.alias}`).includes(q)).map(([c, i]) => `<button data-i="${i}">${esc(c.name)}</button>`).join('') || '<p>見つかりません。下に緯度と経度を入力してください。</p>'; }
// 全角半角、ひらがなとカタカナ、中黒の違いを無視して探す
const plain = s => s.normalize('NFKD').replace(/[\u0300-\u036f・\s]/g, '').toLowerCase().replace(/[ァ-ヶ]/g, c => String.fromCharCode(c.charCodeAt(0) - 96));
$('i-city').addEventListener('input', listCities);
$('l-city').onclick = e => { const b = e.target.closest('button'); if (b) { guessed = false; setPlace(CITIES[b.dataset.i]); } };
$('f-coord').onsubmit = e => { e.preventDefault(); const lat = +$('i-lat').value, lon = +$('i-lon').value; guessed = false; setPlace({ name: coordName(lat, lon), lat, lon, tz: deviceTz }); };
$('i-date').addEventListener('change', e => { if (!e.target.value || !e.target.validity.valid) return; nightDate = e.target.value === ymd(tonightAt()) ? null : e.target.value; setNight(); go(0); });
function listFind() {
  const q = plain($('i-find').value), rot0 = rot;
  const L = index.filter(x => plain(`${x[0]} ${x[3]}`).includes(q)).sort((a, b) => plain(b[0]).startsWith(q) - plain(a[0]).startsWith(q)).slice(0, 40);
  $('l-find').innerHTML = L.map(x => { const o = x[2], v = o.body ? bodies.find(b => b.body === o.body).v : o.v; return `<button data-i="${index.indexOf(x)}">${esc(x[0])}<span>${x[1]}、${spin(rot0, v)[2] > 0 ? '出ています' : '地平線の下'}</span></button>`; }).join('') || '<p>見つかりません。明るい星、惑星、星座の名前で試してください。</p>';
}
$('i-find').addEventListener('input', listFind);
$('i-find').addEventListener('keydown', e => { if (e.key === 'Enter' && !e.isComposing && e.keyCode !== 229) $('l-find').querySelector('button')?.click(); });
$('l-find').onclick = e => { const b = e.target.closest('button'); if (!b) return; const o = index[b.dataset.i][2]; closeSheets(); flight = null; select(thing(o.body ? bodies.find(x => x.body === o.body) : o), true); };

const tonightAt = () => { const n = findNight(Date.now()); return n.polar ? Date.now() : n.set; };
function setNight() {
  quiet(); auto = false; flight = null; now = Date.now(); live = !nightDate; bodies = [];
  if (forcedDark) { layers.day = true; forcedDark = false; drawLayers(); }
  night = findNight(nightDate ? localTime(nightDate, 16) : now); t = clamp(t, night.from, night.to);
  $('i-date').value = nightDate || ymd(night.polar ? now : night.set);
  $('title').textContent = nightDate ? `${place.name}の星空、${fmt(night.set, { month: 'long', day: 'numeric' })}` : `今夜の${place.name}の星空`;
  drawNight(); buildTour(); setTime(t);
}
function setPlace(p, quietly) { place = p; obs = new A.Observer(p.lat, p.lon, 0); store.set('planetarium.place', guessed ? null : p); drawLayers(); setNight(); if (!quietly) go(0); }

/* ---------- start ---------- */
let GL = [];
const load = f => fetch(f).then(r => { if (!r.ok) throw Error(f); return r.json(); });
async function start(saved) {
  requestAnimationFrame(frame); layout();
  try {
    const [S, C, M] = await Promise.all(['stars.json', 'constellations.json', 'milkyway.json'].map(load));
    cons = C.map(([id, name, latin, rank, , L]) => { const lines = L.map(l => l.map(p => eqVec(...p))), a = lines.flat().reduce((s, v) => s.map((x, i) => x + v[i]), [0, 0, 0]), n = Math.hypot(...a); return { id, name, latin, rank, lines, v: a.map(x => x / n) }; });
    conById = Object.fromEntries(cons.map(c => [c.id, c]));
    stars = S.map(([ra, de, mag, bv, con, des, name, latin]) => ({ v: eqVec(ra, de), mag, bv, c: tint(bv), con, des, name, latin, title: conById[con] ? `${conById[con].name}${des ? ` ${des}星` : 'の恒星'}` : '恒星' }));
    haze = M.map(([ra, de, l], i) => ({ v: eqVec(ra, de), a: [0, .1, .16, .23, .3, .36][l] * (.75 + hash(i) * .5) }));
  } catch { $('panel').innerHTML = '<h2>星のデータを読み込めませんでした</h2><p>接続を確認して、ページを再読み込みしてください。</p>'; return; }
  GL = GLOWS.map(([name, ra, de, mag, size, kind, sight, alias]) => ({ name, alias, v: eqVec(ra, de), mag, size, kind, sight }));
  index = [...['Moon', ...Object.keys(PLANETS)].map(n => [bodyName(n), n === 'Moon' ? '月' : '惑星', { body: n }, n === 'Moon' ? MOON.yomi : `${PLANETS[n].yomi} ${n}`]), ...cons.map(c => [c.name, '星座', c, c.latin]), ...GL.map(g => [g.name, g.kind, g, g.alias]), ...stars.filter(s => s.name).map(s => [s.name, '恒星', s, s.latin + (s.latin === 'Polaris' ? ' ほっきょくせい' : '') + (s.latin === 'Vega' ? ' 織姫星 おりひめ' : '') + (s.latin === 'Altair' ? ' 彦星 ひこぼし' : '')])];
  Object.assign(layers, store.get('planetarium.layers')); const p = saved?.place || store.get('planetarium.place');
  guessed = !p; nightDate = saved?.nightDate || null; setPlace(p?.tz ? renamed(p) : guessPlace(), true);
  if (saved && tour[saved.step]) { go(saved.step, true); setTime(saved.t); live = saved.live; view = saved.view; if (saved.free) { mode = 'free'; sel = null; drawPanel(); } }
  else {
    go(0, true); const to = view;
    if (!calm && tour[0].m === t) { // lights down: from sunset glow to the first view
      const end = t, w = night.polar ? { ...to, alt: 20 } : { az: where({ body: 'Sun' }, night.set).az, alt: 20, fov: 95 }; view = w; const l = live;
      if (!night.polar) setTime(night.set - 12 * MIN); fly(to, end, 5200, () => { live = l; update(); });
    }
  }
  layout(); document.fonts?.ready.then(() => { layout(); });
  setInterval(() => { now = Date.now(); if (live && !flight && !running && now > night.from && now < night.to && now - t < 5 * MIN && now - t > 5000) setTime(now); }, 5000);
}
addEventListener('resize', () => { layout(); if (night) drawNight(); });
new ResizeObserver(() => { if (tour.length) drawMarks(); }).observe($('marks'));
new ResizeObserver(layout).observe($('panel'));
document.fonts?.addEventListener?.('loadingdone', () => { dirty = true; if (tour.length) drawMarks(); }); // 和文フォントは使う字ごとに届く
const hot = window.claude?.hot; hot?.snapshot?.(() => place ? { place: guessed ? null : place, nightDate, step, t, live, view, free: mode === 'free' } : null);
if (hot?.ready) hot.ready(start); else start(hot?.data);
}
