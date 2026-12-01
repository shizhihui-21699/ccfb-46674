/* =====================================================================
 * 面包板模拟器 —— 纯原生 JS，无框架无外部库
 * 模块：几何 → 连通性(并查集) → 网表 → MNA 求解 → 渲染 → 交互
 * ===================================================================== */

'use strict';

/* ---------------- 常量与规格 ---------------- */
const COLS = 30;
const ROW_LETTERS = ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j'];
const MARGIN_X = 34;
const PITCH = 24;
const TOP_STRIP_H = 44;
const BOTTOM_STRIP_H = 44;
const TERM_TOP_Y = 64;                 // a 排 y
const CHANNEL_TOP = 172, CHANNEL_H = 28;
const TERM_BOT_Y = 212;                // f 排 y
const BOARD_H = 370;
const SNAP_DIST = 16;
const RWIRE = 0.05;                    // 导线/触点等效电阻 Ω
const LED_OVERCURRENT = 25e-3;         // LED 过流警告阈值 25mA

const LED_COLORS = {
  red:    { Vf: 2.0, If: 20e-3, fill: '#ef4444', name: '红' },
  yellow: { Vf: 2.1, If: 20e-3, fill: '#f59e0b', name: '黄' },
  green:  { Vf: 2.2, If: 20e-3, fill: '#22c55e', name: '绿' },
  blue:   { Vf: 3.0, If: 20e-3, fill: '#3b82f6', name: '蓝' },
  white:  { Vf: 3.2, If: 20e-3, fill: '#e5e7eb', name: '白' },
};
const BATTERY_VOLTAGES = [1.5, 3, 4.5, 6, 9, 12];
const RESISTOR_PRESETS = [100, 220, 330, 470, 1000, 4700, 10000];

const CATALOG = {
  resistor: { name: '电阻', prefix: 'R' },
  led:      { name: '发光二极管', prefix: 'D' },
  button:   { name: '按钮', prefix: 'SW' },
  battery:  { name: '电池', prefix: 'BAT' },
  wire:     { name: '导线', prefix: 'W' },
};

/* ---------------- 状态 ---------------- */
const state = {
  components: [],
  selectedId: null,
  armedType: null,
  railSplit: false,
  showLabels: true,
  nextNum: { R: 1, D: 1, SW: 1, BAT: 1, W: 1 },
  solution: null,
  drag: null,
};
let uidSeq = 1;

/* ---------------- 孔位几何 ---------------- */
const HOLE_POS = new Map();        // id -> {x,y}
const ALL_HOLE_IDS = [];

function isRailId(id) { return id[0] === 't' || id[0] === 'b'; }
function railInfo(id) { return { side: id[0], rail: id[1], col: +id.slice(2) }; }

function buildHoleGeometry() {
  // 电源轨：tp/tm（上），bp/bm（下）
  for (let c = 0; c < COLS; c++) {
    const x = MARGIN_X + c * PITCH;
    register('tp' + c, x, 15);
    register('tm' + c, x, 33);
    register('bp' + c, x, 340);
    register('bm' + c, x, 358);
  }
  // 主区 a..j
  for (let li = 0; li < 10; li++) {
    const y = li < 5 ? TERM_TOP_Y + li * PITCH : TERM_BOT_Y + (li - 5) * PITCH;
    for (let c = 0; c < COLS; c++) {
      register(ROW_LETTERS[li] + c, MARGIN_X + c * PITCH, y);
    }
  }
}
function register(id, x, y) { HOLE_POS.set(id, { x, y }); ALL_HOLE_IDS.push(id); }

function holeAt(x, y) {
  let best = null, bestD = SNAP_DIST;
  for (const id of ALL_HOLE_IDS) {
    const p = HOLE_POS.get(id);
    const d = Math.hypot(p.x - x, p.y - y);
    if (d < bestD) { bestD = d; best = id; }
  }
  return best;
}
function offsetHole(id, dc, dl) {
  if (isRailId(id)) return null;
  const li = ROW_LETTERS.indexOf(id[0]);
  const col = +id.slice(1);
  const nli = li + dl, nc = col + dc;
  if (nli < 0 || nli > 9 || nc < 0 || nc >= COLS) return null;
  return ROW_LETTERS[nli] + nc;
}
function holeGrid(id) {
  if (isRailId(id)) { const i = railInfo(id); return { rail: true, side: i.side, railType: i.rail, col: i.col, li: -1 }; }
  return { rail: false, li: ROW_LETTERS.indexOf(id[0]), col: +id.slice(1) };
}

/* ---------------- 并查集 ---------------- */
class DSU {
  constructor(ids) { this.parent = new Map(ids.map(id => [id, id])); }
  find(x) {
    let r = x;
    while (this.parent.get(r) !== r) r = this.parent.get(r);
    while (this.parent.get(x) !== r) { const n = this.parent.get(x); this.parent.set(x, r); x = n; }
    return r;
  }
  union(a, b) {
    const ra = this.find(a), rb = this.find(b);
    if (ra !== rb) this.parent.set(ra, rb);
  }
}

/* ---------------- 连通性建模 ----------------
 * dsu     ：全部导体（含元件引脚，用于网络着色/标注）
 * dsuZero ：仅零电阻连接（固有连通 + 导线 + 按钮触点），用于短路判断
 */
function buildNets(components, railSplit) {
  const dsu = new DSU(ALL_HOLE_IDS);
  const dsuZero = new DSU(ALL_HOLE_IDS);

  // 主区：同列同侧五孔相连，槽两侧不通
  for (let c = 0; c < COLS; c++) {
    for (const side of [[0, 1, 2, 3, 4], [5, 6, 7, 8, 9]]) {
      for (let k = 1; k < 5; k++) {
        dsu.union(ROW_LETTERS[side[0]] + c, ROW_LETTERS[side[k]] + c);
        dsuZero.union(ROW_LETTERS[side[0]] + c, ROW_LETTERS[side[k]] + c);
      }
    }
  }
  // 电源轨：整条连通，或在第 14/15 列之间断开
  const segs = railSplit ? [[0, 14], [15, COLS - 1]] : [[0, COLS - 1]];
  for (const pref of ['tp', 'tm', 'bp', 'bm']) {
    for (const [c0, c1] of segs) {
      for (let c = c0 + 1; c <= c1; c++) {
        dsu.union(pref + c0, pref + c);
        dsuZero.union(pref + c0, pref + c);
      }
    }
  }
  // 元件：仅零电阻导体进入并查集（导线、按钮内部触点）；
  // 电阻/LED/电池等有阻/有压器件的连接关系由支路表达，不可合并两端
  for (const comp of components) {
    const r = comp.refs;
    if (comp.type === 'button') {
      dsu.union(r[0], r[1]); dsu.union(r[2], r[3]);
      dsuZero.union(r[0], r[1]); dsuZero.union(r[2], r[3]);
      if (comp.pressed || comp.locked) {
        dsu.union(r[0], r[2]);
        dsuZero.union(r[0], r[2]);
      }
    } else if (comp.type === 'wire') {
      dsu.union(r[0], r[1]);
      dsuZero.union(r[0], r[1]);
    }
  }
  return { dsu, dsuZero };
}

/* ---------------- 网表支路 ---------------- */
function buildBranches(components, dsu) {
  const branches = [];
  const pushR = (kind, comp, a, c, R, extra) => {
    const ra = dsu.find(a), rc = dsu.find(c);
    if (ra === rc) return;                  // 两端已在同一导体网络 → 元件被短路，跳过
    branches.push(Object.assign({ kind, comp, a: ra, c: rc, R }, extra));
  };
  for (const comp of components) {
    const root = i => dsu.find(comp.refs[i]);
    switch (comp.type) {
      case 'resistor':
        pushR('R', comp, comp.refs[0], comp.refs[1], Math.max(1e-6, comp.params.resistance));
        break;
      case 'wire':
        pushR('R', comp, comp.refs[0], comp.refs[1], RWIRE);
        break;
      case 'led': {
        const Vf = comp.params.Vf;
        const ra = root(0), rc = root(1);
        if (ra === rc) break;               // LED 被短路
        const Rd = Math.max(1e-6, Vf / comp.params.If);
        branches.push({ kind: 'led', comp, a: ra, c: rc, Vf, Rd });
        break;
      }
      case 'battery': {
        const p = root(0), n = root(1);
        if (p === n) break;                 // 短路电池在前面已报警，这里不再建支路
        branches.push({ kind: 'V', comp, p, n, E: comp.params.voltage });
        break;
      }
      case 'button': {
        pushR('R', comp, comp.refs[0], comp.refs[1], RWIRE, { tag: 'ab' });
        pushR('R', comp, comp.refs[2], comp.refs[3], RWIRE, { tag: 'cd' });
        if (comp.pressed || comp.locked) {
          pushR('R', comp, comp.refs[0], comp.refs[2], RWIRE, { tag: 'ac' });
        }
        break;
      }
    }
  }
  return branches;
}

/* ---------------- 高斯消元（部分主元） ---------------- */
function gaussianSolve(A, b) {
  const n = b.length;
  for (let col = 0; col < n; col++) {
    let piv = col;
    for (let r = col + 1; r < n; r++) if (Math.abs(A[r][col]) > Math.abs(A[piv][col])) piv = r;
    if (Math.abs(A[piv][col]) < 1e-12) return null;
    if (piv !== col) { [A[piv], A[col]] = [A[col], A[piv]]; [b[piv], b[col]] = [b[col], b[piv]]; }
    for (let r = 0; r < n; r++) {
      if (r === col) continue;
      const f = A[r][col] / A[col][col];
      if (f === 0) continue;
      for (let k = col; k < n; k++) A[r][k] -= f * A[col][k];
      b[r] -= f * b[col];
    }
  }
  return b.map((v, i) => v / A[i][i]);
}

/* ---------------- 整电路求解 ---------------- */
function solveCircuit(components, railSplit) {
  const { dsu, dsuZero } = buildNets(components, railSplit);
  const branches = buildBranches(components, dsu);
  const warnings = [];
  const voltage = new Map();   // root -> V（NaN 表示未供电/不可解）
  const shortNets = new Set();
  const conflictBatteries = new Set();
  const batteries = components.filter(c => c.type === 'battery');

  // —— 短路：零电阻路径上电池两极同网络 ——
  for (const bat of batteries) {
    if (dsuZero.find(bat.refs[0]) === dsuZero.find(bat.refs[1])) {
      warnings.push({ level: 'short', text: `⚠ 短路：${bat.name} 两极被导线/闭合触点直接接通，电流不受控！` });
      const r0 = dsu.find(bat.refs[0]), r1 = dsu.find(bat.refs[1]);
      shortNets.add(r0); shortNets.add(r1);
      for (const id of ALL_HOLE_IDS) {
        const r = dsu.find(id);
        if (r === r0 || r === r1) shortNets.add(r);
      }
    }
  }
  // —— 理想电源冲突 ——
  for (let i = 0; i < batteries.length; i++) {
    for (let j = i + 1; j < batteries.length; j++) {
      const b1 = batteries[i], b2 = batteries[j];
      const [p1, n1] = [dsuZero.find(b1.refs[0]), dsuZero.find(b1.refs[1])];
      const [p2, n2] = [dsuZero.find(b2.refs[0]), dsuZero.find(b2.refs[1])];
      const reverse = p1 === n2 && n1 === p2;
      const same = p1 === p2 && n1 === n2 && Math.abs(b1.params.voltage - b2.params.voltage) > 1e-9;
      if (reverse || same) {
        warnings.push({ level: 'short', text: `⚠ 电源冲突：${b1.name} 与 ${b2.name} 零电阻并联且电压/极性不一致` });
        conflictBatteries.add(b1.id); conflictBatteries.add(b2.id);
      }
    }
  }

  // —— 网络分岛（BFS）——
  const nodeSet = new Set();
  const adj = new Map();
  for (const br of branches) {
    const [u, v] = br.kind === 'V' ? [br.p, br.n] : [br.a, br.c];
    nodeSet.add(u); nodeSet.add(v);
    if (!adj.has(u)) adj.set(u, []);
    if (!adj.has(v)) adj.set(v, []);
    adj.get(u).push(v); adj.get(v).push(u);
  }
  const islands = [];
  const seen = new Set();
  for (const start of nodeSet) {
    if (seen.has(start)) continue;
    const q = [start], island = new Set();
    seen.add(start);
    while (q.length) {
      const x = q.pop(); island.add(x);
      for (const y of adj.get(x) || []) if (!seen.has(y)) { seen.add(y); q.push(y); }
    }
    islands.push(island);
  }

  const branchCurrent = new Map(); // branch 对象 -> 电流 A（首端→尾端）
  const ledOn = new Set();

  for (const island of islands) {
    const vBranches = branches.filter(b => {
      const [u, v] = b.kind === 'V' ? [b.p, b.n] : [b.a, b.c];
      return island.has(u) && island.has(v);
    });
    const vBats = vBranches.filter(b => b.kind === 'V');
    if (vBats.length === 0) {
      for (const n of island) voltage.set(n, NaN);
      continue;
    }
    // 短路岛 / 冲突岛不求解
    const islandShorted = vBats.some(b => shortNets.has(b.p) || shortNets.has(b.n) || conflictBatteries.has(b.comp.id));
    if (islandShorted) { for (const n of island) voltage.set(n, NaN); continue; }

    const ground = vBats[0].n;
    // 参考点固定为索引 0，其余节点依次编号
    const otherNodes = [...island].filter(n => n !== ground);
    const idx = new Map(otherNodes.map((n, i) => [n, i + 1]));
    const N = island.size;            // 含参考点
    const nV = vBats.length;
    const size = N + nV;
    const ledBrs = vBranches.filter(b => b.kind === 'led');
    const ledState = new Map(ledBrs.map(b => [b, false]));

    let x0 = null;
    const vAt = n => n === ground ? 0 : x0[idx.get(n)];
    for (let iter = 0; iter < 40; iter++) {
      const A = Array.from({ length: size }, () => new Array(size).fill(0));
      const rhs = new Array(size).fill(0);
      // 电阻类
      for (const b of vBranches) {
        if (b.kind !== 'R') continue;
        const ia = idx.get(b.a) ?? 0, ic = idx.get(b.c) ?? 0;
        const g = 1 / b.R;
        A[ia][ia] += g; A[ic][ic] += g; A[ia][ic] -= g; A[ic][ia] -= g;
      }
      // LED：分段线性伴生模型（关断=极小电导；导通=诺顿等效 Gd 与 Ieq）
      for (const b of ledBrs) {
        const ia = idx.get(b.a) ?? 0, ic = idx.get(b.c) ?? 0;
        if (ledState.get(b)) {
          const g = 1 / b.Rd, Ieq = g * b.Vf;
          A[ia][ia] += g; A[ic][ic] += g; A[ia][ic] -= g; A[ic][ia] -= g;
          rhs[ia] += Ieq; rhs[ic] -= Ieq;
        } else {
          const g = 1e-9;
          A[ia][ia] += g; A[ic][ic] += g; A[ia][ic] -= g; A[ic][ia] -= g;
        }
      }
      // 电压源（MNA 附加行/列）
      vBats.forEach((b, si) => {
        const ip = idx.get(b.p) ?? 0, inn = idx.get(b.n) ?? 0, col = N + si;
        A[ip][col] += 1; A[inn][col] -= 1;
        A[col][ip] += 1; A[col][inn] -= 1;
        rhs[col] = b.E;
        b._srcCol = col;
      });
      // 参考点强制 0V
      A[0] = new Array(size).fill(0); A[0][0] = 1; rhs[0] = 0;

      x0 = gaussianSolve(A, rhs);
      if (!x0) break;
      let changed = false;
      for (const b of ledBrs) {
        const Vd = vAt(b.a) - vAt(b.c);
        const on = Vd >= b.Vf - 1e-7;
        if (on !== ledState.get(b)) changed = true;
        ledState.set(b, on);
      }
      if (!changed) break;
    }

    if (!x0) {
      warnings.push({ level: 'short', text: '⚠ 电路方程无解（理想电源冲突或模型奇异），请检查接线' });
      for (const n of island) voltage.set(n, NaN);
      continue;
    }
    for (const n of island) voltage.set(n, vAt(n));

    // 支路电流
    for (const b of vBranches) {
      if (b.kind === 'R') {
        branchCurrent.set(b, (vAt(b.a) - vAt(b.c)) / b.R);
      } else if (b.kind === 'led') {
        const Vd = vAt(b.a) - vAt(b.c);
        branchCurrent.set(b, ledState.get(b) ? (Vd - b.Vf) / b.Rd : 0);
        if (ledState.get(b)) ledOn.add(b.comp.id);
      } else if (b.kind === 'V') {
        branchCurrent.set(b, x0[b._srcCol]);   // 正：电流从 + 极流出（供电）
      }
    }
  }

  // —— LED 过流提醒 ——
  for (const comp of components) {
    if (comp.type !== 'led' || !ledOn.has(comp.id)) continue;
    const br = branches.find(b => b.comp === comp);
    const I = branchCurrent.get(br) || 0;
    if (I > LED_OVERCURRENT) {
      const label = comp.name || (CATALOG.led.name + ' ' + comp.id);
      warnings.push({ level: 'warn', text: `⚠ 过流风险：${label} 电流 ${(I * 1000).toFixed(1)} mA 超过 25 mA，缺少限流电阻，可能烧毁！` });
    }
  }

  return { dsu, voltage, branchCurrent, branches, warnings, shortNets, ledOn };
}

/* =====================================================================
 * 以下为浏览器 UI 层（Node 自测时不执行）
 * ===================================================================== */
if (typeof document === 'undefined') {
  if (typeof module !== 'undefined') {
    module.exports = { buildNets, solveCircuit, buildBranches, DSU, RWIRE, LED_COLORS, buildHoleGeometry, HOLE_POS, ALL_HOLE_IDS, COLS };
  }
} else {

const SVGNS = 'http://www.w3.org/2000/svg';
const $ = sel => document.querySelector(sel);

let boardEl, holeLayer, channelLayer, compSvg, stripLayer, ghostEl, warnEl, probeEl;

/* ---------------- SVG 工具 ---------------- */
function svgEl(tag, attrs = {}, parent) {
  const node = document.createElementNS(SVGNS, tag);
  for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, v);
  if (parent) parent.appendChild(node);
  return node;
}
function fmtV(v) {
  if (v === undefined || v === null || Number.isNaN(v)) return '—';
  const a = Math.abs(v);
  if (a >= 1) return v.toFixed(2) + ' V';
  return (v * 1000).toFixed(1) + ' mV';
}
function fmtMA(iA) {
  if (iA === undefined || iA === null || Number.isNaN(iA)) return '—';
  return (iA * 1000).toFixed(2);
}
function fmtOhm(r) {
  if (r >= 1000) {
    const k = r / 1000;
    return (Number.isInteger(k) ? String(k) : k.toFixed(1).replace(/\.0$/, '')) + ' kΩ';
  }
  return r + ' Ω';
}

/* ---------------- 元件工厂 ---------------- */
function makeComponent(type, refs) {
  const prefix = CATALOG[type].prefix;
  const num = state.nextNum[prefix]++;
  const id = 'c' + uidSeq++;
  const base = { id, type, name: prefix + num, refs, pressed: false, locked: false };
  if (type === 'resistor') return { ...base, params: { resistance: 220 } };
  if (type === 'led') return { ...base, params: { color: 'red', Vf: LED_COLORS.red.Vf, If: LED_COLORS.red.If } };
  if (type === 'battery') return { ...base, params: { voltage: 9 } };
  return { ...base, params: {} };
}
function defaultRefs(type, anchor) {
  const g = holeGrid(anchor);
  if (type === 'button') {
    // 4 脚按钮：上下端必须落在槽两侧（b 排 / g 排），避免被同列五孔铜条短接
    let col = g.rail ? 0 : g.col;
    if (col > COLS - 4) col = COLS - 4;
    return [
      'b' + col,
      'b' + (col + 3),
      'g' + col,
      'g' + (col + 3),
    ];
  }
  if (g.rail) {
    const row = g.side === 't' ? 'a' : 'j';
    return [anchor, row + g.col];
  }
  let other;
  if (g.li < 5) other = ROW_LETTERS[Math.min(4, g.li + 4)] + g.col;
  else other = ROW_LETTERS[Math.max(5, g.li - 4)] + g.col;
  return [anchor, other];
}

/* ---------------- 面包板静态结构 ---------------- */
function buildBoardDOM() {
  boardEl = $('#board');
  stripLayer = $('#stripLayer');
  holeLayer = $('#holeLayer');
  channelLayer = $('#channelLayer');
  compSvg = $('#compSvg');
  ghostEl = $('#dragGhost');
  warnEl = $('#warningBar');
  probeEl = $('#probeReadout');

  boardEl.style.width = (MARGIN_X * 2 + (COLS - 1) * PITCH) + 'px';
  boardEl.style.height = BOARD_H + 'px';
  compSvg.setAttribute('width', boardEl.style.width);
  compSvg.setAttribute('height', BOARD_H);

  for (const id of ALL_HOLE_IDS) {
    const p = HOLE_POS.get(id);
    const d = document.createElement('div');
    d.className = 'hole';
    d.dataset.hole = id;
    d.style.left = p.x + 'px';
    d.style.top = p.y + 'px';
    if (id.endsWith && (id[1] === 'p' && isRailId(id))) d.classList.add('rail-plus');
    if (isRailId(id) && id[1] === 'm') d.classList.add('rail-minus');
    holeLayer.appendChild(d);
  }
  const ch = document.createElement('div');
  ch.className = 'channel';
  ch.style.top = CHANNEL_TOP + 'px';
  ch.style.height = CHANNEL_H + 'px';
  channelLayer.appendChild(ch);
}

function renderStrips() {
  stripLayer.innerHTML = '';
  const mk = (cls, top) => {
    const s = document.createElement('div');
    s.className = 'strip ' + cls;
    s.style.top = top + 'px';
    stripLayer.appendChild(s);
    return s;
  };
  const top = mk('strip-top', '0');
  const bot = mk('strip-bottom', (BOARD_H - BOTTOM_STRIP_H) + 'px');
  for (const [layer, yRed, yBlue, gRed, gBlue] of [
    [top, 8, 26, '+', '−'], [bot, BOARD_H - 36, BOARD_H - 18, '+', '−'],
  ]) {
    const lr = document.createElement('div'); lr.className = 'rail-line red'; lr.style.top = yRed + 'px'; layer.appendChild(lr);
    const lb = document.createElement('div'); lb.className = 'rail-line blue'; lb.style.top = yBlue + 'px'; layer.appendChild(lb);
    const gr = document.createElement('div'); gr.className = 'rail-glyph red'; gr.style.top = yRed + 1 + 'px'; gr.textContent = gRed; layer.appendChild(gr);
    const gb = document.createElement('div'); gb.className = 'rail-glyph blue'; gb.style.top = yBlue + 1 + 'px'; gb.textContent = gBlue; layer.appendChild(gb);
  }
  if (state.railSplit) {
    const xBreak = MARGIN_X + 14.5 * PITCH;
    for (const y of [0, BOARD_H - BOTTOM_STRIP_H]) {
      const brk = document.createElement('div');
      brk.className = 'rail-break';
      brk.style.left = (xBreak - 5) + 'px';
      brk.style.top = y + 'px';
      brk.style.height = BOTTOM_STRIP_H + 'px';
      brk.textContent = '×';
      stripLayer.appendChild(brk);
    }
  }
}

/* ---------------- 元件 SVG 渲染 ---------------- */
function compPinPositions(comp, override) {
  return comp.refs.map((id, i) => {
    if (override && override.pinIdx === i) return { x: override.x, y: override.y };
    if (override && override.refs && override.refs[i]) return HOLE_POS.get(override.refs[i]);
    return HOLE_POS.get(id);
  });
}

function renderComponents(preview) {
  compSvg.innerHTML = '';
  for (const comp of state.components) {
    const g = svgEl('g', { class: 'comp-group' + (comp.id === state.selectedId ? ' selected' : '') + (comp.locked ? ' btn-locked' : '') + (comp.pressed ? ' pressed' : '') }, compSvg);
    g.dataset.compId = comp.id;
    const pins = compPinPositions(comp, preview && preview.compId === comp.id ? preview : null);
    if (comp.type === 'wire') drawWire(g, comp, pins);
    else if (comp.type === 'button') drawButton(g, comp, pins);
    else drawTwoTerminal(g, comp, pins);
  }
}

function drawLeadAndPin(g, p, center, isLeadA, compId, pinIdx) {
  svgEl('line', { x1: p.x, y1: p.y, x2: center.x, y2: center.y, class: 'lead-line' + (isLeadA ? ' lead-a' : '') }, g);
  const dot = svgEl('circle', { cx: p.x, cy: p.y, r: 5, class: 'pin-dot' + (isLeadA ? ' lead-a' : '') }, g);
  dot.dataset.compId = compId; dot.dataset.pinIdx = pinIdx;
}

function counterText(g, x, y, text, cls, angle) {
  const t = svgEl('text', { x, y, class: cls, 'text-anchor': 'middle' }, g);
  t.textContent = text;
  if (Math.abs(angle) > 0.01) t.setAttribute('transform', `rotate(${(-angle * 180) / Math.PI} ${x} ${y})`);
}

function drawTwoTerminal(g, comp, pins) {
  const [p0, p1] = pins;
  const cx = (p0.x + p1.x) / 2, cy = (p0.y + p1.y) / 2;
  const dx = p1.x - p0.x, dy = p1.y - p0.y;
  const angle = Math.atan2(dy, dx);
  drawLeadAndPin(g, p0, { x: cx, y: cy }, true, comp.id, 0);
  drawLeadAndPin(g, p1, { x: cx, y: cy }, false, comp.id, 1);

  const body = svgEl('g', { class: 'comp-body', transform: `translate(${cx} ${cy}) rotate(${angle * 180 / Math.PI})` }, g);
  body.dataset.compId = comp.id;

  if (comp.type === 'resistor') {
    svgEl('rect', { x: -20, y: -10, width: 40, height: 20, rx: 4, fill: '#fef3c7', stroke: '#b45309', 'stroke-width': 1.4, class: 'body-rect' }, body);
    svgEl('path', { d: 'M -16,0 L -11,0 L -8,-6 L -3,6 L 2,-6 L 7,6 L 11,-6 L 13,0 L 16,0', fill: 'none', stroke: '#92400e', 'stroke-width': 2 }, body);
  } else if (comp.type === 'led') {
    const spec = LED_COLORS[comp.params.color];
    const on = state.solution && state.solution.ledOn.has(comp.id);
    if (on) svgEl('circle', { cx: 0, cy: 0, r: 19, fill: spec.fill, class: 'led-glow on', opacity: 0.35 }, body);
    svgEl('circle', { cx: 0, cy: 0, r: 12, fill: spec.fill, stroke: '#1f2937', 'stroke-width': 1.6, class: 'body-shape' }, body);
    svgEl('polygon', { points: '-4,-6 -4,6 6,0', fill: 'rgba(255,255,255,.85)', stroke: '#1f2937', 'stroke-width': 1 }, body);
    svgEl('line', { x1: 8, y1: -7, x2: 8, y2: 7, stroke: '#1f2937', 'stroke-width': 2 }, body);
    svgEl('line', { x1: -12, y1: -10, x2: -7, y2: -15, stroke: '#1f2937', 'stroke-width': 1.4 }, body);
    svgEl('line', { x1: -6, y1: -10, x2: -1, y2: -15, stroke: '#1f2937', 'stroke-width': 1.4 }, body);
  } else if (comp.type === 'battery') {
    svgEl('rect', { x: -16, y: -14, width: 32, height: 28, rx: 4, fill: '#ede9fe', stroke: '#6d28d9', 'stroke-width': 1.4, class: 'body-rect' }, body);
    svgEl('line', { x1: -5, y1: -11, x2: -5, y2: 11, stroke: '#1f2937', 'stroke-width': 3 }, body);
    svgEl('line', { x1: 6, y1: -6, x2: 6, y2: 6, stroke: '#1f2937', 'stroke-width': 3 }, body);
    svgEl('text', { x: -10, y: -13, 'font-size': 9, 'text-anchor': 'middle', fill: '#1f2937' }, body).textContent = '+';
    svgEl('text', { x: 11, y: -8, 'font-size': 9, 'text-anchor': 'middle', fill: '#1f2937' }, body).textContent = '−';
  }

  // 标注（反向旋转保持水平）
  counterText(g, cx, cy - 22, comp.name + (comp.type === 'resistor' ? ' ' + fmtOhm(comp.params.resistance) : comp.type === 'battery' ? ' ' + comp.params.voltage + 'V' : ''), 'anno', angle);
  const meas = state.solution && state.solution.compMeasure.get(comp.id);
  if (meas && meas.i !== null && !Number.isNaN(meas.i)) {
    counterText(g, cx, cy + 24, fmtMA(meas.i) + ' mA', 'cur-label', angle);
  }
}

function drawWire(g, comp, pins) {
  const [p0, p1] = pins;
  const mx = (p0.x + p1.x) / 2, my = (p0.y + p1.y) / 2;
  const dx = p1.x - p0.x, dy = p1.y - p0.y;
  const len = Math.hypot(dx, dy) || 1;
  const off = Math.min(16, len * 0.18) * (comp.id.charCodeAt(1) % 2 ? 1 : -1);
  const cx = mx + (-dy / len) * off, cy = my + (dx / len) * off;
  svgEl('path', { d: `M ${p0.x} ${p0.y} Q ${cx} ${cy} ${p1.x} ${p1.y}`, fill: 'none', stroke: '#9a6b3f', 'stroke-width': 3, 'stroke-linecap': 'round', class: 'comp-body' }, g).dataset.compId = comp.id;
  svgEl('circle', { cx: p0.x, cy: p0.y, r: 4.5, fill: '#9a6b3f', stroke: '#fff', 'stroke-width': 1, class: 'pin-dot lead-a' }, g).dataset.compId = comp.id;
  svgEl('circle', { cx: p1.x, cy: p1.y, r: 4.5, fill: '#9a6b3f', stroke: '#fff', 'stroke-width': 1, class: 'pin-dot' }, g).dataset.compId = comp.id;
  const meas = state.solution && state.solution.compMeasure.get(comp.id);
  if (meas && meas.i !== null && !Number.isNaN(meas.i) && Math.abs(meas.i) > 1e-9) {
    svgEl('text', { x: cx, y: cy - 4, class: 'cur-label', 'text-anchor': 'middle' }, g).textContent = fmtMA(meas.i) + ' mA';
  }
}

function drawButton(g, comp, pins) {
  const xs = pins.map(p => p.x), ys = pins.map(p => p.y);
  const minX = Math.min(...xs), maxX = Math.max(...xs), minY = Math.min(...ys), maxY = Math.max(...ys);
  const cx = (minX + maxX) / 2, cy = (minY + maxY) / 2;
  const w = Math.max(46, maxX - minX + 24), h = Math.max(30, maxY - minY + 20);
  for (let i = 0; i < 4; i++) {
    svgEl('line', { x1: pins[i].x, y1: pins[i].y, x2: cx + (i % 2 ? w / 2 - 6 : -w / 2 + 6), y2: cy + (i < 2 ? -h / 2 + 5 : h / 2 - 5), class: 'lead-line' + (i === 0 ? ' lead-a' : '') }, g);
    const dot = svgEl('circle', { cx: pins[i].x, cy: pins[i].y, r: 5, class: 'pin-dot' + (i === 0 ? ' lead-a' : '') }, g);
    dot.dataset.compId = comp.id; dot.dataset.pinIdx = i;
  }
  const body = svgEl('g', { class: 'comp-body' }, g);
  body.dataset.compId = comp.id;
  svgEl('rect', { x: cx - w / 2, y: cy - h / 2, width: w, height: h, rx: 7, fill: '#e2e8f0', stroke: '#475569', 'stroke-width': 1.6, class: 'body-rect' }, body);
  svgEl('rect', { x: cx - 12, y: cy - 8, width: 24, height: 16, rx: 4, fill: '#94a3b8', stroke: '#334155', 'stroke-width': 1.2, class: 'btn-cap' }, body);
  if (comp.locked) svgEl('circle', { cx: cx + w / 2 - 8, cy: cy - h / 2 + 7, r: 4, class: 'lock-badge' }, body);
  svgEl('text', { x: cx, y: cy - h / 2 - 6, class: 'anno', 'text-anchor': 'middle' }, g).textContent = comp.name + (comp.locked ? '（锁定按下）' : '');
  const meas = state.solution && state.solution.compMeasure.get(comp.id);
  if (meas && meas.i !== null && !Number.isNaN(meas.i)) {
    svgEl('text', { x: cx, y: cy + h / 2 + 14, class: 'cur-label', 'text-anchor': 'middle' }, g).textContent = fmtMA(meas.i) + ' mA';
  }
}

/* ---------------- 孔位着色 / 电压标注 / 探针 ---------------- */
function refreshHoleAndLabels() {
  const sol = state.solution;
  document.querySelectorAll('.hole').forEach(d => d.classList.remove('net-hot', 'net-gnd', 'net-live'));
  channelLayer.querySelectorAll('.vlabel').forEach(n => n.remove());

  if (!sol) return;
  const plusRoots = new Set(), minusRoots = new Set();
  for (const c of state.components) {
    if (c.type === 'battery') { plusRoots.add(sol.dsu.find(c.refs[0])); minusRoots.add(sol.dsu.find(c.refs[1])); }
  }
  for (const id of ALL_HOLE_IDS) {
    const r = sol.dsu.find(id);
    const d = holeLayer.querySelector(`[data-hole="${id}"]`);
    if (sol.shortNets.has(r)) d.classList.add('net-hot');
    else if (plusRoots.has(r)) d.classList.add('net-hot');
    else if (minusRoots.has(r)) d.classList.add('net-gnd');
    else if (!Number.isNaN(sol.voltage.get(r))) d.classList.add('net-live');
  }
  if (!state.showLabels) return;

  const addLabel = (x, y, root, anchor) => {
    const v = sol.voltage.get(root);
    const d = document.createElement('div');
    d.className = 'vlabel' + (Number.isNaN(v) ? ' float' : sol.shortNets.has(root) ? ' short' : '');
    d.style.left = x + 'px'; d.style.top = y + 'px';
    d.textContent = Number.isNaN(v) ? (sol.shortNets.has(root) ? '短路' : '悬浮') : fmtV(v);
    channelLayer.appendChild(d);
  };

  // 电源轨分段标注
  const segs = state.railSplit ? [[0, 14], [15, COLS - 1]] : [[0, COLS - 1]];
  for (const pref of ['tp', 'tm', 'bp', 'bm']) {
    for (const [c0, c1] of segs) {
      const mid = (c0 + c1) >> 1;
      const p = HOLE_POS.get(pref + mid);
      addLabel(p.x, pref[0] === 't' ? 24 : 349, sol.dsu.find(pref + c0));
    }
  }
  // 主区：仅对插有元件的列标注上下两组电压（画在中间槽内）
  const usedCols = new Set();
  for (const c of state.components) for (const ref of c.refs) if (!isRailId(ref)) usedCols.add(+ref.slice(1));
  for (const col of usedCols) {
    const x = HOLE_POS.get('a' + col).x;
    addLabel(x, CHANNEL_TOP + 9, sol.dsu.find('a' + col));
    addLabel(x, CHANNEL_TOP + 21, sol.dsu.find('f' + col));
  }
}

function setupProbe() {
  holeLayer.addEventListener('pointerover', e => {
    const hole = e.target.closest('.hole');
    if (!hole) return;
    document.querySelectorAll('.hole.hover-net').forEach(d => d.classList.remove('hover-net'));
    const sol = state.solution;
    if (!sol) return;
    const root = sol.dsu.find(hole.dataset.hole);
    document.querySelectorAll('.hole').forEach(d => { if (sol.dsu.find(d.dataset.hole) === root) d.classList.add('hover-net'); });
    const v = sol.voltage.get(root);
    probeEl.innerHTML = `孔位 <b>${hole.dataset.hole}</b>｜网络电压：<b>${Number.isNaN(v) ? (sol.shortNets.has(root) ? '短路（电流不受控）' : '悬浮（未接入电源）') : fmtV(v)}</b>`;
  });
}

/* ---------------- 测量表与警告 ---------------- */
function compMeasurements(sol) {
  const map = new Map();
  for (const comp of state.components) {
    const r0 = sol.dsu.find(comp.refs[0]);
    const v0 = sol.voltage.get(r0);
    let v = NaN, i = NaN, status = '', cls = 'status-off';
    if (comp.type === 'button') {
      const closed = comp.pressed || comp.locked;
      const br = sol.branches.find(b => b.comp === comp && b.tag === 'ac');
      i = closed && br ? sol.branchCurrent.get(br) : 0;
      v = closed ? i * RWIRE : (sol.voltage.get(sol.dsu.find(comp.refs[0])) - sol.voltage.get(sol.dsu.find(comp.refs[2])));
      status = closed ? '闭合' : '断开';
      cls = closed ? 'status-ok' : 'status-off';
    } else {
      const br = sol.branches.find(b => b.comp === comp);
      const r1 = sol.dsu.find(comp.refs[1]);
      const v1 = sol.voltage.get(r1);
      v = v0 - v1;
      i = br ? sol.branchCurrent.get(br) : NaN;
      if (comp.type === 'resistor') { status = Math.abs(i) > 1e-9 ? '通电' : '无电流'; cls = 'status-ok'; }
      if (comp.type === 'wire') { status = '导线'; cls = 'status-off'; }
      if (comp.type === 'battery') {
        const charge = i < -1e-9;
        status = charge ? '被充电' : '供电中'; cls = 'status-ok';
      }
      if (comp.type === 'led') {
        const on = sol.ledOn.has(comp.id);
        if (on && Math.abs(i) > LED_OVERCURRENT) { status = '过流风险！'; cls = 'status-warn'; }
        else { status = on ? '点亮' : '截止（反向或电压不足）'; cls = on ? 'status-ok' : 'status-off'; }
      }
    }
    map.set(comp.id, { v, i, status, cls });
  }
  sol.compMeasure = map;
}

function renderMeasureTable() {
  const tbody = $('#measureTable tbody');
  tbody.innerHTML = '';
  for (const comp of state.components) {
    const tr = document.createElement('tr');
    const spec = comp.type === 'resistor' ? fmtOhm(comp.params.resistance)
      : comp.type === 'led' ? `${LED_COLORS[comp.params.color].name} LED ${comp.params.Vf}V`
      : comp.type === 'battery' ? comp.params.voltage + ' V 电池'
      : comp.type === 'button' ? '常开按钮' : '零电阻导线';
    const m = state.solution.compMeasure.get(comp.id);
    tr.innerHTML = `<td>${comp.name}</td><td>${spec}</td>` +
      `<td>${m.v === null || Number.isNaN(m.v) ? '—' : m.v.toFixed(2)}</td>` +
      `<td>${m.i === null || Number.isNaN(m.i) ? '—' : (m.i * 1000).toFixed(2)}</td>` +
      `<td class="${m.cls}">${m.status}</td>`;
    tr.addEventListener('click', () => selectComp(comp.id));
    tbody.appendChild(tr);
  }
}

function renderWarnings() {
  const w = state.solution.warnings;
  if (!w.length) { warnEl.hidden = true; warnEl.textContent = ''; return; }
  warnEl.hidden = false;
  const short = w.some(x => x.level === 'short');
  warnEl.className = 'warning-bar ' + (short ? 'short' : 'warn');
  warnEl.innerHTML = w.map(x => x.text).join('<br>');
}

/* ---------------- 总重算 ---------------- */
function recalc() {
  state.solution = solveCircuit(state.components, state.railSplit);
  compMeasurements(state.solution);
  renderComponents();
  refreshHoleAndLabels();
  renderMeasureTable();
  renderWarnings();
  saveState();
}

/* ---------------- 元件库 ---------------- */
function paletteGlyph(type) {
  if (type === 'resistor') return '<svg viewBox="-22 -12 44 24"><rect x="-18" y="-9" width="36" height="18" rx="4" fill="#fef3c7" stroke="#b45309"/><path d="M-14 0h3l3-6 5 12 5-12 4 6h3" fill="none" stroke="#92400e" stroke-width="2"/></svg>';
  if (type === 'led') return '<svg viewBox="-16 -16 32 32"><circle r="11" fill="#ef4444" stroke="#1f2937"/><polygon points="-4,-6 -4,6 6,0" fill="rgba(255,255,255,.9)"/><line x1="8" y1="-7" x2="8" y2="7" stroke="#1f2937" stroke-width="2"/></svg>';
  if (type === 'button') return '<svg viewBox="-22 -14 44 28"><rect x="-18" y="-10" width="36" height="20" rx="5" fill="#e2e8f0" stroke="#475569"/><rect x="-9" y="-5" width="18" height="10" rx="3" fill="#94a3b8"/></svg>';
  if (type === 'battery') return '<svg viewBox="-18 -14 36 28"><rect x="-14" y="-11" width="28" height="22" rx="4" fill="#ede9fe" stroke="#6d28d9"/><line x1="-4" y1="-8" x2="-4" y2="8" stroke="#1f2937" stroke-width="3"/><line x1="6" y1="-4" x2="6" y2="4" stroke="#1f2937" stroke-width="3"/></svg>';
  return '<svg viewBox="-20 -12 40 24"><path d="M-16 0 Q0 -12 16 0" fill="none" stroke="#9a6b3f" stroke-width="3" stroke-linecap="round"/></svg>';
}
function renderPalette() {
  const pal = $('#palette');
  pal.innerHTML = '';
  for (const [type, cat] of Object.entries(CATALOG)) {
    const item = document.createElement('div');
    item.className = 'pal-item' + (state.armedType === type ? ' armed' : '');
    item.dataset.type = type;
    const spec = type === 'resistor' ? '220 Ω 常见' : type === 'led' ? '红 2.0 V' : type === 'button' ? '常开 4 脚' : type === 'battery' ? '9 V' : '零电阻';
    item.innerHTML = `<div class="glyph">${paletteGlyph(type)}</div><div class="name">${cat.name}</div><div class="spec">${spec}</div>`;
    pal.appendChild(item);
  }
}

/* ---------------- 属性编辑 ---------------- */
function selectComp(id) {
  state.selectedId = id;
  renderComponents();
  renderEditor();
  renderMeasureTable();
}
function clearSelection() {
  state.selectedId = null;
  renderComponents();
  renderEditor();
}
function renderEditor() {
  const sec = $('#editor');
  const comp = state.components.find(c => c.id === state.selectedId);
  if (!comp) { sec.hidden = true; return; }
  sec.hidden = false;
  const body = $('#editorBody');
  let html = `<p style="font-weight:700">${CATALOG[comp.type].name} ${comp.name}</p>`;
  if (comp.type === 'resistor') {
    html += `<label>阻值（Ω）</label><input id="edR" type="number" min="0.1" step="10" value="${comp.params.resistance}">
      <label>常用规格</label><select id="edRPreset"><option value="">自定义…</option>${RESISTOR_PRESETS.map(r => `<option ${r === comp.params.resistance ? 'selected' : ''}>${r}</option>`).join('')}</select>`;
  } else if (comp.type === 'led') {
    html += `<label>颜色（决定正向压降）</label><select id="edColor">${Object.entries(LED_COLORS).map(([k, s]) => `<option value="${k}" ${k === comp.params.color ? 'selected' : ''}>${s.name}（Vf=${s.Vf}V）</option>`).join('')}</select>
      <label>正向压降 Vf（V）</label><input id="edVf" type="number" step="0.1" min="0.1" value="${comp.params.Vf}">
      <label>额定电流 If（mA）</label><input id="edIf" type="number" step="1" min="1" value="${Math.round(comp.params.If * 1000)}">`;
  } else if (comp.type === 'battery') {
    html += `<label>电压（V）</label><select id="edV">${BATTERY_VOLTAGES.map(v => `<option ${v === comp.params.voltage ? 'selected' : ''}>${v}</option>`).join('')}</select>`;
  } else if (comp.type === 'button') {
    html += `<label><input id="edLock" type="checkbox" ${comp.locked ? 'checked' : ''}> 锁定为按下状态（松手也保持闭合）</label>`;
  } else {
    html += '<p class="note">导线无参数，两端插入同网络孔位即连通。</p>';
  }
  body.innerHTML = html;

  const edR = $('#edR');
  if (edR) edR.addEventListener('input', () => { comp.params.resistance = Math.max(0.1, +edR.value || 0.1); recalc(); });
  const edRP = $('#edRPreset');
  if (edRP) edRP.addEventListener('change', () => { if (edRP.value) { comp.params.resistance = +edRP.value; recalc(); renderEditor(); } });
  const edColor = $('#edColor');
  if (edColor) edColor.addEventListener('change', () => {
    const s = LED_COLORS[edColor.value];
    comp.params.color = edColor.value; comp.params.Vf = s.Vf; comp.params.If = s.If;
    recalc(); renderEditor();
  });
  const edVf = $('#edVf');
  if (edVf) edVf.addEventListener('input', () => { comp.params.Vf = Math.max(0.1, +edVf.value || 0.1); recalc(); });
  const edIf = $('#edIf');
  if (edIf) edIf.addEventListener('input', () => { comp.params.If = Math.max(1e-3, (+edIf.value || 1) / 1000); recalc(); });
  const edV = $('#edV');
  if (edV) edV.addEventListener('change', () => { comp.params.voltage = +edV.value; recalc(); });
  const edLock = $('#edLock');
  if (edLock) edLock.addEventListener('change', () => { comp.locked = edLock.checked; recalc(); renderEditor(); });
}

/* ---------------- 旋转 / 删除 ---------------- */
function rotateSelected() {
  const comp = state.components.find(c => c.id === state.selectedId);
  if (!comp) return;
  const grids = comp.refs.map(holeGrid);
  // 含轨道孔时无法做 90° 网格旋转：二端元件改为对调引脚（电池换极性、LED 换向）
  if (grids.some(g => g.rail)) {
    if (comp.refs.length === 2) comp.refs = [comp.refs[1], comp.refs[0]];
    recalc();
    return;
  }
  const base = grids[0];
  const rotated = grids.map(g => {
    const dc = g.col - base.col, dl = g.li - base.li;
    return { col: base.col + dl, li: base.li - dc };
  });
  const minC = Math.min(...rotated.map(g => g.col)), maxC = Math.max(...rotated.map(g => g.col));
  const minL = Math.min(...rotated.map(g => g.li)), maxL = Math.max(...rotated.map(g => g.li));
  const shiftC = Math.max(0, -minC) - Math.max(0, maxC - (COLS - 1));
  const shiftL = Math.max(0, -minL) - Math.max(0, maxL - 9);
  comp.refs = rotated.map(g => ROW_LETTERS[g.li + shiftL] + (g.col + shiftC));
  recalc();
}
function deleteSelected() {
  if (!state.selectedId) return;
  state.components = state.components.filter(c => c.id !== state.selectedId);
  state.selectedId = null;
  recalc(); renderEditor();
}

/* ---------------- 拖拽交互（Pointer Events） ---------------- */
function boardPoint(e) {
  const rect = boardEl.getBoundingClientRect();
  return { x: e.clientX - rect.left, y: e.clientY - rect.top };
}
function showGhost(text, x, y) {
  ghostEl.hidden = false;
  ghostEl.textContent = text;
  ghostEl.style.left = (x + 14) + 'px';
  ghostEl.style.top = (y + 14) + 'px';
}
function hideGhost() { ghostEl.hidden = true; }

function setupInteraction() {
  // —— 元件库：拖拽或点击待放 ——
  $('#palette').addEventListener('pointerdown', e => {
    const item = e.target.closest('.pal-item');
    if (!item) return;
    const type = item.dataset.type;
    const start = { x: e.clientX, y: e.clientY };
    let dragging = false;
    const move = ev => {
      if (!dragging && Math.hypot(ev.clientX - start.x, ev.clientY - start.y) > 6) dragging = true;
      if (dragging) {
        state.armedType = null; renderPalette();
        const pt = boardPoint(ev);
        const target = holeAt(pt.x, pt.y);
        markArmedTarget(target);
        showGhost(`放置${CATALOG[type].name}${target ? ' → ' + target : '（移到面包板孔位）'}`, ev.clientX, ev.clientY);
      }
    };
    const up = ev => {
      window.removeEventListener('pointermove', move);
      window.removeEventListener('pointerup', up);
      hideGhost(); clearArmedTarget();
      if (dragging) {
        const pt = boardPoint(ev);
        const target = holeAt(pt.x, pt.y);
        if (target) placeComponent(type, target);
      } else {
        state.armedType = state.armedType === type ? null : type;
        renderPalette();
      }
    };
    window.addEventListener('pointermove', move);
    window.addEventListener('pointerup', up);
  });

  // —— 面包板上的按下：引脚拖动 / 本体拖动 / 按钮按下 ——
  boardEl.addEventListener('pointerdown', e => {
    const pinDot = e.target.closest('.pin-dot');
    const body = e.target.closest('.comp-body');
    const hole = e.target.closest('.hole');

    if (state.armedType && (hole || e.target === boardEl || hole)) {
      if (hole) { placeComponent(state.armedType, hole.dataset.hole); state.armedType = null; renderPalette(); }
      return;
    }
    if (!pinDot && !body) { if (hole) {/* 探针已由 hover 处理 */} else clearSelection(); return; }

    const compId = (pinDot || body).dataset.compId;
    const comp = state.components.find(c => c.id === compId);
    if (!comp) return;
    selectComp(compId);
    const startPt = boardPoint(e);
    const startAbs = { x: e.clientX, y: e.clientY };

    // 按钮：先按下，若拖动则转为移动
    if (comp.type === 'button' && body && !comp.locked) {
      comp.pressed = true; recalc();
    }

    let mode = null;
    const originalRefs = comp.refs.slice();
    const move = ev => {
      const pt = boardPoint(ev);
      if (!mode && Math.hypot(ev.clientX - startAbs.x, ev.clientY - startAbs.y) > 7) {
        mode = pinDot ? 'lead' : 'body';
        if (comp.type === 'button') { comp.pressed = false; }
      }
      if (!mode) return;
      if (mode === 'lead') {
        const idx = +pinDot.dataset.pinIdx;
        const target = holeAt(pt.x, pt.y);
        markArmedTarget(target);
        renderComponents({ compId, pinIdx: idx, x: pt.x, y: pt.y });
        state.drag = { kind: 'lead', compId, idx, target };
      } else {
        const dx = pt.x - startPt.x, dy = pt.y - startPt.y;
        const next = originalRefs.map(id => {
          const p = HOLE_POS.get(id);
          return holeAt(p.x + dx, p.y + dy);
        });
        const ok = next.every(Boolean) && new Set(next).size === next.length;
        markArmedTarget(ok ? next[0] : null);
        if (ok) renderComponents({ compId, refs: next });
        state.drag = { kind: 'body', compId, next: ok ? next : null };
      }
    };
    const up = () => {
      window.removeEventListener('pointermove', move);
      window.removeEventListener('pointerup', up);
      clearArmedTarget();
      if (mode === 'lead' && state.drag && state.drag.target) {
        const t = state.drag.target;
        if (!comp.refs.includes(t)) { comp.refs[state.drag.idx] = t; }
      } else if (mode === 'body' && state.drag && state.drag.next) {
        comp.refs = state.drag.next;
      } else if (!mode && comp.type === 'button' && !comp.locked) {
        comp.pressed = false;   // 单击即松手
      }
      state.drag = null;
      recalc();
    };
    window.addEventListener('pointermove', move);
    window.addEventListener('pointerup', up);
  });

  window.addEventListener('keydown', e => {
    if (e.target.tagName === 'INPUT' || e.target.tagName === 'SELECT') return;
    if (e.key === 'Delete' || e.key === 'Backspace') deleteSelected();
    if (e.key === 'r' || e.key === 'R') rotateSelected();
    if (e.key === 'Escape') { state.armedType = null; renderPalette(); clearSelection(); }
  });
}

function markArmedTarget(id) {
  clearArmedTarget();
  if (!id) return;
  const d = holeLayer.querySelector(`[data-hole="${id}"]`);
  if (d) d.classList.add('armed-target');
}
function clearArmedTarget() {
  document.querySelectorAll('.armed-target').forEach(d => d.classList.remove('armed-target'));
}
function placeComponent(type, anchor) {
  const refs = defaultRefs(type, anchor);
  if (new Set(refs).size !== refs.length) return;
  const comp = makeComponent(type, refs);
  state.components.push(comp);
  state.selectedId = comp.id;
  recalc();
  renderEditor();
}

/* ---------------- 存档 / 示例 / 清空 ---------------- */
const SAVE_KEY = 'breadboard-sim-v1';
function saveState() {
  try {
    localStorage.setItem(SAVE_KEY, JSON.stringify({
      components: state.components, railSplit: state.railSplit,
      showLabels: state.showLabels, nextNum: state.nextNum,
    }));
  } catch (_) { /* 隐私模式等情况忽略 */ }
}
function loadState() {
  try {
    const raw = localStorage.getItem(SAVE_KEY);
    if (!raw) return false;
    const data = JSON.parse(raw);
    state.components = data.components || [];
    state.railSplit = !!data.railSplit;
    state.showLabels = data.showLabels !== false;
    state.nextNum = Object.assign({ R: 1, D: 1, SW: 1, BAT: 1, W: 1 }, data.nextNum);
    uidSeq = 1 + state.components.reduce((m, c) => Math.max(m, +c.id.slice(1) || 0), 0);
    return state.components.length > 0;
  } catch (_) { return false; }
}

function buildDemo() {
  state.components = [];
  state.nextNum = { R: 1, D: 1, SW: 1, BAT: 1, W: 1 };
  const add = (type, refs, params) => {
    const c = makeComponent(type, refs);
    if (params) Object.assign(c.params, params);
    state.components.push(c);
  };
  // 电源：9V 电池接上轨，负极上下轨连通
  add('battery', ['tp0', 'tm0'], { voltage: 9 });
  add('wire', ['tm0', 'bm0']);
  // 电路一：电阻 + 红 LED 常亮回路（LED 跨中间槽）
  add('resistor', ['tp5', 'a5'], { resistance: 220 });
  add('led', ['a5', 'f5'], { color: 'red', Vf: 2.0, If: 20e-3 });
  add('wire', ['j5', 'bm5']);
  // 电路二：按钮控制 绿 LED（按下才亮），按钮取槽两侧对角脚
  add('wire', ['tp10', 'b10']);
  add('button', ['b10', 'b13', 'g10', 'g13']);
  add('resistor', ['g13', 'f16'], { resistance: 1000 });
  add('led', ['f16', 'a16'], { color: 'green', Vf: 2.2, If: 20e-3 });
  add('wire', ['a16', 'bm16']);
  // 电路三：LED 直接接电源（演示过流警告）
  add('wire', ['tp20', 'a20']);
  add('led', ['a20', 'f20'], { color: 'yellow', Vf: 2.1, If: 20e-3 });
  add('wire', ['j20', 'bm20']);
  state.selectedId = null;
  recalc(); renderEditor();
}

/* ---------------- 初始化 ---------------- */
function init() {
  buildHoleGeometry();
  buildBoardDOM();
  renderStrips();
  renderPalette();
  setupProbe();
  setupInteraction();

  $('#railSplitChk').addEventListener('change', e => {
    state.railSplit = e.target.checked;
    renderStrips(); recalc();
  });
  $('#labelChk').addEventListener('change', e => {
    state.showLabels = e.target.checked;
    refreshHoleAndLabels(); saveState();
  });
  $('#demoBtn').addEventListener('click', buildDemo);
  $('#clearBtn').addEventListener('click', () => {
    state.components = []; state.selectedId = null;
    state.nextNum = { R: 1, D: 1, SW: 1, BAT: 1, W: 1 };
    recalc(); renderEditor();
  });
  $('#rotateBtn').addEventListener('click', rotateSelected);
  $('#deleteBtn').addEventListener('click', deleteSelected);

  if (!loadState()) buildDemo();
  $('#railSplitChk').checked = state.railSplit;
  $('#labelChk').checked = state.showLabels;
  renderStrips();
  recalc();
  renderEditor();
}

document.addEventListener('DOMContentLoaded', init);

}
