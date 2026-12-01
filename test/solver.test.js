/* 求解器自测：node test/solver.test.js
 * 注意接线事实：同列 a-e 五孔同组、f-j 五孔同组，槽两侧不通；不同列彼此独立。
 */
'use strict';
const assert = require('assert');
const path = require('path');
const { buildNets, solveCircuit, buildHoleGeometry } = require(path.join(__dirname, '..', 'app.js'));

buildHoleGeometry();
let pass = 0;
function ok(name, fn) {
  fn();
  pass++;
  console.log('  ✓ ' + name);
}
const C = (id, type, refs, params = {}) => ({ id, type, refs, params, pressed: false, locked: false });
const ledP = (color, Vf, If) => ({ color, Vf, If });

/* 1. 面包板固有连通性 */
ok('同排五孔连通、槽两侧不通', () => {
  const { dsu } = buildNets([], false);
  assert.strictEqual(dsu.find('a0'), dsu.find('e0'));
  assert.notStrictEqual(dsu.find('e0'), dsu.find('f0'));
  assert.strictEqual(dsu.find('f0'), dsu.find('j0'));
  assert.notStrictEqual(dsu.find('a0'), dsu.find('a1'));
});

ok('电源轨整条连通；中间断开后两侧不通', () => {
  assert.strictEqual(buildNets([], false).dsu.find('tp0'), buildNets([], false).dsu.find('tp29'));
  assert.notStrictEqual(buildNets([], true).dsu.find('tp0'), buildNets([], true).dsu.find('tp29'));
  assert.strictEqual(buildNets([], true).dsu.find('tp0'), buildNets([], true).dsu.find('tp14'));
  assert.strictEqual(buildNets([], true).dsu.find('tp15'), buildNets([], true).dsu.find('tp29'));
});

/* 2. 纯电阻串联回路：
 * 电池 a2(+)/j2(−) → r1: a2→a4（列2网络→列4上组）
 * → r2: e4→f6（跨槽到列6下组）→ w1: j6→j2（回负极） */
ok('两电阻+导线串联，电流 I=E/(R1+R2+Rwire)', () => {
  const comps = [
    C('b1', 'battery', ['a2', 'j2'], { voltage: 9 }),
    C('r1', 'resistor', ['a2', 'a4'], { resistance: 100 }),
    C('r2', 'resistor', ['e4', 'f6'], { resistance: 200 }),
    C('w1', 'wire', ['j6', 'j2']),
  ];
  const sol = solveCircuit(comps, false);
  const total = 100 + 200;   // j6 与 j2 同组，导线为自环，不串入电阻
  for (const id of ['r1', 'r2']) {
    const br = sol.branches.find(b => b.comp.id === id);
    assert.ok(Math.abs(sol.branchCurrent.get(br) - 9 / total) < 1e-6, `电流不符: ${id}`);
  }
  assert.strictEqual(sol.warnings.length, 0);
  const I = 9 / total;
  assert.ok(Math.abs(sol.voltage.get(sol.dsu.find('a4')) - (9 - I * 100)) < 1e-6);
});

/* 3. LED 分段线性模型：
 * a2(+) → r1 → a4 网络 → LED(a4→f6) → j6 → w → j2(−) */
ok('LED 正向导通，电流=(E−Vf)/(R+Rd+Rwire)', () => {
  const comps = [
    C('b1', 'battery', ['a2', 'j2'], { voltage: 9 }),
    C('r1', 'resistor', ['a2', 'a4'], { resistance: 220 }),
    C('d1', 'led', ['a4', 'f6'], ledP('red', 2.0, 0.02)),
    C('w1', 'wire', ['j6', 'j2']),
  ];
  const sol = solveCircuit(comps, false);
  assert.ok(sol.ledOn.has('d1'));
  const br = sol.branches.find(b => b.comp.id === 'd1');
  // Rd = Vf/If = 100；总阻 220 + 100 + 0.05
  assert.ok(Math.abs(sol.branchCurrent.get(br) - 7 / 320.05) < 1e-4);
});

ok('LED 反接/欠压时截止不亮', () => {
  const reverse = [
    C('b1', 'battery', ['a2', 'j2'], { voltage: 9 }),
    C('r1', 'resistor', ['a2', 'a4'], { resistance: 220 }),
    C('d1', 'led', ['f6', 'a4'], ledP('red', 2.0, 0.02)), // 反接
    C('w1', 'wire', ['j6', 'j2']),
  ];
  assert.ok(!solveCircuit(reverse, false).ledOn.has('d1'));

  const low = [
    C('b2', 'battery', ['a2', 'j2'], { voltage: 1.5 }),
    C('r2', 'resistor', ['a2', 'a4'], { resistance: 220 }),
    C('d2', 'led', ['a4', 'f6'], ledP('red', 2.0, 0.02)),
    C('w2', 'wire', ['j6', 'j2']),
  ];
  assert.ok(!solveCircuit(low, false).ledOn.has('d2'));
});

ok('LED 无限流电阻时给出过流警告', () => {
  const comps = [
    C('b1', 'battery', ['a2', 'j2'], { voltage: 9 }),
    C('w0', 'wire', ['a2', 'a4']),
    C('d1', 'led', ['a4', 'f6'], ledP('red', 2.0, 0.02)),
    C('w1', 'wire', ['j6', 'j2']),
  ];
  const sol = solveCircuit(comps, false);
  assert.ok(sol.ledOn.has('d1'));
  assert.ok(sol.warnings.some(w => w.level === 'warn' && w.text.includes('过流')));
});

/* 4. 短路检测：导线直接桥接电池两极所在的两个网络 */
ok('电池两极经导线直通 → 短路警告', () => {
  const comps = [
    C('b1', 'battery', ['a2', 'j2'], { voltage: 9 }),
    C('r1', 'resistor', ['a2', 'a4'], { resistance: 100 }),
    C('sc', 'wire', ['a2', 'j2']), // 零电阻直接接通两极
  ];
  const sol = solveCircuit(comps, false);
  assert.ok(sol.warnings.some(w => w.level === 'short' && w.text.includes('短路')));
  assert.ok(sol.shortNets.size > 0);
});

/* 5. 按钮：4 脚，(0,1) 同组、(2,3) 同组，按下后 0-2 导通。
 * 注意按钮两列必须跨不同列，否则会被同排铜条短接。 */
ok('按钮常开，按下后回路才有电流', () => {
  // 标准 4 脚按钮用法：对角两脚分属槽两侧不同网络
  const btn = C('sw1', 'button', ['b2', 'b5', 'g2', 'g5'], {});
  const comps = [
    C('b1', 'battery', ['a8', 'j8'], { voltage: 9 }),
    C('wbat', 'wire', ['a8', 'b2']),
    C('wret', 'wire', ['j8', 'j9']),
    btn,
    C('r1', 'resistor', ['g5', 'a7'], { resistance: 1000 }),
    C('w1', 'wire', ['e7', 'j9']),
  ];
  const open = solveCircuit(comps, false);
  const rOpen = open.branches.find(b => b.comp.id === 'r1');
  // 按钮断开 → 无电流（0 或悬浮 NaN 都算断开）
  const iOpen = rOpen ? open.branchCurrent.get(rOpen) : NaN;
  assert.ok(rOpen === undefined || Number.isNaN(iOpen) || Math.abs(iOpen) < 1e-9);

  btn.pressed = true;
  const closed = solveCircuit(comps, false);
  const rClosed = closed.branches.find(b => b.comp.id === 'r1');
  // 1000Ω + 触点 0.05 + 两条导线 0.1
  assert.ok(Math.abs(closed.branchCurrent.get(rClosed) - 9 / 1000.15) < 1e-4);
  btn.pressed = false;
});

/* 6. 未供电网络为悬浮 NaN */
ok('未接电源的网络标记为悬浮，不产生虚假电压', () => {
  const comps = [
    C('b1', 'battery', ['a2', 'j2'], { voltage: 9 }),
    C('r1', 'resistor', ['a2', 'j2'], { resistance: 100 }),
    C('r2', 'resistor', ['a5', 'f5'], { resistance: 330 }),
  ];
  const sol = solveCircuit(comps, false);
  assert.ok(Number.isNaN(sol.voltage.get(sol.dsu.find('a5'))));
  assert.ok(!Number.isNaN(sol.voltage.get(sol.dsu.find('a2'))));
});

/* 7. 电源轨断开影响实际回路 */
ok('轨道断开后原回路失电，重新接线恢复', () => {
  const comps = [
    C('b1', 'battery', ['tp0', 'tm0'], { voltage: 9 }),
    C('r1', 'resistor', ['tp20', 'a20'], { resistance: 330 }),
    C('d1', 'led', ['a20', 'f20'], ledP('green', 2.2, 0.02)),
    C('w1', 'wire', ['j20', 'bm20']),
    C('w2', 'wire', ['tm0', 'bm0']),
  ];
  assert.ok(solveCircuit(comps, false).ledOn.has('d1'));
  assert.ok(!solveCircuit(comps, true).ledOn.has('d1'));
});

/* 8. 并联电阻等效电导 */
ok('两个并联电阻按等效电导求解，支路电流按阻值分配', () => {
  const comps = [
    C('b1', 'battery', ['a2', 'j2'], { voltage: 6 }),
    C('r1', 'resistor', ['a2', 'a4'], { resistance: 100 }),
    C('r2', 'resistor', ['a2', 'a6'], { resistance: 300 }),
    C('w1', 'wire', ['e4', 'j4']),
    C('w2', 'wire', ['e6', 'j6']),
    C('w3', 'wire', ['j4', 'j2']),
    C('w4', 'wire', ['j6', 'j2']),
  ];
  const sol = solveCircuit(comps, false);
  const i1 = sol.branchCurrent.get(sol.branches.find(b => b.comp.id === 'r1'));
  const i2 = sol.branchCurrent.get(sol.branches.find(b => b.comp.id === 'r2'));
  // 忽略极小导线阻：I1≈60mA，I2≈20mA，比例 3:1
  assert.ok(Math.abs(i1 - 0.06) < 2e-4);
  assert.ok(Math.abs(i2 - 0.02) < 2e-4);
  assert.ok(Math.abs(i1 / i2 - 3) < 0.02);
});

console.log(`\n全部 ${pass} 项求解器测试通过 ✅`);
