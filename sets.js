/* ================= Logicstation — Sets =================
   Set expressions and laws carried over from Set Workbench, plus set-builder notation,
   power sets, cardinality, relations, the ZFC axioms and worked proofs. */
const SetLab = (() => {
  'use strict';
  /* ---------- members ---------- */
  function parseMembers(s) {
    const out = [], seen = new Set();
    s = s.trim().replace(/^\{/, '').replace(/\}$/, '');
    const parts = s.includes(',') ? s.split(',') : s.split(/\s+/);
    for (let p of parts) {
      p = p.trim(); if (!p) continue;
      const r = /^(-?\d+)\s*\.\.\s*(-?\d+)$/.exec(p);
      if (r) { let a = +r[1], b = +r[2]; const st = a <= b ? 1 : -1; for (let x = a, k = 0; k < 1000; x += st, k++) { const v = String(x); if (!seen.has(v)) { seen.add(v); out.push(v); } if (x === b) break; } continue; }
      if (!seen.has(p)) { seen.add(p); out.push(p); }
    }
    return out;
  }
  const isNum = x => /^-?\d+(\.\d+)?$/.test(x);
  function cmpEl(a, b) {
    const pa = /^\((.*), (.*)\)$/.exec(a), pb = /^\((.*), (.*)\)$/.exec(b);
    if (pa && pb) return cmpEl(pa[1], pb[1]) || cmpEl(pa[2], pb[2]);
    if (a[0] === '{' && b[0] === '{') return a.split(',').length - b.split(',').length || a.localeCompare(b);
    return isNum(a) && isNum(b) ? a - b : isNum(a) ? -1 : isNum(b) ? 1 : a.localeCompare(b);
  }
  const sortEls = arr => arr.slice().sort(cmpEl);
  const fmtSet = s => { const a = sortEls([...s]); return a.length ? '{' + a.join(', ') + '}' : '∅'; };

  /* ---------- expressions ---------- */
  const OPS = { union: '∪', inter: '∩', diff: '−', sym: 'Δ', prod: '×' };
  const TOK = [['∪', 'union'], ['|', 'union'], ['+', 'union'], ['∩', 'inter'], ['&', 'inter'], ['^', 'inter'], ['−', 'diff'], ['-', 'diff'], ['\\', 'diff'], ['Δ', 'sym'], ['△', 'sym'], ['⊕', 'sym'], ['×', 'prod'], ['*', 'prod'],
    ['′', 'post'], ["'", 'post'], ['ᶜ', 'post'], ['~', 'pre'], ['¬', 'pre'], ['∅', 'empty'], ['{}', 'empty'], ['℘', 'pow'], ['(', '('], [')', ')']];
  function tokenize(s) {
    const t = []; let i = 0;
    while (i < s.length) {
      const c = s[i]; if (/\s/.test(c)) { i++; continue; }
      const m = TOK.find(([k]) => s.startsWith(k, i)); if (m) { t.push({ t: m[1] }); i += m[0].length; continue; }
      const w = /^[A-Za-z][A-Za-z0-9_]*/.exec(s.slice(i));
      if (w) {
        const nx = s.slice(i + w[0].length).trimStart()[0];
        if ((w[0] === 'P' || w[0] === 'Pow') && nx === '(') t.push({ t: 'pow' });
        else t.push(w[0] === 'U' ? { t: 'U' } : { t: 'name', n: w[0] });
        i += w[0].length; continue;
      }
      throw new Error('I don’t recognise “' + c + '”.');
    }
    return t;
  }
  function parseExpr(s) {
    const t = tokenize(s); let p = 0; const peek = () => t[p] && t[p].t;
    const prod = () => { let l = un(); while (peek() === 'prod') { p++; l = { t: 'prod', a: l, b: un() }; } return l; };
    const un = () => { let l = inter(); while (['union', 'diff', 'sym'].includes(peek())) { const o = t[p++].t; l = { t: o, a: l, b: inter() }; } return l; };
    const inter = () => { let l = post(); while (peek() === 'inter') { p++; l = { t: 'inter', a: l, b: post() }; } return l; };
    const post = () => { let a = prim(); while (peek() === 'post') { p++; a = { t: 'comp', a }; } return a; };
    const prim = () => {
      const k = t[p]; if (!k) throw new Error('The expression ends too early.');
      if (k.t === 'pre') { p++; return { t: 'comp', a: post() }; }
      if (k.t === 'pow') { p++; if (peek() !== '(') throw new Error('Write the power set as ℘(A).'); p++; const e = prod(); if (peek() !== ')') throw new Error('A “(” is missing its “)”.'); p++; return { t: 'pow', a: e }; }
      if (k.t === '(') { p++; const e = prod(); if (peek() !== ')') throw new Error('A “(” is missing its “)”.'); p++; return e; }
      if (k.t === 'name') { p++; return { t: 'set', n: k.n }; }
      if (k.t === 'U') { p++; return { t: 'U' }; }
      if (k.t === 'empty') { p++; return { t: 'empty' }; }
      throw new Error('Expected a set but found “' + (OPS[k.t] || k.t) + '”.');
    };
    if (!t.length) throw new Error('Empty box.');
    const e = prod(); if (p < t.length) throw new Error('Unexpected “' + (OPS[t[p].t] || t[p].n || t[p].t) + '”.');
    return e;
  }
  const PREC = { prod: 1, union: 2, diff: 2, sym: 2, inter: 3 };
  function show(e) {
    switch (e.t) {
      case 'set': return e.n; case 'U': return 'U'; case 'empty': return '∅'; case 'pow': return '℘(' + show(e.a) + ')';
      case 'comp': { const s = show(e.a); return (['set', 'U', 'empty', 'comp', 'pow'].includes(e.a.t) ? s : '(' + s + ')') + '′'; }
    }
    const w = c => { const s = show(c); if (!PREC[c.t]) return s; if (c.t === e.t && (e.t === 'union' || e.t === 'inter')) return s; return '(' + s + ')'; };
    return w(e.a) + ' ' + OPS[e.t] + ' ' + w(e.b);
  }
  function namesIn(e, s) { s = s || new Set(); if (e.t === 'set') s.add(e.n); if (e.a) namesIn(e.a, s); if (e.b) namesIn(e.b, s); return s; }
  const hasProd = e => e.t === 'prod' || e.t === 'pow' || (e.a && hasProd(e.a)) || (e.b && hasProd(e.b));
  function evalSet(e, env, U) {
    switch (e.t) {
      case 'set': if (!env[e.n]) throw new Error('There is no set called ' + e.n + '.'); return new Set(env[e.n]);
      case 'U': return new Set(U); case 'empty': return new Set();
      case 'comp': { if (hasProd(e.a)) throw new Error('Complements are taken inside U, so they don’t work on products or power sets.'); const a = evalSet(e.a, env, U); return new Set([...U].filter(x => !a.has(x))); }
      case 'union': { const a = evalSet(e.a, env, U), b = evalSet(e.b, env, U); return new Set([...a, ...b]); }
      case 'inter': { const a = evalSet(e.a, env, U), b = evalSet(e.b, env, U); return new Set([...a].filter(x => b.has(x))); }
      case 'diff': { const a = evalSet(e.a, env, U), b = evalSet(e.b, env, U); return new Set([...a].filter(x => !b.has(x))); }
      case 'sym': { const a = evalSet(e.a, env, U), b = evalSet(e.b, env, U); return new Set([...[...a].filter(x => !b.has(x)), ...[...b].filter(x => !a.has(x))]); }
      case 'prod': {
        const a = sortEls([...evalSet(e.a, env, U)]), b = sortEls([...evalSet(e.b, env, U)]);
        if (a.length * b.length > 2000) throw new Error('That product has more than 2,000 pairs.');
        const o = new Set(); a.forEach(x => b.forEach(y => o.add('(' + x + ', ' + y + ')'))); return o;
      }
      case 'pow': {
        const a = sortEls([...evalSet(e.a, env, U)]);
        if (a.length > 10) throw new Error(`℘ of a ${a.length}-member set has ${(2 ** a.length).toLocaleString('en-GB')} members, too many to list. Try |℘(…)| for its size.`);
        const o = new Set(); for (let m = 0; m < (1 << a.length); m++) o.add(fmtSet(a.filter((_, i) => (m >> i) & 1)).replace('∅', '{}')); return o;
      }
    }
  }
  function evalBool(e, m) {
    switch (e.t) {
      case 'set': return !!m[e.n]; case 'U': return true; case 'empty': return false; case 'comp': return !evalBool(e.a, m);
      case 'union': return evalBool(e.a, m) || evalBool(e.b, m); case 'inter': return evalBool(e.a, m) && evalBool(e.b, m);
      case 'diff': return evalBool(e.a, m) && !evalBool(e.b, m); case 'sym': return evalBool(e.a, m) !== evalBool(e.b, m);
    }
    throw new Error('Products and power sets can’t go in a Venn diagram or a membership table.');
  }
  function toLogic(e) {
    const L = c => { const s = toLogic(c); return ['set', 'U', 'empty', 'comp'].includes(c.t) ? s : '(' + s + ')'; };
    switch (e.t) {
      case 'set': return 'x ∈ ' + e.n; case 'U': return '⊤'; case 'empty': return '⊥';
      case 'comp': return e.a.t === 'set' ? 'x ∉ ' + e.a.n : '¬' + L(e.a);
      case 'union': return L(e.a) + ' ∨ ' + L(e.b); case 'inter': return L(e.a) + ' ∧ ' + L(e.b);
      case 'diff': return L(e.a) + ' ∧ ¬' + L(e.b); case 'sym': return L(e.a) + ' ⊕ ' + L(e.b);
      case 'pow': return 'x ⊆ ' + show(e.a); case 'prod': return 'x = (a, b) with a ∈ ' + show(e.a) + ', b ∈ ' + show(e.b);
    }
  }
  /* the same identity as a sentence of propositional logic: sets become sentence letters */
  function toPL(e) {
    const W = c => { const s = toPL(c); return ['set', 'comp'].includes(c.t) ? s : '(' + s + ')'; };
    switch (e.t) {
      case 'set': return e.n; case 'U': return '⊤'; case 'empty': return '⊥';
      case 'comp': return '¬' + W(e.a);
      case 'union': return W(e.a) + ' ∨ ' + W(e.b); case 'inter': return W(e.a) + ' ∧ ' + W(e.b);
      case 'diff': return W(e.a) + ' ∧ ¬' + W(e.b); case 'sym': return '¬(' + toPL(e.a) + ' ↔ ' + toPL(e.b) + ')';
    }
    throw new Error('Only ∪ ∩ − Δ and ′ translate into propositional logic.');
  }
  function engSet(e, meaning) {
    const W = c => { const s = engSet(c, meaning); return ['set', 'U', 'empty', 'comp'].includes(c.t) ? s : '(' + s + ')'; };
    const nm = n => (meaning[n] || '').trim() || n;
    switch (e.t) {
      case 'set': return nm(e.n); case 'U': return 'everything'; case 'empty': return 'nothing';
      case 'comp': return 'things that are not ' + W(e.a); case 'union': return W(e.a) + ' or ' + W(e.b); case 'inter': return W(e.a) + ' that are also ' + W(e.b);
      case 'diff': return W(e.a) + ' that are not ' + W(e.b); case 'sym': return 'things that are ' + W(e.a) + ' or ' + W(e.b) + ', but not both';
      case 'prod': return 'pairs of ' + W(e.a) + ' with ' + W(e.b); case 'pow': return 'all the subsets of ' + W(e.a);
    }
  }
  function lawCheck(L, R, rel) {
    const names = sortEls([...new Set([...namesIn(L), ...namesIn(R)])]);
    const rows = []; let fail = null;
    for (let m = (1 << names.length) - 1; m >= 0; m--) {
      const env = {}; names.forEach((n, i) => { env[n] = !!((m >> (names.length - 1 - i)) & 1); });
      const l = evalBool(L, env), r = evalBool(R, env), ok = rel === 'eq' ? l === r : (!l || r);
      rows.push({ env, l, r, ok }); if (!ok && !fail) fail = env;
    }
    return { names, rows, holds: !fail, fail };
  }

  /* ---------- set-builder conditions ---------- */
  const isPrime = n => { if (n < 2 || n % 1) return false; for (let k = 2; k * k <= n; k++) if (n % k === 0) return false; return true; };
  const isSquare = n => n >= 0 && Number.isInteger(Math.sqrt(n));
  function condAtom(raw, v, sets) {
    let s = raw.trim().replace(/^\((.*)\)$/, '$1').trim();
    let neg = false;
    const vx = new RegExp('^' + v + '\\s+', 'i');
    let m;
    if ((m = new RegExp('^(\\d+)\\s*(?:\\||divides)\\s*' + v + '$').exec(s))) { const k = +m[1]; return { f: x => isNum(x) && +x % k === 0, en: `divisible by ${k}`, lg: `${k} | ${v}` }; }
    if ((m = new RegExp('^(?:' + v + '\\s*)?(?:mod|%)\\s*(\\d+)\\s*(=|≠|!=)\\s*(\\d+)$').exec(s))) { const k = +m[1], r = +m[3], eq = m[2] === '='; return { f: x => isNum(x) && ((((+x % k) + k) % k === r) === eq), en: `${eq ? '' : 'not '}congruent to ${r} mod ${k}`, lg: `${v} mod ${k} ${eq ? '=' : '≠'} ${r}` }; }
    s = s.replace(vx, '').replace(/^is\s+/, '');
    if (/^(?:not\s+|¬\s*)/.test(s)) { neg = true; s = s.replace(/^(?:not\s+|¬\s*)/, ''); }
    s = s.replace(/^(?:an?\s+)/, '').replace(/\s+numbers?$/, '').trim();
    const wrap = (f, en, lg) => (neg ? { f: x => !f(x), en: 'not ' + en, lg: '¬(' + (lg || v + ' is ' + en) + ')' } : { f, en, lg: lg || v + ' is ' + en });
    const num = f => x => isNum(x) && f(+x);
    if (/^even$/.test(s)) return wrap(num(n => n % 2 === 0), 'even');
    if (/^odd$/.test(s)) return wrap(num(n => Math.abs(n % 2) === 1), 'odd');
    if (/^prime$/.test(s)) return wrap(num(isPrime), 'prime');
    if (/^(?:perfect\s+)?square$/.test(s)) return wrap(num(isSquare), 'a square number');
    if (/^positive$/.test(s)) return wrap(num(n => n > 0), 'positive');
    if (/^negative$/.test(s)) return wrap(num(n => n < 0), 'negative');
    if ((m = /^multiple of (-?\d+)$/.exec(s)) || (m = /^divisible by (-?\d+)$/.exec(s))) { const k = +m[1]; return wrap(num(n => n % k === 0), `a multiple of ${k}`); }
    if ((m = /^(?:factor|divisor) of (-?\d+)$/.exec(s)) || (m = /^divides (-?\d+)$/.exec(s))) { const k = +m[1]; return wrap(num(n => n !== 0 && k % n === 0), `a factor of ${k}`); }
    const CMP = { '<': (a, b) => a < b, '>': (a, b) => a > b, '≤': (a, b) => a <= b, '<=': (a, b) => a <= b, '≥': (a, b) => a >= b, '>=': (a, b) => a >= b, '=': (a, b) => a === b, '≠': (a, b) => a !== b, '!=': (a, b) => a !== b };
    const WORD = [['less than or equal to', '≤'], ['greater than or equal to', '≥'], ['at most', '≤'], ['at least', '≥'], ['less than', '<'], ['greater than', '>'], ['more than', '>'], ['bigger than', '>'], ['smaller than', '<'], ['equal to', '='], ['under', '<'], ['over', '>']];
    for (const [w, op] of WORD) if (s.startsWith(w + ' ')) { s = op + s.slice(w.length); break; }
    if ((m = /^(<=|>=|!=|<|>|≤|≥|=|≠)\s*(.+)$/.exec(s))) {
      const op = m[1], rhs = m[2].trim();
      const o = op.replace('<=', '≤').replace('>=', '≥').replace('!=', '≠');
      const W = { '<': 'less than', '>': 'greater than', '≤': 'at most', '≥': 'at least', '=': 'equal to', '≠': 'not equal to' }[o];
      if (isNum(rhs)) { const k = +rhs; return wrap(num(n => CMP[op](n, k)), `${W} ${k}`, `${v} ${o} ${k}`); }
      if (o === '=' || o === '≠') return wrap(x => (x === rhs) === (o === '='), `${W} ${rhs}`, `${v} ${o} ${rhs}`);
    }
    if ((m = /^(∈|in|a member of|an element of)\s+([A-Za-z]\w*)$/.exec(s))) { const n = m[2]; if (!sets[n]) throw new Error(`There’s no set called ${n} yet.`); return wrap(x => sets[n].includes(x), `in ${n}`, `${v} ∈ ${n}`); }
    if ((m = /^(∉|not in)\s+([A-Za-z]\w*)$/.exec(s))) { const n = m[2]; if (!sets[n]) throw new Error(`There’s no set called ${n} yet.`); return wrap(x => !sets[n].includes(x), `not in ${n}`, `${v} ∉ ${n}`); }
    throw new Error(`I can’t read the condition “${raw.trim()}”. Try even, odd, prime, square, multiple of 3, factor of 12, ${v} > 4, ${v} mod 3 = 1, ${v} ∈ A.`);
  }
  function parseCond(s, v, sets) {
    s = s.replace(new RegExp('(-?\\d+)\\s*(<=|<|≤)\\s*' + v + '\\s*(<=|<|≤)\\s*(-?\\d+)', 'g'), (_, a, o1, o2, b) => `${v} ${o1 === '<' ? '>' : '≥'} ${a} and ${v} ${o2 === '<' ? '<' : '≤'} ${b}`);
    s = s.replace(/between (-?\d+) and (-?\d+)/g, (_, a, b) => `≥ ${a} and ${v} ≤ ${b}`);
    const ors = s.split(/\s+(?:or|∨)\s+/);
    const parts = ors.map(o => o.split(/\s+(?:and|∧)\s+|\s*,\s*/).map(a => condAtom(a, v, sets)));
    return {
      f: x => parts.some(ands => ands.every(a => a.f(x))),
      en: parts.map(ands => ands.map(a => a.en).join(' and ')).join(' or '),
      lg: parts.map(ands => ands.map(a => a.lg).join(' ∧ ')).map(x => (parts.length > 1 && / ∧ /.test(x) ? '(' + x + ')' : x)).join(' ∨ '),
      multi: parts.length > 1,
    };
  }
  /* A definition is a roster {1, 2, 3} or 1..12, set-builder {x ∈ U | condition}, or an expression of earlier sets. */
  function parseDef(text, sets, U) {
    const t = text.trim();
    if (!t) return { members: [], kind: 'roster', en: 'nothing yet' };
    const sb = /^\{\s*([a-z])\s*(?:(?:∈|in)\s*([A-Za-z]\w*))?\s*(?:\||:|such that)\s*(.+)\}$/.exec(t);
    if (sb) {
      const v = sb[1], dom = sb[2] || 'U';
      const base = dom === 'U' ? U : sets[dom];
      if (!base) throw new Error(`There’s no set called ${dom} yet.`);
      const c = parseCond(sb[3].trim(), v, sets);
      return { members: base.filter(c.f), kind: 'builder', en: `the members of ${dom} that are ${c.en}`, logic: `${v} ∈ ${dom} ∧ ${c.multi ? '(' + c.lg + ')' : c.lg}`, v };
    }
    const looksExpr = /[∪∩−Δ′×℘()'~¬&^\\*+]/.test(t) || t === 'U' || t === '∅' || (/^[A-Za-z]\w*$/.test(t) && !!sets[t]);
    if (/^\{[^|:]*\}$/.test(t) || !looksExpr) return { members: parseMembers(t), kind: 'roster' };
    const e = parseExpr(t);
    if (hasProd(e)) throw new Error('Define products and power sets in the calculator below, not as a named set.');
    return { members: sortEls([...evalSet(e, sets, U)]), kind: 'expr', expr: e };
  }

  /* ---------- data ---------- */
  const DEFAULT = () => ({
    U: { text: '1..20', m: 'whole numbers from 1 to 20' },
    list: [
      { l: 'A', text: '{x ∈ U | x is even}', m: 'even numbers' },
      { l: 'B', text: '{x ∈ U | multiple of 3}', m: 'multiples of 3' },
      { l: 'C', text: '{x ∈ U | prime}', m: 'primes' },
    ],
    calc: '(A ∪ B)′', law: { l: '(A ∪ B)′', r: 'A′ ∩ B′', rel: 'eq' }, venn: ['A', 'B', 'C'], shade: 'A ∩ B', tab: 'laws',
  });
  let S = DEFAULT();
  try { const saved = JSON.parse(localStorage.getItem('logicstation.sets') || 'null'); if (saved && saved.list && saved.U) S = Object.assign(DEFAULT(), saved); } catch (e) { /* none saved */ }
  const save = () => { try { localStorage.setItem('logicstation.sets', JSON.stringify(S)); } catch (e) { /* storage unavailable */ } };

  function env() {
    const errs = {}, sets = {}, info = {}, meaning = {};
    let U = [];
    try { U = parseMembers(S.U.text); } catch (e) { errs.U = e.message; }
    S.list.forEach((s, i) => {
      const l = s.l.trim();
      if (!/^[A-Za-z]\w*$/.test(l) || l === 'U' || l === 'P') { errs[i] = l ? `“${l}” can’t be a set name (U and P are taken).` : 'Give this set a name.'; return; }
      try { const d = parseDef(s.text, sets, U); sets[l] = d.members; info[l] = d; meaning[l] = s.m; }
      catch (e) { errs[i] = e.message; }
    });
    const outside = [...new Set(Object.values(sets).flat())].filter(x => !U.includes(x));
    return { U, sets, info, meaning, errs, outside };
  }

  const LAWS = [
    ['De Morgan (∪)', '(A ∪ B)′', 'A′ ∩ B′', 'eq'], ['De Morgan (∩)', '(A ∩ B)′', 'A′ ∪ B′', 'eq'],
    ['Distributive', 'A ∩ (B ∪ C)', '(A ∩ B) ∪ (A ∩ C)', 'eq'], ['Absorption', 'A ∪ (A ∩ B)', 'A', 'eq'],
    ['Difference', 'A − B', 'A ∩ B′', 'eq'], ['Symmetric difference', 'A Δ B', '(A − B) ∪ (B − A)', 'eq'],
    ['Double complement', 'A′′', 'A', 'eq'], ['Intersection is inside', 'A ∩ B', 'A', 'sub'],
    ['Difference isn’t associative', 'A − (B − C)', '(A − B) − C', 'eq'], ['Union isn’t inside', 'A ∪ B', 'A', 'sub'],
  ];
  const ZF = [
    { h: 'Extensionality', fm: '∀A ∀B (∀x (x ∈ A ↔ x ∈ B) → A = B)', p: 'Sets with exactly the same members are the same set. Order and repetition don’t matter: {1, 2} = {2, 1, 1}.', use: 'Every “same members” proof ends with this axiom.' },
    { h: 'Empty set', fm: '∃E ∀x (x ∉ E)', p: 'There is a set with no members, written ∅. By Extensionality there is only one.', use: 'Often derived from Infinity and Separation instead of being assumed.' },
    { h: 'Pairing', fm: '∀a ∀b ∃P ∀x (x ∈ P ↔ x = a ∨ x = b)', p: 'For any a and b there is the set {a, b}. With a = b this gives {a}.', use: 'Lets you build ordered pairs (a, b) = {{a}, {a, b}}, and from them functions and Cartesian products.' },
    { h: 'Union', fm: '∀F ∃V ∀x (x ∈ V ↔ ∃Y (Y ∈ F ∧ x ∈ Y))', p: 'For any collection of sets, the set of everything in at least one of them exists: ⋃F. A ∪ B is ⋃{A, B}.', use: 'Combined with Pairing it gives the ∪ you use in the calculator.' },
    { h: 'Power set', fm: '∀A ∃P ∀S (S ∈ P ↔ S ⊆ A)', p: 'For any set A, the set of all its subsets, ℘(A), exists.', use: 'Cantor’s theorem shows ℘(A) is always strictly bigger than A.', demo: '|℘(A)|' },
    { h: 'Separation (schema)', fm: '∀A ∃S ∀x (x ∈ S ↔ x ∈ A ∧ φ(x))', p: 'From any existing set you can carve out the members with a property φ. This is set-builder notation {x ∈ A | φ(x)}.', use: 'It only cuts down a set you already have, which is how ZF avoids Russell’s paradox.', demo: 'builder' },
    { h: 'Replacement (schema)', fm: '∀A (∀x ∈ A ∃!y φ(x, y) → ∃B ∀y (y ∈ B ↔ ∃x ∈ A φ(x, y)))', p: 'If a formula φ assigns exactly one y to each x in A, the collection of those y is a set: the image of A.', use: 'Needed for large constructions such as the ordinal ω + ω.' },
    { h: 'Infinity', fm: '∃I (∅ ∈ I ∧ ∀x (x ∈ I → x ∪ {x} ∈ I))', p: 'There is an infinite set. It contains 0 = ∅, 1 = {∅}, 2 = {∅, {∅}}, and so on.', use: 'This is where the natural numbers come from.' },
    { h: 'Foundation (Regularity)', fm: '∀A (A ≠ ∅ → ∃y (y ∈ A ∧ y ∩ A = ∅))', p: 'Every non-empty set has a member that shares nothing with it.', use: 'Rules out sets that contain themselves and endless chains … ∈ x₂ ∈ x₁ ∈ x₀.' },
    { h: 'Choice (the C in ZFC)', fm: '∀F (∅ ∉ F → ∃f (f : F → ⋃F ∧ ∀X ∈ F f(X) ∈ X))', p: 'From any collection of non-empty sets you can choose one member of each.', use: 'Independent of the other axioms: Gödel (1938) showed it can’t be disproved from them and Cohen (1963) that it can’t be proved.' },
  ];
  const PROOFS = [
    { h: 'A ∩ B ⊆ A', steps: [['Let x ∈ A ∩ B.', 'assume, to show x ∈ A'], ['x ∈ A and x ∈ B.', 'definition of ∩'], ['x ∈ A.', '∧ elimination'], ['Every member of A ∩ B is in A, so A ∩ B ⊆ A.', 'definition of ⊆']], pl: '⊢ A ∧ B → A' },
    { h: 'De Morgan: (A ∪ B)′ = A′ ∩ B′', steps: [['x ∈ (A ∪ B)′ ⟺ x ∈ U and x ∉ A ∪ B', 'definition of ′'], ['⟺ x ∈ U and not (x ∈ A or x ∈ B)', 'definition of ∪'], ['⟺ x ∈ U and x ∉ A and x ∉ B', 'De Morgan in logic: ¬(p ∨ q) ↔ ¬p ∧ ¬q'], ['⟺ x ∈ A′ and x ∈ B′', 'definition of ′'], ['⟺ x ∈ A′ ∩ B′', 'definition of ∩'], ['Same members, so the sets are equal.', 'Extensionality']], pl: '⊢ ¬(A ∨ B) ↔ ¬A ∧ ¬B' },
    { h: '∅ ⊆ A, for every set A', steps: [['To show: for every x, if x ∈ ∅ then x ∈ A.', 'definition of ⊆'], ['x ∈ ∅ is false for every x.', 'definition of ∅'], ['A conditional with a false “if” part is true.', 'truth table for →'], ['So ∅ ⊆ A, whatever A is.', 'vacuous truth']] },
    { h: 'If A ⊆ B and B ⊆ C then A ⊆ C', steps: [['Assume A ⊆ B and B ⊆ C, and let x ∈ A.', 'assumptions'], ['x ∈ B.', 'A ⊆ B'], ['x ∈ C.', 'B ⊆ C'], ['So every member of A is in C: A ⊆ C.', 'definition of ⊆']], pl: 'A → B, B → C ⊢ A → C' },
    { h: '|℘(A)| = 2ⁿ when |A| = n', steps: [['A subset S of A is fixed by deciding, for each member of A, whether it is in S.', 'Extensionality'], ['There are 2 choices for each of the n members, made independently.', 'counting'], ['So there are 2 × 2 × … × 2 = 2ⁿ subsets.', 'multiplication principle'], ['Formally: adding a new member a doubles the count, as every old subset appears once without a and once with it.', 'induction on n']] },
    { h: 'Cantor: no set maps onto its power set', steps: [['Suppose f : A → ℘(A) is onto.', 'assume, for contradiction'], ['Let D = {x ∈ A | x ∉ f(x)}.', 'Separation'], ['D ⊆ A, so D ∈ ℘(A), and D = f(d) for some d ∈ A.', 'Power set; f is onto'], ['If d ∈ D, then d ∉ f(d) = D.', 'definition of D'], ['If d ∉ D, then d ∉ f(d), so d ∈ D.', 'definition of D'], ['Either way d ∈ D ↔ d ∉ D, a contradiction.', '¬ elimination'], ['So no such f exists: ℘(A) is strictly bigger than A, even when A is infinite.', 'indirect proof']] },
    { h: 'Russell’s paradox, and how ZF avoids it', steps: [['Naively, any property defines a set. Take R = {x | x ∉ x}.', 'unrestricted comprehension'], ['Then R ∈ R ↔ R ∉ R.', 'definition of R'], ['That is a contradiction, so unrestricted comprehension is inconsistent.', 'logic'], ['ZF only allows {x ∈ A | x ∉ x}, carved out of an existing set A.', 'Separation'], ['The same argument now proves something harmless: this set is not a member of A.', 'so no set contains everything']] },
  ];

  /* ---------- views ---------- */
  const kp = () => ['∪', '∩', '−', 'Δ', '′', '×', '℘(', '(', ')', 'U', '∅', '|', '⊆', '=', '∈'].concat(S.list.map(s => s.l).filter(Boolean));
  const keypad = target => `<div class="keypad">${kp().map(k => `<button data-st-ins="${esc(k)}" data-st-target="${target}">${esc(k)}</button>`).join('')}</div>`;

  function translate() {
    const v = state.analysis && state.analysis.views.syl;
    return `<div class="card"><h2>Define your sets</h2><p class="muted small" style="margin:4px 0 0">List members <span class="mono">{2, 4, 6}</span> or a range <span class="mono">1..20</span>, use set-builder notation <span class="mono">{x ∈ U | x is even}</span>, or build from earlier sets <span class="mono">A ∩ B</span>.</p>
      <h3>UNIVERSE U</h3>
      <div class="setrow"><span class="setname">U</span><input type="text" data-st-u="text" value="${esc(S.U.text)}" aria-label="Members of U"><input type="text" data-st-u="m" value="${esc(S.U.m)}" placeholder="what it stands for" aria-label="Meaning of U"></div>
      <div class="setout" id="st-out-U"></div>
      <h3>SETS</h3>
      ${S.list.map((s, i) => `<div class="setrow"><input class="setname" type="text" data-st-l="${i}" value="${esc(s.l)}" aria-label="Name of set ${i + 1}" maxlength="3"><input type="text" data-st-text="${i}" value="${esc(s.text)}" aria-label="Definition of ${esc(s.l)}" spellcheck="false" autocapitalize="off"><input type="text" data-st-m="${i}" value="${esc(s.m)}" placeholder="what it stands for" aria-label="Meaning of ${esc(s.l)}"><button class="btn ghost small" data-st-del="${i}" aria-label="Remove ${esc(s.l)}">×</button></div><div class="setout" id="st-out-${i}"></div>`).join('')}
      <div class="row" style="margin-top:10px"><button class="btn ghost small" data-st-add="1" ${S.list.length >= 6 ? 'disabled' : ''}>+ Add a set</button><button class="btn ghost small" data-st-reset="1">Reset examples</button></div></div>
    <div class="card"><h2>Calculate</h2><p class="muted small" style="margin:4px 0 0">Try <span class="mono">A ∩ B′</span>, <span class="mono">℘(C)</span>, <span class="mono">|A × B|</span>, <span class="mono">A ∩ B ⊆ A</span> or <span class="mono">7 ∈ C</span>.</p>
      ${keypad('st-calc')}<input type="text" id="st-calc" value="${esc(S.calc)}" class="mono" spellcheck="false" autocapitalize="off" aria-label="Set expression"><div id="st-calc-out" style="margin-top:10px"></div></div>
    ${v && v.applicable ? sylAsSets(v) : ''}`;
  }
  function sylAsSets(v) {
    const r = v.res, D = v.D;
    const one = c => {
      const s = termNoun(c.S, D), p = termNoun(c.P, D), S1 = c.S.replace('#', ''), P1 = c.P;
      return { A: [`${S1} ⊆ ${P1}`, `every one of the ${s} is among the ${p}`], E: [`${S1} ∩ ${P1} = ∅`, `no ${s} are ${p}`], I: [`${S1} ∩ ${P1} ≠ ∅`, `at least one of the ${s} is among the ${p}`], O: [`${S1} − ${P1} ≠ ∅`, `at least one of the ${s} is outside the ${p}`] }[c.form];
    };
    const rows = [['P1', r.maj], ['P2', r.min], ['∴', r.conc]].map(([l, c]) => { const [f, en] = one(c); return `<div class="step"><span class="step-label">${l}</span><div><div class="formula">${esc(f)}</div><div class="small muted">${esc(en)}</div></div></div>`; }).join('');
    return `<div class="card"><h2>Your argument as sets</h2><p class="muted small" style="margin:4px 0 10px">A categorical argument is a claim about classes. “All” is ⊆, “no” is an empty overlap, “some” is a non-empty one.</p><div class="steps">${rows}</div>
      <p class="small" style="margin:10px 0 0">${v.verdict === 'invalid' ? 'The premises leave room for a region the conclusion says is empty or non-empty, which is exactly what the Venn diagram in Categorical → Prove shows.' : 'Whenever the first two hold, the third must: the region facts force it.'}</p></div>`;
  }
  function refresh() {
    const E = env();
    const o = document.getElementById('st-out-U');
    if (o) o.innerHTML = E.errs.U ? `<span class="err">${esc(E.errs.U)}</span>` : `<span class="mono">${esc(fmtSet(E.U))}</span> <span class="muted small">|U| = ${E.U.length}</span>`;
    S.list.forEach((s, i) => {
      const box = document.getElementById('st-out-' + i); if (!box) return;
      if (E.errs[i]) { box.innerHTML = `<span class="err">${esc(E.errs[i])}</span>`; return; }
      const d = E.info[s.l];
      const extra = d.kind === 'builder' ? `<div class="small muted">${esc(s.l)} is ${esc(d.en)}. In logic: <span class="mono">x ∈ ${esc(s.l)} ↔ ${esc(d.logic)}</span></div>` : d.kind === 'expr' ? `<div class="small muted">${esc(cap(engSet(d.expr, E.meaning)))}. In logic: <span class="mono">x ∈ ${esc(s.l)} ↔ ${esc(toLogic(d.expr))}</span></div>` : '';
      box.innerHTML = `<span class="mono">${esc(s.l)} = ${esc(fmtSet(d.members))}</span> <span class="muted small">|${esc(s.l)}| = ${d.members.length}</span>${extra}`;
    });
    if (E.outside.length && o && !E.errs.U) o.innerHTML += `<div class="err small">Not in U: ${esc(E.outside.join(', '))}. Complements won’t include them.</div>`;
    calc(E);
    const lo = document.getElementById('st-law-out'); if (lo) lo.innerHTML = lawHTML(E);
    const vo = document.getElementById('st-venn'); if (vo) vo.innerHTML = vennHTMLSets(E);
  }
  function calc(E) {
    const box = document.getElementById('st-calc-out'); if (!box) return;
    const t = S.calc.trim(); if (!t) { box.innerHTML = ''; return; }
    try {
      let m;
      if ((m = /^\|(.+)\|$/.exec(t))) {
        const e = parseExpr(m[1]);
        if (e.t === 'pow') { const n = evalSet(e.a, E.sets, E.U).size; box.innerHTML = `<div class="big">${(2 ** n).toLocaleString('en-GB')}</div><p class="small muted" style="margin:6px 0 0">|${esc(show(e))}| = 2<sup>${n}</sup>, because ${esc(show(e.a))} has ${n} members.</p>`; return; }
        const n = evalSet(e, E.sets, E.U).size;
        box.innerHTML = `<div class="big">${n}</div><p class="small muted" style="margin:6px 0 0">|${esc(show(e))}|, the number of ${esc(engSet(e, E.meaning))}.</p>`; return;
      }
      if ((m = /^(.+?)\s*(∈|∉)\s*(.+)$/.exec(t))) {
        const el = m[1].trim(), e = parseExpr(m[3]), X = evalSet(e, E.sets, E.U), inn = X.has(el), want = m[2] === '∈';
        box.innerHTML = `<span class="badge big ${inn === want ? 'ok' : 'bad'}">${inn === want ? 'True' : 'False'}</span> <span class="muted">${esc(el)} ${inn ? 'is' : 'is not'} in ${esc(show(e))} = ${esc(fmtSet(X))}</span>`; return;
      }
      if ((m = /^(.+?)\s*(⊆|⊂|⊇|⊃|=|≠)\s*(.+)$/.exec(t))) {
        const L = parseExpr(m[1]), R = parseExpr(m[3]), X = evalSet(L, E.sets, E.U), Y = evalSet(R, E.sets, E.U), op = m[2];
        const xy = sortEls([...X].filter(x => !Y.has(x))), yx = sortEls([...Y].filter(y => !X.has(y)));
        const sub = !xy.length, sup = !yx.length, eq = sub && sup;
        const ok = { '⊆': sub, '⊂': sub && !eq, '⊇': sup, '⊃': sup && !eq, '=': eq, '≠': !eq }[op];
        const why = ok ? (op === '≠' ? `They differ: ${esc((xy.length ? xy : yx).slice(0, 6).join(', '))}.` : 'Checked member by member.') : (op === '⊆' || op === '⊂' || op === '=') && xy.length ? `${esc(xy.slice(0, 8).join(', '))} ${xy.length === 1 ? 'is' : 'are'} in ${esc(show(L))} but not ${esc(show(R))}.` : yx.length ? `${esc(yx.slice(0, 8).join(', '))} ${yx.length === 1 ? 'is' : 'are'} in ${esc(show(R))} but not ${esc(show(L))}.` : 'They are equal, so not a proper subset.';
        box.innerHTML = `<div class="verdict"><span class="badge big ${ok ? 'ok' : 'bad'}">${ok ? 'True' : 'False'}</span><span class="muted">for these sets. ${why}</span></div><p class="small" style="margin:8px 0 0">To test whether it holds for <i>every</i> choice of sets, use Prove → Laws.</p>`; return;
      }
      const e = parseExpr(t), X = evalSet(e, E.sets, E.U);
      const prob = !hasProd(e) && E.U.length ? `<div class="stat"><div class="k">P if all of U equally likely</div><div class="v">${X.size}/${E.U.length} = ${(X.size / E.U.length * 100).toFixed(1).replace(/\.0$/, '')}%</div></div>` : '';
      box.innerHTML = `<div class="mono setres">${esc(show(e))} = ${esc(fmtSet(X))}</div>
        <p style="margin:8px 0 0">${esc(cap(engSet(e, E.meaning)))}.</p>
        <div class="stats" style="margin-top:10px"><div class="stat"><div class="k">size</div><div class="v">${X.size}</div></div>${prob}</div>
        <p class="small muted" style="margin:8px 0 0">In logic: <span class="mono">x ∈ ${esc(show(e))} ↔ ${esc(toLogic(e))}</span></p>`;
    } catch (err) { box.innerHTML = `<span class="err">${esc(err.message)}</span>`; }
  }

  function prove() {
    const tab = S.tab;
    const tabs = `<div class="tabs" role="tablist">${[['laws', 'Laws'], ['zf', 'ZFC axioms'], ['proofs', 'Proofs']].map(([k, n]) => `<button role="tab" aria-selected="${tab === k}" class="${tab === k ? 'on' : ''}" data-st-tab="${k}">${n}</button>`).join('')}</div>`;
    if (tab === 'zf') return tabs + `<div class="card"><h2>The axioms of ZFC</h2><p class="muted small" style="margin:4px 0 0">Zermelo–Fraenkel set theory with Choice: the standard foundation for mathematics. Everything is a set, and these axioms say which sets exist.</p></div>
      <div class="lib">${ZF.map(z => `<article class="item"><h4>${esc(z.h)}</h4><div class="fm">${esc(z.fm)}</div><p>${esc(z.p)}</p><p class="spot">${esc(z.use)}</p>${z.demo ? `<div class="acts"><button class="btn ghost small" data-st-demo="${esc(z.demo)}">Try it</button></div>` : ''}</article>`).join('')}</div>
      <p class="small"><a href="https://plato.stanford.edu/entries/set-theory/" target="_blank" rel="noopener">Read: Set Theory (SEP)</a> · <a href="https://plato.stanford.edu/entries/axiom-choice/" target="_blank" rel="noopener">The Axiom of Choice (SEP)</a></p>`;
    if (tab === 'proofs') return tabs + `<div class="card"><h2>Proofs about sets</h2><p class="muted small" style="margin:4px 0 0">Most set proofs “chase an element”: take any x on one side and show it lands on the other. Each step leans on a definition or a rule of logic.</p></div>
      ${PROOFS.map(p => `<div class="card"><h2 class="mono" style="font-size:18px">${esc(p.h)}</h2><ol class="proofsteps">${p.steps.map(([s, j]) => `<li><span>${esc(s)}</span><span class="just">${esc(j)}</span></li>`).join('')}</ol>${p.pl ? `<div class="acts" style="margin-top:8px"><button class="btn ghost small" data-load="${esc(p.pl)}">Same proof in propositional logic</button></div>` : ''}</div>`).join('')}`;
    const L = S.law;
    return tabs + `<div class="card"><h2>Does it hold for every set?</h2><p class="muted small" style="margin:4px 0 10px">A membership table checks every combination of in and out, so it covers all possible sets, not just yours.</p>
      <div class="chips">${LAWS.map(([n, l, r, rel], i) => `<button class="chip ${L.l === l && L.r === r ? 'on' : ''}" data-st-law="${i}">${esc(n)}</button>`).join('')}</div>
      ${keypad('st-law-l')}
      <div class="lawrow"><input type="text" id="st-law-l" class="mono" value="${esc(L.l)}" aria-label="Left side" spellcheck="false" autocapitalize="off"><div class="seg"><button data-st-rel="eq" class="${L.rel === 'eq' ? 'on' : ''}">=</button><button data-st-rel="sub" class="${L.rel === 'sub' ? 'on' : ''}">⊆</button></div><input type="text" id="st-law-r" class="mono" value="${esc(L.r)}" aria-label="Right side" spellcheck="false" autocapitalize="off"></div></div>
      <div id="st-law-out"></div>`;
  }
  function lawHTML() {
    const L = S.law;
    try {
      const l = parseExpr(L.l), r = parseExpr(L.r), res = lawCheck(l, r, L.rel), sym = L.rel === 'eq' ? '=' : '⊆';
      const n = res.names;
      if (n.length > 5) return '<div class="card">Use at most five set names.</div>';
      const rows = res.rows.map(row => `<tr class="${row.ok ? '' : 'counter'}">${n.map(k => `<td class="${row.env[k] ? 't' : 'f'}">${row.env[k] ? 1 : 0}</td>`).join('')}<td class="pc ${row.l ? 't' : 'f'}">${row.l ? 1 : 0}</td><td class="${row.r ? 't' : 'f'}">${row.r ? 1 : 0}</td></tr>`).join('');
      let plSeq = '';
      try { plSeq = '⊢ ' + toPL(l) + (L.rel === 'eq' ? ' ↔ ' : ' → ') + toPL(r); } catch (e) { plSeq = ''; }
      const fail = res.fail ? n.map(k => (res.fail[k] ? 'in ' : 'not in ') + k).join(', ') : '';
      return `<div class="card"><div class="verdict"><span class="badge big ${res.holds ? 'ok' : 'bad'}">${res.holds ? 'Holds for all sets' : 'Fails'}</span><span class="mono">${esc(show(l))} ${sym} ${esc(show(r))}</span></div>
        <p style="margin:10px 0 0">${res.holds ? (L.rel === 'eq' ? 'Every possible element is in both sides or neither.' : 'No possible element is on the left without being on the right.') : `A counterexample: an element that is ${esc(fail)} is ${L.rel === 'eq' ? 'on one side but not the other' : 'on the left but not the right'}.`}</p></div>
        <div class="tt-wrap"><table class="tt"><thead><tr>${n.map(k => `<th>${esc(k)}</th>`).join('')}<th class="pc">${esc(show(l))}</th><th>${esc(show(r))}</th></tr></thead><tbody>${rows}</tbody></table></div>
        <p class="small muted">1 = the element is in that set. Highlighted rows break the law.</p>
        <div class="card"><h3 style="margin-top:0">THE SAME LAW IN LOGIC</h3><p class="mono" style="margin:0">∀x (${esc(toLogic(l))} ${L.rel === 'eq' ? '↔' : '→'} ${esc(toLogic(r))})</p>
        ${plSeq ? `<p class="small" style="margin:8px 0">Read each set as a sentence letter and the law ${res.holds ? 'is a tautology' : 'is not a tautology'}: <span class="mono">${esc(plSeq)}</span></p><button class="btn ghost small" data-load="${esc(plSeq)}">Check it in propositional logic</button>` : ''}</div>`;
    } catch (err) { return `<div class="card"><span class="err">${esc(err.message)}</span></div>`; }
  }

  function diagram() {
    const E = env(), names = S.list.map(s => s.l).filter(l => E.sets[l]);
    return `<div class="card"><h2>Venn diagram</h2><p class="muted small" style="margin:4px 0 10px">Pick up to three sets. The numbers count the members in each region; shade any expression to see its region.</p>
      <div class="chips">${names.map(l => `<button class="chip ${S.venn.includes(l) ? 'on' : ''}" data-st-venn="${esc(l)}">${esc(l)}</button>`).join('')}</div>
      ${keypad('st-shade')}<input type="text" id="st-shade" class="mono" value="${esc(S.shade)}" placeholder="Shade, e.g. A ∩ B′" aria-label="Expression to shade" spellcheck="false" autocapitalize="off">
      <div id="st-venn" style="margin-top:10px"></div></div>`;
  }
  function vennHTMLSets(E) {
    const names = S.venn.filter(n => E.sets[n]).slice(0, 3), n = names.length;
    if (!n) return '<p class="muted">Pick a set above.</p>';
    let shade = null, shadeErr = '';
    if (S.shade.trim()) {
      try {
        const e = parseExpr(S.shade);
        const extra = [...namesIn(e)].filter(x => !names.includes(x));
        if (extra.length) throw new Error(`Add ${extra.join(', ')} to the diagram to shade that.`);
        shade = g => { const m = {}; names.forEach((nm, i) => { m[nm] = !!((g >> i) & 1); }); return evalBool(e, m); };
      } catch (err) { shadeErr = err.message; }
    }
    const W = 360, H = n === 1 ? 210 : n === 2 ? 230 : 290, r = n === 1 ? 78 : 72;
    const C = n === 1 ? [[180, 108]] : n === 2 ? [[135, 116], [225, 116]] : [[136, 104], [224, 104], [180, 182]];
    const inside = (x, y, i) => (x - C[i][0]) ** 2 + (y - C[i][1]) ** 2 <= r * r;
    const acc = {}; for (let x = 10; x < W - 10; x += 3) for (let y = 10; y < H - 10; y += 3) { let m = 0; for (let i = 0; i < n; i++) if (inside(x, y, i)) m |= 1 << i; if (!m) continue; const a = acc[m] || (acc[m] = [0, 0, 0]); a[0] += x; a[1] += y; a[2]++; }
    const ctr = { 0: [W - 34, H - 24] }; for (const m in acc) ctr[m] = [acc[m][0] / acc[m][2], acc[m][1] / acc[m][2]];
    const sets = names.map(nm => new Set(E.sets[nm]));
    const regionEls = [...Array(1 << n)].map(() => []);
    E.U.forEach(x => { let m = 0; sets.forEach((s, i) => { if (s.has(x)) m |= 1 << i; }); regionEls[m].push(x); });
    const u = 'sv' + Math.random().toString(36).slice(2, 7);
    let defs = ''; C.forEach((c, i) => { defs += `<clipPath id="${u}c${i}"><circle cx="${c[0]}" cy="${c[1]}" r="${r}"/></clipPath>`; });
    let body = '';
    if (shade) for (let g = 0; g < (1 << n); g++) {
      if (!shade(g)) continue;
      defs += `<mask id="${u}m${g}"><rect width="${W}" height="${H}" fill="#fff"/>${C.map((c, i) => ((g >> i) & 1 ? '' : `<circle cx="${c[0]}" cy="${c[1]}" r="${r}" fill="#000"/>`)).join('')}</mask>`;
      let inner = `<rect x="10" y="10" width="${W - 20}" height="${H - 20}" rx="10" class="vsh"/>`; for (let i = 0; i < n; i++) if ((g >> i) & 1) inner = `<g clip-path="url(#${u}c${i})">${inner}</g>`;
      body += `<g mask="url(#${u}m${g})">${inner}</g>`;
    }
    const lab = n === 1 ? [[C[0][0] - r * 0.75, C[0][1] - r * 0.82, 'end']] : n === 2 ? [[C[0][0] - 56, C[0][1] - r + 4, 'end'], [C[1][0] + 56, C[1][1] - r + 4, 'start']] : [[C[0][0] - 56, C[0][1] - r + 8, 'end'], [C[1][0] + 56, C[1][1] - r + 8, 'start'], [C[2][0] + r * 0.74 + 10, C[2][1] + r * 0.74 + 14, 'start']];
    const counts = [...Array(1 << n)].map((_, g) => (ctr[g] ? `<text class="vn" x="${ctr[g][0]}" y="${ctr[g][1] + 5}" text-anchor="middle">${regionEls[g].length}</text>` : '')).join('');
    const svg = `<svg class="svenn" viewBox="0 0 ${W} ${H}" role="img" aria-label="Venn diagram of ${names.join(', ')}"><defs>${defs}</defs>
      <rect class="ur" x="10" y="10" width="${W - 20}" height="${H - 20}" rx="10"/>${body}${C.map(c => `<circle class="vc" cx="${c[0]}" cy="${c[1]}" r="${r}"/>`).join('')}
      ${lab.map((l, i) => `<text class="vl" x="${l[0]}" y="${l[1]}" text-anchor="${l[2]}">${esc(names[i])}</text>`).join('')}<text class="vl" x="22" y="34">U</text>${counts}</svg>`;
    const rname = g => (g === 0 ? 'outside all' : names.map((nm, i) => ((g >> i) & 1 ? nm : null)).filter(Boolean).join(' ∩ ') + (names.some((_, i) => !((g >> i) & 1)) ? ' only' : ''));
    const order = [...Array(1 << n).keys()].sort((a, b) => { const pc = x => x.toString(2).split('1').length - 1; return pc(b) - pc(a) || a - b; });
    const list = order.map(g => `<div><b class="mono">${esc(rname(g))}</b>${shade && shade(g) ? ' <span class="badge ok">shaded</span>' : ''}: ${esc(regionEls[g].length ? sortEls(regionEls[g]).join(', ') : '—')}</div>`).join('');
    return (shadeErr ? `<p class="err small">${esc(shadeErr)}</p>` : '') + svg + `<div class="res small" style="margin-top:10px">${list}</div>`;
  }

  /* ---------- events ---------- */
  function rerender() { save(); render(); }
  document.addEventListener('input', e => {
    const t = e.target, d = t.dataset;
    if (d.stU) { S.U[d.stU] = t.value; save(); refresh(); }
    else if (d.stText !== undefined) { S.list[+d.stText].text = t.value; save(); refresh(); }
    else if (d.stM !== undefined) { S.list[+d.stM].m = t.value; save(); refresh(); }
    else if (d.stL !== undefined) { S.list[+d.stL].l = t.value.trim(); save(); refresh(); }
    else if (t.id === 'st-calc') { S.calc = t.value; save(); calc(env()); }
    else if (t.id === 'st-law-l' || t.id === 'st-law-r') { S.law[t.id === 'st-law-l' ? 'l' : 'r'] = t.value; save(); const o = document.getElementById('st-law-out'); if (o) o.innerHTML = lawHTML(); }
    else if (t.id === 'st-shade') { S.shade = t.value; save(); const o = document.getElementById('st-venn'); if (o) o.innerHTML = vennHTMLSets(env()); }
  });
  document.addEventListener('click', e => {
    const t = e.target.closest('button'); if (!t) return;
    const d = t.dataset;
    if (d.stIns) {
      const inp = document.getElementById(d.stTarget) || document.activeElement; if (!inp || inp.tagName !== 'INPUT') return;
      const s = inp.selectionStart ?? inp.value.length, en = inp.selectionEnd ?? inp.value.length;
      inp.setRangeText(d.stIns, s, en, 'end'); inp.focus(); inp.dispatchEvent(new Event('input', { bubbles: true }));
    }
    else if (d.stAdd) { const used = new Set(S.list.map(s => s.l)); const l = 'ABCDEFGHJKLMN'.split('').find(c => !used.has(c)) || 'X'; S.list.push({ l, text: '', m: '' }); rerender(); }
    else if (d.stDel !== undefined) { S.list.splice(+d.stDel, 1); rerender(); }
    else if (d.stReset) { S = DEFAULT(); rerender(); }
    else if (d.stTab) { S.tab = d.stTab; rerender(); }
    else if (d.stLaw !== undefined) { const [, l, r, rel] = LAWS[+d.stLaw]; S.law = { l, r, rel }; rerender(); }
    else if (d.stRel) { S.law.rel = d.stRel; rerender(); }
    else if (d.stVenn) { const i = S.venn.indexOf(d.stVenn); if (i >= 0) S.venn.splice(i, 1); else { S.venn.push(d.stVenn); if (S.venn.length > 3) S.venn.shift(); } rerender(); }
    else if (d.stDemo) {
      if (d.stDemo === 'builder') { if (!S.list.some(s => s.l === 'D')) S.list.push({ l: 'D', text: '{x ∈ U | x > 10 and odd}', m: 'odd numbers above 10' }); S.calc = 'D'; }
      else { S.calc = d.stDemo; }
      save(); go('translate', 'sets');
    }
  });

  return { translate, prove, diagram, refresh, parseDef, parseExpr, evalSet, lawCheck, toPL, env };
})();
