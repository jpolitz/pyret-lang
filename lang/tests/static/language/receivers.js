const L = (...lines) => lines.join('\n');
const expect = (cond) => `if ${cond}: true else: raise("mismatch") end`;
const students = L(
  'students = table: "name", "age", "favorite color"',
  '  row: "Alice", 17, "blue"',
  '  row: "Bob", 12, "green"',
  'end'
);

const accepts = [
  ['recv-table-stack-unannotated', L(students, 'fun stack-tables(t):', '  t.stack(t)', 'end', expect('stack-tables(students).length() == 4')), { value: true }],
  ['recv-table-drop-unannotated', L(students, 'fun drop-age(t):', '  t.drop("age")', 'end', expect('drop-age(students).column-names() == [list: "name", "favorite color"]')), { value: true }],
  ['recv-list-map-unannotated', L('numbers = [list: 1, 2, 3]', 'fun increment-all(xs):', '  xs.map(lam(x): x + 1 end)', 'end', expect('increment-all(numbers) == [list: 2, 3, 4]')), { value: true }],
  ['recv-list-map-then-length', L('fun g(xs): xs.map(lam(x): x + 1 end).length() end', expect('g([list: 1, 2]) == 2')), { value: true }],
  ['recv-table-length-by-use', L(students, 'fun n(t): t.length() end', expect('n(students) == 2')), { value: true }],
  ['recv-object-map-by-use', L('o = { method map(self, f): f(41) end }', 'fun inc-all(xs): xs.map(lam(x): x + 1 end) end', expect('inc-all(o) == 42')), { value: true }],
];

const rejects = [
  ['recv-map-ambiguous-unused', L('fun increment-all(xs):', '  xs.map(lam(x): x + 1 end)', 'end', '1'), /Cannot tell the type of 'xs' from '\.map\(\.\.\.\)' alone: it could be 'List' or 'Array'/],
  ['recv-length-ambiguous-unused', L('fun n(t): t.length() end', '1'), /Cannot tell the type of 't' from '\.length\(\.\.\.\)' alone: it could be 'List', 'Array', or 'Table'/],
  ['recv-filter-ambiguous-with-table', L('fun f(t): t.filter(lam(r): true end) end', '1'), /Cannot tell the type of 't' from '\.filter\(\.\.\.\)' alone: it could be 'List', 'Array', or 'Table'/],
  ['recv-map-two-receiver-types', L('fun inc(xs): xs.map(lam(x): x + 1 end) end', 'a = inc([list: 1])', 'b = inc([array: 1])', '1'), /incompatible types/],
];

module.exports = { accepts, rejects, forged: () => [], forgedWire: [] };
