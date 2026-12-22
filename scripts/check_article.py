"""Compare the article's actual JavaScript to compiled Lean and the paper checker."""

import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "preprint"))
import reproduce as paper

# Ask Lean for the encoded tables. No parsing of Lean source or generated fixtures.
LEAN = """
import Rotation
open Rotation
#eval IO.println <| (List.finRange 19).map fun i => (List.finRange 19).map fun j =>
  let t := table i j
  if r i == l j then (4 * t.1.val + t.2 : Int) else -1
#eval IO.println <| (List.finRange 17).map fun i => (List.finRange 17).map fun j =>
  let t := Free.step i j
  (4 * t.1.val + t.2 : Int)
"""

# Run the same four combinations of the two switches as the browser.
EXERCISE = """
const assert = require('node:assert/strict');
const machines = [[false,false], [true,false], [false,true], [true,true]]
  .map(flags => machine(...flags));
assert.deepEqual(machines.map(m => m.size), [19,18,18,17]);
const substitutions = [];
function check(f) {
  for (const m of machines) {
    assert.equal(m.checked, 260);
    assert.equal(m.run(f).at(-1).cost, f.root.cost);
  }
}
check(base);
check(sample);
families.forEach((qs, group) => {
  for (const q of qs) {
    for (const context of probes[group].slice(0, q===5 ? 2 : 8)) {
      const {f, cost} = probe(q, context);
      check(f);
      substitutions.push([context.replace('X', fragments[q]), cost]);
    }
  }
});
assert.equal(pairs.length, 93);
for (const pair of pairs) {
  const [a, b] = comparePair(pair);
  assert.notEqual(a.delta, b.delta);
}
assert.equal(new Set(base.nodes.map(n => n.q)).size, 19);
const sizes = sizeSearch();
assert.equal(sizes.at(-1).size, 24);
assert.equal(sizes.at(-1).best, 19);
assert.equal(sizes.at(-2).best, 18);
function layout(n) { return n.tag || '(' + layout(n.a) + layout(n.b) + ')'; }
const path = frames.map(({root}) => [layout(root), root.cost, root.pieces]);
console.log(JSON.stringify({matrix, compact, substitutions, path}));
"""


def run(command, code):
    return subprocess.check_output(command, input=code, text=True, cwd=ROOT)


def main():
    html = (ROOT / "index.html").read_text(encoding="utf-8")
    evaluator = html.split('<script id="evaluator">')[1].split("</script>")[0]
    web = json.loads(run(["node", "-"], evaluator + "\n" + EXERCISE))
    lean = run(["lake", "env", "lean", "--stdin"], LEAN)
    assert [web["matrix"], web["compact"]] == [json.loads(row) for row in lean.splitlines()]
    print("Both article tables agree with Lean. All four merge settings pass.")

    tests = web["substitutions"]
    assert len(tests) == 115 and len({s for s, _ in tests}) == 101
    for layout, score in tests:
        assert paper.run(paper.parse(layout)) == (0, score)
    print("115 substitutions, 101 distinct trees, 93 distinguished pairs.")

    assert len(web["path"]) == 31
    previous = None
    for step, (layout, score, pieces) in enumerate(web["path"]):
        tree = paper.parse(layout)
        assert paper.run(tree) == (0, score) and score == 30 - step
        assert paper.front(tree) == pieces
        if previous is not None:
            assert tree in paper.turns(previous)
        previous = tree
    print("All 30 rotations and 31 scores verified. The size search first reaches 19 at 24 leaves.")


if __name__ == "__main__":
    main()
