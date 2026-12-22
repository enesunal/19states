"""Independent checks for The 19-State Rotation Theorem, version 1.0.0.

Use Python 3.10 or later with assertions enabled. The optional argument
is the directory containing the manuscript's four TeX data tables.
The transition table is built from the endpoint rules before the printed
entries are consulted. Shortest-path searches do not use this table.
"""
from argparse import ArgumentParser
from functools import cache
from itertools import combinations, product
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run without -O so the assertions are checked.")

ROOT = Path(__file__).resolve().parent
DIGITS = "0123456789ABCDEFGHI"
Q = range(19)
RECORDS = range(6, 19)
IDLE = {0, 1, 3, 5}
TIP = {(0, 0): 0, (0, 1): 1, (1, 0): 3, (1, 1): 5}
FACE = dict(enumerate([
    (0, 0, ""), (1, 0, ""), (2, 0, ""), (0, 1, ""), (0, 2, ""),
    (1, 1, ""), (2, 1, ""), (1, 2, ""), (2, 2, ""),
    (2, 1, "L"), (2, 2, "L"), (1, 2, "R"), (2, 2, "R")
], 6))
INDEX = {v: k for k, v in FACE.items()}


def left(i):
    return int(i >= 3)


def right(i):
    return int(i in (1, 2) or i >= 5)


def mirror(i):
    if i < 6:
        return (0, 3, 4, 1, 2, 5)[i]
    u, v, flag = FACE[i]
    return INDEX[v, u, {"": "", "L": "R", "R": "L"}[flag]]


def rule(i, j):
    a, b, c = left(i), right(i), right(j)
    assert b == left(j)
    if i in RECORDS and j in RECORDS:
        u, v, _ = FACE[i]
        w, z, _ = FACE[j]
        return (6, 2) if v + w >= 3 else (INDEX[u, z, ""], 3)
    if i in RECORDS:
        out, fee = rule(mirror(j), mirror(i))
        return mirror(out), fee
    if j in RECORDS:
        u, v, flag = FACE[j]
        if i == 1:
            return 2, int(u != 2)
        if i == 2:
            return 2, 2
        assert i == 5
        if u == 0:
            return INDEX[2, v, "L" if v else ""], 2
        return (j if flag == "L" else INDEX[u, 0, ""]), 1
    p, q = int(i not in IDLE), int(j not in IDLE)
    if not b and a and c:
        return INDEX[1 - p, 1 - q, ""], p + q
    return TIP[a, c] + int(a != c and (p or q or not b)), p + q


TABLE = {(i, j): rule(i, j) for i, j in product(Q, repeat=2) if right(i) == left(j)}
LEGAL = {p: z for p, z in TABLE.items() if p != (3, 1)}
ALLOWED = {(i, j): z for (i, j), z in LEGAL.items()
           if not (i in IDLE and j in IDLE and right(i))}


def printed_table():
    printed = {}
    for line in (ROOT / "joins.tex").read_text().splitlines():
        if re.match(r"^[0-9A-I] &", line):
            row = re.findall(r"\\texttt\{(..)\}", line)
            for j, word in enumerate(row, 0 if len(row) == 3 else 3):
                if word != "--":
                    printed[DIGITS.index(line[0]), j] = tuple(map(DIGITS.index, word))
    assert printed == LEGAL
    assert (len(TABLE), len(LEGAL), len(ALLOWED)) == (265, 264, 260)
    pack = {0: 5, 1: 3}
    assert len({(pack.get(i, i), pack.get(j, j)) for i, j in ALLOWED}) == 260
    for (i, j), (out, fee) in TABLE.items():
        assert TABLE[mirror(j), mirror(i)] == (mirror(out), fee)
        assert (left(out), right(out)) == (left(i), right(j))
        assert min(out, 6) == min(TABLE[min(i, 6), min(j, 6)][0], 6)
        assert 0 <= fee <= 3
        if right(i) and i in IDLE and j in IDLE:
            assert (out, fee) == (TIP[left(i), right(j)], 0)
        if out in IDLE and out != 0:
            assert right(i) and i in IDLE and j in IDLE
        if out == 0 and right(i):
            assert (fee == 0) == ((i, j) == (1, 3))
    print("Transitions: 265 compatible, 264 legal, 260 after contraction.")


ZERO = (0,) * 19


def profile(t):
    a, b, side = FACE[t]
    discounts = []
    for u, v, flag in FACE.values():
        lhit, rhit = u + a >= 3, v + b >= 3
        discounts.append(int(lhit or rhit) + int(lhit and rhit and flag == side != ""))
    return (0,) * 6 + tuple(max(discounts) - d for d in discounts)


def local(i, j, h):
    out, fee = TABLE[i, j]
    return fee + h[out]


@cache
def transfer(i, j, h, to_left):
    if (i if to_left else j) < 6:
        return ZERO
    costs = [local(k, j, h) if to_left else local(i, k, h) for k in RECORDS]
    return (0,) * 6 + tuple(n - min(costs) for n in costs)


def drop(i, j, k, h):
    a, x = TABLE[i, j]
    b, y = TABLE[j, k]
    return x + local(a, k, h) - y - local(i, b, h)


def proof_tables():
    partners = {profile(t): t for t in RECORDS}
    assert len(partners) == 13 and partners[ZERO] == 6
    queue = [ZERO]
    pairs = []
    for h in queue:
        for (i, j), (s, fee) in LEGAL.items():
            if s < 6 and h != ZERO:
                continue
            g, t = transfer(i, j, h, True), transfer(i, j, h, False)
            for p in (g, t):
                if p not in queue:
                    queue.append(p)
            if i >= 6:
                assert partners[g] == rule(partners[h] if right(j) else 4, mirror(j))[0]
            if j >= 6:
                assert partners[t] == rule(mirror(i), partners[h] if left(i) else 2)[0]
            pairs.append((s, h, i, j, fee, g, t))
    assert set(queue) == partners.keys() and len(pairs) == 2640

    triples = tests = 0
    for i, j, k in product(Q, repeat=3):
        if (i, j) not in LEGAL or (j, k) not in LEGAL:
            continue
        triples += 1
        a = TABLE[TABLE[i, j][0], k][0]
        b = TABLE[i, TABLE[j, k][0]][0]
        assert min(a, 6) == min(b, 6)
        for h in queue if a >= 6 else [ZERO]:
            tests += 1
            assert abs(drop(i, j, k, h)) <= 1
    assert (triples, tests) == (3753, 37725)

    tops = {(i, h): ({None} if i in IDLE else set())
            for i in Q for h in queue if i >= 6 or h == ZERO}
    rounds = []
    while True:
        additions = set()
        for s, h, i, j, fee, g, t in pairs:
            if (i, j) in tops[s, h]:
                continue
            miss_left = any(p is None or drop(*p, j, h) != 1 for p in tops[i, g])
            miss_right = any(q is None or drop(i, *q, h) != -1 for q in tops[j, t])
            if miss_left and miss_right:
                assert s not in IDLE or (i in IDLE and j in IDLE and fee == 0)
                additions.add((s, h, i, j))
        rounds.append(len(additions))
        if not additions:
            break
        for s, h, i, j in additions:
            tops[s, h].add((i, j))
    assert rounds == [7, 24, 14, 44, 54, 0] and sum(map(len, tops.values())) == 147
    print("13 outside profiles, 2,640 transfers in each direction, 37,725 turn tests.")
    print("Descent rounds:", rounds, "giving 147 entries including terminals.")


def parse(word):
    it = iter(word)

    def next_tree():
        token = next(it)
        if token in "CD":
            return token
        assert token == "("
        tree = next_tree(), next_tree()
        assert next(it) == ")"
        return tree

    tree = next_tree()
    assert next(it, None) is None
    return tree


def turns(t):
    if isinstance(t, str):
        return
    a, b = t
    if isinstance(a, tuple):
        yield a[0], (a[1], b)
    if isinstance(b, tuple):
        yield (a, b[0]), b[1]
    for t1 in turns(a):
        yield t1, b
    for t2 in turns(b):
        yield a, t2


def word(t):
    return t if isinstance(t, str) else word(t[0]) + word(t[1])


def front(t):
    return 1 if isinstance(t, str) or "D" not in word(t) else front(t[0]) + front(t[1])


def run(t, a=0, b=0, transitions=LEGAL):
    w = word(t)
    assert (not a or w[0] == "C") and (not b or w[-1] == "C")
    if isinstance(t, str):
        return TIP[a, b], 0
    x, y = t
    e = int(word(x)[-1] == word(y)[0] == "C")
    i, s = run(x, a, e, transitions)
    j, u = run(y, e, b, transitions)
    k, f = transitions[i, j]
    return k, s + u + f


def example():
    rows = re.findall(r"(\d) & \\texttt\{([CD()]+)\} & (\d+) & (\d+)",
                      (ROOT / "example.tex").read_text())
    assert len(rows) == 6
    trees = []
    for step, w, distance, price in rows:
        t = parse(w)
        assert word(t) == "CCCDCC" and run(t) == (0, int(distance))
        assert int(step) + int(distance) == 5 and 2 * front(t) - 1 == int(price)
        if trees:
            assert t in turns(trees[-1])
        trees.append(t)
    polygon_checks(trees)


def polygon_checks(trees):
    """Check the heptagon directly, using diagonal flips and no state table."""
    def crosses(e, f):
        a, b = e
        u, v = f
        return a < u < b < v or u < a < v < b

    def segments(t, start=0):
        if isinstance(t, tuple):
            yield start, start + len(word(t))
            yield from segments(t[0], start)
            yield from segments(t[1], start + len(word(t[0])))

    goals = {(0, 3), (4, 6)}
    edges = [e for e in combinations(range(7), 2) if 1 < e[1] - e[0] < 6]
    graph = {frozenset(t) for t in combinations(edges, 4)
             if not any(crosses(e, f) for e, f in combinations(t, 2))}
    assert len(graph) == 42
    neighbors = {t: [u for u in graph if len(t - u) == 1] for t in graph}
    queue = [t for t in graph if goals <= t]
    dist = {t: 0 for t in queue}
    for t in queue:
        for u in neighbors[t]:
            if u not in dist:
                dist[u] = dist[t] + 1
                queue.append(u)
    assert len(dist) == 42

    def measures(t):
        multiplicities = [sum(crosses(e, g) for g in goals) for e in t]
        return sum(m > 0 for m in multiplicities), sum(multiplicities), dist[t]

    def flip(t, old, new):
        u = (t - {old}) | {new}
        assert u in neighbors[t]
        return u

    path = [frozenset(segments(t)) - {(0, 6)} for t in trees]
    assert [dist[t] for t in path] == [5, 4, 3, 2, 1, 0]
    assert all(v in neighbors[u] for u, v in zip(path, path[1:]))
    initial = path[0]
    assert measures(initial) == (4, 6, 5)
    assert path[1] == flip(initial, (1, 6), (0, 5))
    assert measures(path[1]) == (4, 6, 4)
    assert all(measures(t)[0] == 4 for t in neighbors[initial])

    t = flip(initial, (2, 4), (3, 5))
    assert measures(t) == (4, 6, 4)
    assert measures(flip(t, (1, 5), (2, 6))) == (4, 5, 4)
    for old, new in [((2, 5), (1, 3)), ((1, 5), (3, 6)),
                     ((1, 6), (0, 3)), ((3, 5), (4, 6))]:
        t = flip(t, old, new)
    assert goals <= t
    print("42 heptagon triangulations. Equal crossing counts at distances five and four.")


def join_measurements():
    """Measure the nine closure differences by exhaustive rotation search."""
    @cache
    def measure(t):
        closed = "C", (t, ("C", "D"))
        assert len(word(closed)) <= 11
        return best_by_search(closed, (turns,))[1]

    for v, i in enumerate((7, 9, 17)):
        for w, j in enumerate((9, 7, 15)):
            assert (FACE[i][1], FACE[j][0]) == (v, w)
            x, y = REP[i], REP[j]
            assert measure(x) + measure(y) - measure((x, y)) == int(v + w >= 3)
    print("Nine closure differences checked by rotation search through 11 leaves.")


SIZE = {}
REP = {}


def representatives():
    rows = re.findall(r"\$(\d+)\$ & \$([^$]+)\$ & \$(\d+)\$",
                      (ROOT / "witnesses.tex").read_text())
    assert len(rows) == 19
    for num, term, size in sorted(rows, key=lambda t: int(t[2])):
        i = int(num)
        if term.startswith("X"):
            j, k = map(int, re.findall(r"\d+", term))
            t = REP[j], REP[k]
            assert ALLOWED[j, k][0] == i
        else:
            t = term[-1]
        assert run(t, left(i), right(i))[0] == i
        assert front(t) == len(word(t)) == int(size)
        REP[i], SIZE[i] = t, int(size)
    assert set(REP) == set(Q)


def structural():
    def close(x, path):
        for step in path:
            x = {"L": ("C", x), "R": (x, "C"), "P": (x, REP[4]),
                 "Q": (REP[2], x), "V": (x, REP[15]), "W": (REP[17], x)}[step]
        assert front(x) == len(word(x)) <= 12
        return x

    def distance(x, path):
        return run(close(x, path))[1]

    for a, b, p, q in [(1, 2, "P", "VR"), (3, 4, "Q", "WL")]:
        assert [(distance(REP[a], w), distance(REP[b], w)) for w in (p, q)] == [(1, 2), (4, 6)]
    for i, (u, v, flag) in FACE.items():
        x = REP[i]
        s = run(x, 1, 1)[1]
        checks = {"PL": 3, "LR": 2 - (u == 2), "RL": 2 - (v == 2),
                  "LPL": 4 + (u == 0), "RPL": 4 + (v == 0)}
        if (u, v) == (2, 1):
            checks["LRPL"] = 6 - (flag == "L")
        if (u, v) == (1, 2):
            checks["RLPL"] = 6 - (flag == "R")
        if (u, v) == (2, 2):
            checks.update(LRL=3 - (flag == "L"), RLR=3 - (flag == "R"))
        assert all(distance(x, p) == s + n for p, n in checks.items())
        p = "LRL" if i == 11 else "RL" if i in (9, 10, 13, 17, 18) else "LR"
        assert distance(("C", x), p) - distance((x, "C"), p) == (1 if p == "RL" else -1)

    def redirect(i):
        return 15 if i == 12 else i

    redirected = {pair: (redirect(i), f) for pair, (i, f) in ALLOWED.items()}
    for path in ("LRPL", "LRQR"):
        t = close(REP[12], path)
        assert front(t) == 12 and best_by_search(t, (turns,)) == (6, 13)
        assert run(t) == (0, 13) and run(t, transitions=redirected) == (0, 12)
    print("Both 12-terminal witnesses need 13 rotations. Redirection reports 12.")

    cells = {(i, redirect(i), 0): SIZE[i] for i in Q}
    cells.update({(8, 15, 0): 8, (18, 9, -1): 9, (2, 2, -1): 11,
                  (4, 4, -1): 11, (7, 11, 0): 11})
    for ((i, j, e), m), ((k, l, g), n) in product(cells.items(), repeat=2):
        if m + n <= 11 and (i, k) in ALLOWED:
            a, x = ALLOWED[i, k]
            b, y = ALLOWED[j, l]
            assert cells[a, redirect(b), e + g + y - x] <= m + n
    assert all(e == 0 for i, j, e in cells if i == 0) and len(cells) == 24
    print("Five-turn example, 19 representatives, level and swap tests, 24 product entries.")


# Keys have form (state, size bound). A negative step prepends its sibling.
def advance(key, step):
    i, n = key
    j = abs(step)
    pair = (j, i) if step < 0 else (i, j)
    assert right(pair[0]) and left(pair[1])
    k, f = ALLOWED[pair]
    return (k, n + SIZE[j]), f


@cache
def differences(i, j, budget):
    """All join-charge differences of common closures within the budget."""
    if i == j == 0:
        return {0}
    values = set()
    for k in range(1, 19):
        if SIZE[k] > budget:
            continue
        for p, q in [((k, i), (k, j)), ((i, k), (j, k))]:
            if p not in ALLOWED or q not in ALLOWED or not right(p[0]) or not right(q[0]):
                continue
            a, f = ALLOWED[p]
            b, g = ALLOWED[q]
            values.update(f - g + w for w in differences(a, b, budget - SIZE[k]))
    return values


def distinguish(a, b):
    if a[0] == b[0]:
        return False
    budget = min(6, 14 - max(a[1], b[1]))
    return len(differences(a[0], b[0], budget)) >= 2


def comparable(a, b):
    budget = min(6, 14 - max(a[1], b[1]))
    return budget >= 0 and a[0] == b[0] and 0 in differences(a[0], b[0], budget)


def singles(indices):
    return [(None, (i, SIZE[i]), None) for i in indices]


def check_clique(observations, prior):
    assert len(observations) == 17
    for (a, b, e), (u, v, f) in combinations(observations, 2):
        if distinguish(b, v):
            continue
        if a is None:
            a, b, u, v = u, v, a, b
        assert a is not None
        if u is None:
            assert prior.get((a[0], v[0]), 0) >= a[1] and v[1] <= SIZE[v[0]]
        else:
            assert comparable(a, u) and comparable(b, v) and e != f


def both_orders():
    def brackets(x, y):
        return [(x, y), (x, (y, (x, y))), (x, ((y, x), y)), ((x, y), (x, y))]

    for y, j in [(3, 7), (4, 6)]:
        observations = singles(i for i in range(5, 19) if i != j)
        for a, b, diff in zip(brackets(2, y), brackets(y, 2), [0, 1, -1, 3]):
            def fill(t):
                return REP[t] if isinstance(t, int) else (fill(t[0]), fill(t[1]))
            x, z = fill(a), fill(b)
            assert front(x) == len(word(x)) <= 8 and front(z) == len(word(z)) <= 8
            k, s = run(x)
            l, t = run(z, 1, 1)
            assert (k, l, t - s) == (0, j, diff)
            observations.append(((0, 8), (j, 8), diff))
        check_clique(observations, {})


def packing():
    prior = {}
    rows = re.findall(r"(\d+) & (\d+) & (\d+) & \\texttt\{([^}]+)\} & \\texttt\{([^}]+)\}",
                      (ROOT / "packing.tex").read_text())
    assert len(rows) == 42
    for ii, nn, jj, paths, letters in rows:
        i, n, j = int(ii), int(nn), int(jj)
        observations = singles(map(DIGITS.index, letters))
        for w in paths.split():
            a, b, diff = (i, n), (j, SIZE[j]), 0
            for c in w if w != "." else "":
                step = DIGITS.index(c) * (1 if i == 2 else -1)
                a, f = advance(a, step)
                b, g = advance(b, step)
                diff += g - f
            observations.append((a, b, diff))
        check_clique(observations, prior)
        prior[i, j] = n
    assert all(prior[i, j] >= SIZE[i] for i in (2, 3, 4) for j in range(5, 19))
    for i, j in combinations(range(2, 19), 2):
        assert ((i, j) in [(2, 3), (2, 4)] or (i, j) in prior or
                distinguish((i, SIZE[i]), (j, SIZE[j])))
    print("42 ordered exclusions and two exchanges, each with 17 incompatible observations.")


def twists(t):
    if isinstance(t, str):
        return
    x, y = t
    yield y, x
    for u in twists(x):
        yield u, y
    for v in twists(y):
        yield x, v


def best_by_search(root, moves):
    """Enumerate the entire component. Minimize the front, then move count."""
    queue = [root]
    dist = {root: 0}
    for t in queue:
        for move in moves:
            for u in move(t):
                if u not in dist:
                    queue.append(u)
                    dist[u] = dist[t] + 1
    return min((front(u), k) for u, k in dist.items())


def twist_obstruction():
    def chain(i, t):
        for _ in range(i):
            t = "D", t
        return t

    def separating(t):
        if isinstance(t, str):
            return 0
        return separating(t[0]) + separating(t[1]) + (word(t).count("C") == 1)

    family = set()
    for i in range(20):
        x = chain(i, "C") if i else "D"
        y = "C", x
        family.update((x, y))
        assert word(x)[0] == "D" and len(word(y)) == i + 2
        assert run(x) == run(y) == (0, 0)
        assert front(x) == i + 1 and front(y) == i + 2
        if i <= 5:
            assert best_by_search(x, (turns, twists)) == (i + 1, 0)
            assert best_by_search(y, (turns, twists)) == ((i + 1, i + 1) if i else (2, 0))
        if i == 0:
            continue
        z = x, "C"
        assert z in twists(y) and separating(y) == separating(z) == i
        for j in range(1, i + 1):
            u = chain(j, (chain(i - j, "C"), "C"))
            assert u in turns(z) and separating(u) == i - j
            z = u
        assert front(z) == i + 1
    assert len(family) == 40 and max(len(word(t)) for t in family) == 21
    print("40 twist tests through 21 terminals. Exhaustive search for depths 0 to 5.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source_dir", nargs="?", type=Path, default=ROOT,
                        help="directory with example, joins, packing and witnesses TeX files")
    ROOT = parser.parse_args().source_dir
    printed_table()
    proof_tables()
    example()
    representatives()
    join_measurements()
    structural()
    both_orders()
    packing()
    twist_obstruction()
