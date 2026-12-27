"""Finite checks of local representatives for a box of middle targets.

Run with python -B -X utf8 check_samples.py. No files are read.
The finite semigroup tests concern the box assignment, not a CM on a
finite truncation of an infinite semigroup.
"""
from itertools import combinations, permutations, product
import json
import sys


def sample(edges, n):
    """One target only. Keep the pivot, both truncated stars and a tail."""
    if not edges:
        return ()
    x, y = edges[0]
    if not n:
        return ((x, y),)
    left = tuple((a, b) for a, b in edges if a != x and b == y)
    right = tuple((a, b) for a, b in edges if a == x and b != y)
    rest = tuple((a, b) for a, b in edges if a != x and b != y)
    return ((x, y),) + left[:n] + right[:n] + sample(rest, n - 1)


def verify_local(edges, menu, n):
    """Check all forbidden sets, using the least blocking right set.

    For fixed forbidden left vertices, every right set blocking the menu
    must contain all menu neighbors of the available left vertices. It
    suffices to check this least set whenever it fits the residual budget.
    Vertices outside the original graph never need to be forbidden.
    """
    assert len(menu) == len(set(menu)) <= (n + 1) ** 2
    assert set(menu) <= set(edges)
    left = sorted({a for a, _ in edges})
    right = {v: 1 << i for i, v in enumerate(sorted({b for _, b in edges}))}
    full = dict.fromkeys(left, 0)
    kept = dict.fromkeys(left, 0)
    for a, b in edges:
        full[a] |= right[b]
    for a, b in menu:
        kept[a] |= right[b]
    tested = 0
    for k in range(min(len(left), n) + 1):
        for banned in combinations(left, k):
            tested += 1
            a_mask = b_mask = 0
            for x in left:
                if x not in banned:
                    a_mask |= full[x]
                    b_mask |= kept[x]
            if b_mask.bit_count() + k <= n:
                assert a_mask == b_mask, (edges, menu, banned, n)
    return tested


def assignment(families):
    """Independent joint search with two separate no-reuse conditions."""
    order = sorted(range(len(families)), key=lambda i: len(families[i]))
    picked = [None] * len(order)

    def visit(k, left, right):
        if k == len(order):
            return tuple(picked)
        i = order[k]
        for a, b in reversed(families[i]):
            if a not in left and b not in right:
                picked[i] = (a, b)
                answer = visit(k + 1, left | {a}, right | {b})
                if answer is not None:
                    return answer
        return None

    return visit(0, set(), set())


def reassign(solution, menus):
    """Perform the actual sequential replacement, keeping other pairs fixed."""
    pairs = list(solution)
    changes = 0
    for i, menu in enumerate(menus):
        if pairs[i] in menu:
            continue
        others = pairs[:i] + pairs[i + 1:]
        left = {a for a, _ in others}
        right = {b for _, b in others}
        pairs[i] = next((p for p in menu if p[0] not in left and p[1] not in right), None)
        assert pairs[i] is not None
        changes += 1
    assert all(p in menu for p, menu in zip(pairs, menus))
    assert len({a for a, _ in pairs}) == len({b for _, b in pairs}) == len(pairs)
    return changes


def graph_checks():
    cells = tuple(product(range(3), repeat=2))
    graphs = [tuple(p for i, p in enumerate(cells) if mask >> i & 1)
              for mask in range(1 << len(cells))]
    checks = reduced = 0
    for n in range(5):
        for edges in graphs:
            menu = sample(edges, n)
            checks += verify_local(edges, menu, n)
            reduced += len(menu) < len(edges)
    # Two independent targets over the same two sets of three vertices.
    # Each other target can occupy one vertex on each side.
    menus = [sample(e, 2) for e in graphs]
    positives = 0
    for u, v in zip(graphs, menus):
        for w, z in zip(graphs, menus):
            raw = any(a != c and b != d for a, b in u for c, d in w)
            sub = any(a != c and b != d for a, b in v for c, d in z)
            assert raw == sub
            positives += int(raw)
    assert 0 < positives < len(graphs) ** 2
    # Every triple of graphs on a 2 by 2 square inside a 3 by 3 grid,
    # with different shifts to allow both feasible and infeasible triples.
    squares = []
    for k in range(3):
        cells = tuple(((i + k) % 3, (j + k) % 3) for i, j in product(range(2), repeat=2))
        squares.append([tuple(p for i, p in enumerate(cells) if mask >> i & 1)
                        for mask in range(16)])
    triples = yes = 0
    for family in product(*squares):
        expected = any(len({a, c, e}) == len({b, d, f}) == 3
                       for (a, b), (c, d), (e, f) in product(*family))
        sub = tuple(sample(edges, 4) for edges in family)
        assert (assignment(family) is not None) == (assignment(sub) is not None) == expected
        triples += 1
        yes += int(expected)
    assert 0 < yes < triples
    return dict(graphs=len(graphs), budgets=list(range(5)), forbidden_left_checks=checks,
                shortened_menus=reduced, pairs=len(graphs) ** 2, feasible_pairs=positives,
                triples=triples, feasible_triples=yes)


def multiply(a, b):
    return tuple(a[i] for i in b)


def inverse(a):
    return tuple(a.index(i) for i in range(len(a)))


def model(name, degree, labels, top_shape, projections, box, expected):
    """Build actual rectangular, Rees and zero levels over permutation groups."""
    group = tuple(permutations(range(degree)))
    q = {(l, j): group[t] for l, row in enumerate(labels)
         for j, t in enumerate(row) if t is not None}
    rows, cols = range(len(labels)), range(len(labels[0]))
    assert all(any((l, j) in q for l in rows) for j in cols)
    assert all(any((l, j) in q for j in cols) for l in rows)
    zero = ("Z",)
    middle = [("M", i, g, l) for i, g, l in product(cols, group, rows)]
    tops = [("T", i, m, n) for i, m, n in product(*(range(d) for d in top_shape))]
    elements = middle + tops + [zero]
    index = {x: i for i, x in enumerate(elements)}
    external = projections == "external"

    # In the inner models a top item projects to an idempotent at end 0.
    # The projection depends on the first top coordinate only.
    def down(x):
        if x[0] != "T":
            return x
        if projections is None:
            return zero
        j = projections[x[1]]
        return ("M", j, inverse(q[0, j]), 0)

    # Here every top acts identically on the left. On the right the
    # positive rows are collapsed to 1 or 2 according to a suffix bit.
    # The label ratio preserves the cross's single supported entry in
    # each positive row. This family has no inner projection description.
    def external_right(t, l):
        m = 0 if not l else 1 + t[2]
        return m, multiply(q[l, 0], inverse(q[m, 0]))

    def op(x, y):
        if x[0] == y[0] == "T":
            return ("T", x[1], y[2], y[3])
        if zero in (x, y):
            return zero
        if external:
            if x[0] == "T":
                return y
            if y[0] == "T":
                m, v = external_right(y, x[3])
                return ("M", x[1], multiply(x[2], v), m)
        a, b = down(x), down(y)
        if zero in (a, b) or (a[3], b[1]) not in q:
            return zero
        h = multiply(multiply(a[2], q[a[3], b[1]]), b[2])
        return ("M", a[1], h, b[3])

    table = [[index[op(x, y)] for y in elements] for x in elements]
    n = len(elements)
    for i, j, k in product(range(n), repeat=3):
        assert table[table[i][j]][k] == table[i][table[j][k]]
    assert all(any(table[table[i][j]][i] == i for j in range(n)) for i in range(n))
    actions = {tuple((op(t, x), op(x, t)) for x in middle) for t in tops}
    expected_actions = 2 if external else (1 if projections is None else len(set(projections)))
    assert len(actions) == expected_actions
    drops = sum(op(t, x) == zero for t in tops for x in middle)
    drops += sum(op(x, t) == zero for t in tops for x in middle)
    targets = [index[("M", i, g, l)] for i, l, g in product(*box, group)]
    edges = [tuple((a, b) for a, b in product(range(n), repeat=2) if table[a][b] == z)
             for z in targets]
    budget = 2 * (len(targets) - 1)
    menus = [sample(e, budget) for e in edges]
    checks = sum(verify_local(e, s, budget) for e, s in zip(edges, menus))
    counts = {role: 0 for role in ("MM", "TM", "MT")}
    sensitive = dict.fromkeys(counts, 0)
    for family in edges:
        for a, b in family:
            x, y = elements[a], elements[b]
            role = x[0] + y[0]
            counts[role] += 1
            if external and role != "MM":
                assert degree == 2
                continue
            u, v = down(x), down(y)
            h = q[u[3], v[1]]
            if role == "MT":
                reverse = multiply(multiply(h, v[2]), u[2])
            elif role == "TM":
                reverse = multiply(v[2], multiply(u[2], h))
            else:
                reverse = multiply(multiply(v[2], h), u[2])
            sensitive[role] += int(reverse != op(x, y)[2])
    if projections is not None:
        assert min(counts.values()) > 0
    if degree == 3:
        assert min(sensitive.values()) > 0
    if len(actions) > 1 and not external:
        assert drops > 0
    raw, trimmed = assignment(edges), assignment(menus)
    assert (raw is not None) == (trimmed is not None) == expected
    changes = reassign(raw, menus) if raw is not None else 0
    return dict(name=name, group_order=len(group), elements=n, top_items=len(tops),
                distinct_actions=len(actions), mixed_drops=drops,
                associativity_triples=n ** 3, targets=len(targets), budget=budget,
                raw_edges=sum(map(len, edges)), sample_edges=sum(map(len, menus)),
                roles=counts, order_sensitive=sensitive, forbidden_left_checks=checks,
                feasible_raw=raw is not None, feasible_sample=trimmed is not None,
                actual_replacements=changes)


def run():
    graphs = graph_checks()
    one = ((0,), (0,))
    models = [
        model("C2-zero-action", 2, [[1]], (1, 1, 1), None, one, False),
        model("C2-repeated-witnesses", 2, [[1]], (2, 2, 3), (0, 0), one, True),
        model("C2-partial-multiple", 2, [[1, 0], [0, None]], (2, 1, 2), (0, 1),
              ((0, 1), (0, 1)), True),
        model("C2-external-multiple", 2, [[1, 0, 1], [0, None, None], [1, None, None]],
              (2, 2, 2), "external", ((1,), (1,)), True),
        model("S3-labelled-cross", 3, [[1, 3], [2, None]], (1, 1, 1), (0,), one, True),
    ]
    assert any(m["actual_replacements"] > 0 for m in models)
    return dict(graph_tests=graphs, models=models, status="PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    sys.stdout.buffer.write((json.dumps(run(), sort_keys=True, indent=2) + "\n").encode("utf-8"))
