"""Independent checks of finite tables and finite matching instances.

Uses only the Python standard library. No finite table is used to infer
existence of a complete mapping on a countably infinite semigroup.
"""
import json
from itertools import permutations, product


def require(ok, why):
    if not ok:
        raise ValueError(why)


def compatible(n, t, mul, q, actions):
    # q is row-major, with None at zero entries. A partial map has entries
    # None or (image index, multiplier). The top is a t by t rectangle.
    def entry(l, j):
        return q[n*l+j]

    def compose(outer, inner, left):
        def image(z):
            if z is None or outer[z[0]] is None:
                return None
            i, u = outer[z[0]]
            return i, mul[u][z[1]] if left else mul[z[1]][u]
        return tuple(image(z) for z in inner)

    for a, (alpha, beta) in enumerate(actions):
        for l, j in product(range(n), repeat=2):
            c, r = alpha[j], beta[l]
            lhs = rhs = None
            if c is not None and entry(l, c[0]) is not None:
                lhs = mul[entry(l, c[0])][c[1]]
            if r is not None and entry(r[0], j) is not None:
                rhs = mul[r[1]][entry(r[0], j)]
            if lhs != rhs:
                return False
        for b, (la, rb) in enumerate(actions):
            if (compose(alpha, la, True), compose(rb, beta, False)) != actions[a//t*t + b%t]:
                return False
    return True


def table_check(n, t, mul, q, actions):
    # Independent multiplication table, with two distinct bottom elements.
    # Index 0 is the fall value. Top coordinates are encoded as pairs.
    top = list(product(range(t), repeat=2))
    mid = list(product(range(n), range(len(mul)), range(n)))
    elements = [(0,), (1,)] + mid + top
    pos = {z: a for a, z in enumerate(elements)}
    act = dict(zip(top, actions))

    def times(x, y):
        if len(y) == 1:
            return y
        if len(x) == 1:
            return (0,)
        if len(x) == 2:
            if len(y) == 2:
                return (x[0], y[1])
            j, v, m = y
            c = act[x][0][j]
            return (0,) if c is None else (c[0], mul[c[1]][v], m)
        i, u, l = x
        if len(y) == 2:
            r = act[y][1][l]
            return (0,) if r is None else (i, mul[u][r[1]], r[0])
        j, v, m = y
        p = q[l*n+j]
        return (0,) if p is None else (i, mul[mul[u][p]][v], m)

    tab = [[pos[times(x,y)] for y in elements] for x in elements]
    ix = range(len(tab))
    assoc = all(tab[xy][k] == tab[i][tab[j][k]]
                for i in ix for j, xy in enumerate(tab[i]) for k in ix)
    require(assoc == compatible(n, t, mul, q, actions), "associativity")
    if not assoc:
        return "invalid"
    live = {any(z is not None for z in side) for pair in actions for side in pair}
    require(len(live) == 1, "all sides at all top elements vanish together")
    active = next(iter(live))
    for x in ix:
        require(any(tab[tab[x][y]][x] == x for y in ix), "regularity")
        actual = {tab[tab[y][x]][z] for y in ix for z in ix}
        if x < 2:
            expected = {0, 1}
        elif x < 2+len(mid):
            expected = set(range(2+len(mid)))
        else:
            expected = set(ix) if active else {0, 1} | {pos[z] for z in top}
        require(actual == expected, "principal ideal")
    if not active:
        return "zero"
    return "partial" if any(None in side for a in actions for side in a) else "total"


def exhaustive(size, t):
    # For t=2 first reject families whose single-top restrictions fail.
    n = 2
    mul = [[(i+j)%size for j in range(size)] for i in range(size)]
    maps = list(product([None]+list(product(range(n), range(size))), repeat=n))
    count = dict(invalid=0, zero=0, partial=0, total=0)
    tested = grids = distinct = 0
    for q in product([None]+list(range(size)), repeat=4):
        if any(q[k] is q[l] is None for k, l in [(0,1), (2,3), (0,2), (1,3)]):
            continue
        grids += 1
        pairs = list(product(maps, repeat=2))
        if t > 1:
            pairs = [pair for pair in pairs if compatible(n, 1, mul, q, (pair,))]
        for actions in product(pairs, repeat=t*t):
            result = table_check(n, t, mul, q, actions)
            count[result] += 1
            tested += 1
            distinct += result != "invalid" and len(set(actions)) > 1
    require(all(count.values()), "missing table type")
    require(t == 1 or distinct > 0, "missing multi-action")
    return dict(labelled_matrices=grids, tables=tested, counts=count,
                associative_nonconstant_families=distinct)


def subset_capacity(images, deep):
    # images[j] is the set of targets reachable by top action on j.
    n = len(images)
    return all(mask.bit_count() <= sum(j in deep or bool(mask & images[j])
                                        for j in range(n)) for mask in range(1 << n))


def permutation_test(images, deep, perms):
    return any(all(j in deep or (1 << i) & images[j] for j, i in enumerate(p))
               for p in perms)


def core_tests():
    results = []
    for n in range(1, 6):
        perms = list(permutations(range(n)))
        subsets = [{j for j in range(n) if (1 << j) & m} for m in range(1 << n)]
        total = yes = idempotent = naive_false_positives = 0
        for alpha in product(range(-1, n), repeat=n):
            idem = all(i < 0 or alpha[i] == i for i in alpha)
            if n == 5 and not idem:
                continue
            images = [0 if i < 0 else 1 << i for i in alpha]
            for deep in subsets:
                ok = subset_capacity(images, deep)
                require(permutation_test(images, deep, perms) == ok, "permutation")
                vals = [alpha[j] for j in range(n) if j not in deep]
                require(ok == (-1 not in vals and len(set(vals)) == len(vals)), "restriction")
                naive = len(set(range(n)) - set(alpha)) <= len(deep)
                require(not ok or naive, "missing count")
                total += 1
                yes += ok
                idempotent += idem
                naive_false_positives += naive and not ok
        results.append(dict(n=n, total=total, idempotent=idempotent, matched=yes,
                            naive_false_positives=naive_false_positives))
    relations = matched = 0
    n = 3
    perms = list(permutations(range(n)))
    for images in product(range(1 << n), repeat=n):
        for mask in range(1 << n):
            deep = {j for j in range(n) if (1 << j) & mask}
            ok = subset_capacity(images, deep)
            require(permutation_test(images, deep, perms) == ok, "relation")
            relations += 1
            matched += ok
    return dict(partial_maps_n5_idempotent_only=results,
                arbitrary_relations_n3=dict(total=relations, matched=matched))


def samples():
    # Cross and one-cell perturbation. D={0} is taken from the infinite
    # patterns. These are closed three-index samples of the action.
    cases = [
        ("bad", False, (0,2,2), "total", False),
        ("identity", False, (0,1,2), "total", True),
        ("invalid_change", False, (0,0,2), "invalid", True),
        ("added_cell", True, (0,0,2), "total", True)
    ]
    out = {}
    for name, extra, alpha, expected, match in cases:
        q = tuple(0 if l*j == 0 or (extra and l == j == 1) else None
                  for l, j in product(range(3), repeat=2))
        actions = ((tuple((i,0) for i in alpha), ((0,0), (1,0), (1,0))),)*4
        result = table_check(3, 2, [[0]], q, actions)
        images = [1 << i for i in alpha]
        ok = permutation_test(images, {0}, permutations(range(3)))
        require(result == expected and ok == match, name)
        neighbors = sorted({0} | {j for j, i in enumerate(alpha) if i in {0,1}})
        out[name] = dict(table=result, finite_core_match=ok, neighbors_of_0_1=neighbors)
    return out


def noncommutative():
    # S3, composed from right to left. All multipliers are explicit.
    g = list(permutations(range(3)))
    m = [[g.index(tuple(x[y[i]] for i in range(3))) for y in g] for x in g]
    inv = [r.index(0) for r in m]
    r, s = [1,3,4], [2,4,5]
    q = [m[r[l]][s[j]] for l,j in product(range(3), repeat=2)]
    # Four different actions, each retaining two distinct images.
    def side(k, left):
        a = [k,k,2]
        return tuple((i, m[inv[s[i]]][s[j]] if left else m[r[j]][inv[r[i]]])
                     for j,i in enumerate(a))
    family = [(side(i,True), side(j,False)) for i,j in product(range(2), repeat=2)]
    require(table_check(3, 2, m, q, family) == "total", "S3 rectangle")
    wrong = sum(m[c[1]][q[3*l+c[0]]] != m[q[3*b[0]+j]][b[1]]
                for a,d in family for j,c in enumerate(a) for l,b in enumerate(d))
    require(wrong > 0, "insensitive to reversed multipliers")
    solves = 0
    for x, p, y in product(range(6), repeat=3):
        u = m[x][inv[m[p][y]]]
        require(m[m[u][p]][y] == x, "left solve")
        require(m[p][m[inv[p]][x]] == x, "right solve")
        solves += 1
    return dict(associative_actions=len(set(family)), reversed_link_failures=wrong,
                solve_triples=solves)


if __name__ == "__main__":
    print(json.dumps(dict(
        C2_2x2_singleton_top=exhaustive(2, 1),
        trivial_2x2_rectangular_top_locally_valid=exhaustive(1, 2),
        S3_3x3_rectangular_top=noncommutative(), samples=samples(),
        finite_cores=core_tests()), indent=2, sort_keys=True))
