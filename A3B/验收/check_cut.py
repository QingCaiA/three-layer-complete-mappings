"""Finite checks only. No Lean sources or prior results are read.

All functions count simultaneous permutations f and x |-> x f(x).
The rectangular tests use finite index sets throughout. They check
the multiplication and the finite cuts, not the countable thresholds.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import factorial, prod


def require(ok, witness):
    if not ok:
        raise ValueError(witness)


def associative(t):
    return all(t[t[x][y]][z] == t[x][t[y][z]]
               for x, y, z in product(range(len(t)), repeat=3))


def permutations_cm(t):
    return {f for f in permutations(range(len(t)))
            if len({t[x][r] for x, r in enumerate(f)}) == len(t)}


def restrict_table(t, part, zero):
    # Compress an ideal, or adjoin one zero to a chosen block.
    index = {x: i for i, x in enumerate(part)}
    n = len(part)
    if not zero:
        return tuple(tuple(index[t[x][y]] for y in part) for x in part)
    return tuple(tuple(index.get(t[x][y], n) for y in part) + (n,)
                 for x in part) + ((n,) * (n+1),)


def all_nonempty_ideals(t):
    s = range(len(t))
    for size in range(1, len(t)+1):
        for block in combinations(s, size):
            if all(t[x][y] in block and t[y][x] in block for x in block for y in s):
                yield block


def patterns(s, family):
    blocks = {}
    for x in s:
        key = tuple(x in i for i in family)
        blocks.setdefault(key, []).append(x)
    return tuple(tuple(block) for block in blocks.values())


def principal_partition(t, s, ideals):
    blocks = {}
    for x in s:
        cell = ({x} | {t[a][x] for a in s} | {t[x][b] for b in s}
                | {t[t[a][x]][b] for a in s for b in s})
        require(cell == set.intersection(*(set(i) for i in ideals if x in i)), (t, x))
        blocks.setdefault(frozenset(cell), []).append(x)
    return tuple(tuple(block) for block in blocks.values())


def test_small(n, controls):
    s = range(n)
    stats = Counter()
    table_digest = sha256()
    for entries in product(s, repeat=n*n):
        stats['raw_tables'] += 1
        t = tuple(entries[i:i+n] for i in range(0, n*n, n))
        if not associative(t):
            continue
        stats['labelled_semigroups'] += 1
        cms = permutations_cm(t)
        require(exact_count(t) == len(cms), (t, 'independent enumeration'))
        stats['cm_positive'] += bool(cms)
        stats['sum_cm'] += len(cms)
        ideals = tuple(all_nonempty_ideals(t))
        stats['nonempty_ideals'] += len(ideals)
        stats['proper_nonempty_ideals'] += len(ideals)-1
        principal = principal_partition(t, s, ideals)
        require(principal == patterns(s, ideals), t)
        stats['principal_factors'] += len(principal)

        @cache
        def block_maps(block):
            table = restrict_table(t, block, True)
            z = len(block)
            maps = permutations_cm(table)
            require(all(f[z] == z for f in maps), (table, 'zero'))
            return tuple(tuple(block[f[i]] for i in range(z)) for f in sorted(maps))

        def check_partition(blocks):
            pieces = [block_maps(block) for block in blocks]
            require(len(cms) == prod(map(len, pieces)), (t, blocks, 'cardinality'))
            got = set()
            for fs in product(*pieces):
                g = dict(pair for block, f in zip(blocks, fs) for pair in zip(block, f))
                got.add(tuple(g[x] for x in s))
            require(got == cms, (t, blocks, 'reassembly'))

        for block in principal:
            require(associative(restrict_table(t, block, True)), (t, block))
        check_partition(principal)
        for m in range(len(ideals)+1):
            for family in combinations(ideals, m):
                stats['ideal_subfamilies'] += 1
                check_partition(patterns(s, family))
        for ideal in ideals:
            outside = tuple(x for x in s if x not in ideal)
            inside = restrict_table(t, ideal, False)
            quotient = restrict_table(t, outside, True)
            require(associative(inside) and associative(quotient), (t, ideal))
            z = len(outside)
            collapse = tuple(z if x in ideal else outside.index(x) for x in s)
            require(all(collapse[t[x][y]] == quotient[collapse[x]][collapse[y]]
                        for x in s for y in s), (t, ideal, 'homomorphism'))
            falls = sum(t[x][y] in ideal for x in outside for y in outside)
            stats['ideals_with_external_falls'] += bool(falls)
            stats['cm_positive_with_external_falls'] += bool(cms and falls)
            maps_i, maps_q = permutations_cm(inside), permutations_cm(quotient)
            require(all(f[z] == z for f in maps_q), (t, ideal, 'zero fixed'))
            require(len(cms) == len(maps_i)*len(maps_q), (t, ideal, 'counts'))
            for f in cms:
                require(all((f[x] in ideal) == (x in ideal) == (t[x][f[x]] in ideal)
                            for x in s), (t, ideal, f))
            glued = set()
            for f, g in product(maps_i, maps_q):
                glued.add(tuple(ideal[f[ideal.index(x)]] if x in ideal
                                else outside[g[collapse[x]]] for x in s))
            require(glued == cms, (t, ideal, 'glue'))
            stats['glued_cm'] += len(glued)
            table_digest.update(bytes(entries + ideal + (len(maps_i), len(maps_q), len(cms), 255)))
            if len(controls) < 2:
                for f in product(s, repeat=n):
                    g = tuple(t[x][f[x]] for x in s)
                    perm_f, perm_g = len(set(f)) == n, len(set(g)) == n
                    if perm_f == perm_g or all((f[x] in ideal) == (x in ideal) for x in s):
                        continue
                    key = 'only_f_bijective' if perm_f else 'only_product_bijective'
                    controls.setdefault(key, dict(table=t, ideal=ideal, f=f, out=g))
    require(stats['labelled_semigroups'] == {1: 1, 2: 8, 3: 113}[n], stats)
    return dict(stats, sha256=table_digest.hexdigest())


@cache
def exact_count(t):
    # Search the whole multiplication table. No layer or ideal is supplied.
    n = len(t)
    # Assign every output once, starting with the rarest values.
    # Each choice consumes one new left argument and one new right argument.
    choices = [[] for _ in range(n)]
    for i, row in enumerate(t):
        for j, x in enumerate(row):
            choices[x].append((1 << i, 1 << j))
    choices.sort(key=len)

    @cache
    def visit(used_left, used_right):
        i = used_left.bit_count()
        if i == n:
            return 1
        return sum(visit(used_left | l, used_right | r)
                   for l, r in choices[i] if not (used_left & l or used_right & r))

    result = visit(0, 0)
    visit.cache_clear()
    return result


def grid_table(top, mid, base, a, b, q, d, order):
    # Read each top point as (t,(m,n)); b uses the entire second coordinate.
    index = {x: i for i, x in enumerate(top + mid + base)}
    by_top = {x: (a[x[0]], d[i], b[x[1]]) for i, x in enumerate(top)}

    def multiply(x, y):
        if y in base:
            return y
        if x in base:
            return base[-1]
        if x in by_top and y in by_top:
            return (x[0], y[1])
        i, u, l = by_top.get(x, x)
        j, v, m = by_top.get(y, y)
        if (l, j) not in q:
            return base[-1]
        return i, (u + q[l, j] + v) % order, m

    return tuple(tuple(index[multiply(x, y)] for y in index) for x in index)


def finite_grids():
    stats = Counter()
    digest = sha256()
    by_order = {}
    shapes = ((1, 1, 1), (2, 1, 1), (1, 2, 1), (2, 1, 2), (1, 2, 2))
    for order in (1, 2, 3):
        for r, c in product((1, 2), repeat=2):
            if order*r*c > 8:
                continue
            cells = tuple(product(range(r), range(c)))
            mid = tuple(product(range(c), range(order), range(r)))
            # Absent entries need no labels. All non-empty rows and columns.
            for entries in product(range(-1, order), repeat=len(cells)):
                q = {cell: z for cell, z in zip(cells, entries) if z >= 0}
                if len({l for l, j in q}) != r or len({j for l, j in q}) != c:
                    continue
                stats['labelled_supports'] += 1
                for u, v, w in shapes:
                    cols = tuple(product(range(v), range(w)))
                    top = tuple(product(range(u), cols))
                    for a, bvals in product(product(range(c), repeat=u),
                                            product(range(r), repeat=len(cols))):
                        b = dict(zip(cols, bvals))
                        if not all((l, j) in q for l in bvals for j in a):
                            stats['unlinked_projections_skipped'] += 1
                            continue
                        stats['linked_projections'] += 1
                        d = tuple((-q[b[col], a[i]]) % order for i, col in top)
                        h = dict(zip(top, d))
                        compat = all((h[i, col] + q[b[col], a[j]] + h[j, tail]) % order
                                     == h[i, tail] for (i, col), (j, tail) in product(top, repeat=2))
                        if not compat:
                            stats['linked_nonflat'] += 1
                            t = grid_table(top, mid, (0,), a, b, q, d, order)
                            require(not associative(t), ('nonflat', t))
                            continue
                        stats['compatible_projections'] += 1
                        baseline = None
                        for size in (1, 2):
                            base = tuple(range(size))
                            t = grid_table(top, mid, base, a, b, q, d, order)
                            require(associative(t), ('associativity', t))
                            n = len(t)
                            s = range(n)
                            stats['max_size'] = max(n, stats['max_size'])
                            require(all(any(t[t[x][y]][x] == x for y in s) for x in s),
                                    ('regularity', t))
                            zero = [x for x in s if all(t[x][y] == t[y][x] == x for y in s)]
                            require(zero == ([n-1] if size == 1 else []), ('zero', t))
                            ideals = (tuple(range(n-size, n)), tuple(range(len(top), n)), tuple(s))
                            blocks = principal_partition(t, s, ideals)
                            expected = (tuple(range(len(top))), tuple(range(len(top), n-size)),
                                        tuple(range(n-size, n)))
                            require(blocks == expected, ('classes', t))
                            counts = tuple(exact_count(restrict_table(t, part, True))
                                           for part in blocks)
                            count = exact_count(t)
                            require(count == prod(counts), ('principal factors', t, count, counts))
                            quotient = restrict_table(t, tuple(range(n-size)), True)
                            reduced = exact_count(quotient)
                            require(counts[-1] == factorial(size) and count == factorial(size)*reduced,
                                    ('bottom', t, count, counts))
                            if baseline is None:
                                baseline = reduced
                            require(baseline == reduced, ('comparison', t, count))
                            by_order.setdefault(f'C{order}_B{size}', Counter())['tables'] += 1
                            by_order[f'C{order}_B{size}']['positive'] += count > 0
                            by_order[f'C{order}_B{size}']['sum_cm'] += count
                            stats['tables'] += 1
                            stats['positive'] += count > 0
                            stats['with_zero_cell'] += len(q) < len(cells)
                            stats['positive_with_zero_cell'] += count > 0 and len(q) < len(cells)
                            digest.update(bytes([n]+[value for row in t for value in row]))
                            digest.update(str((count, counts, reduced)).encode('ascii'))
    require(stats['linked_nonflat'] and stats['positive_with_zero_cell'], stats)
    return dict(stats, by_group_and_bottom=by_order, sha256=digest.hexdigest(),
                top_shapes=shapes, middle_row_and_column_sizes=[1, 2],
                max_middle_elements=8, groups='cyclic 1,2,3', bottom_sizes=[1, 2])


def run():
    controls = {}
    small = {str(n): test_small(n, controls) for n in (1, 2, 3)}
    require(len(controls) == 2, controls)
    return dict(labelled_tables=small, omitted_bijection_counterexamples=controls,
                finite_model_only=finite_grids(), status='PASS')


if __name__ == '__main__':
    print(json.dumps(run(), indent=2, sort_keys=True, ensure_ascii=False))
