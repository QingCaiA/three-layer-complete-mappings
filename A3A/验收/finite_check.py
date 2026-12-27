"""Independent finite cross-check. Does not load the Lean code or simulate infinite tails."""
from itertools import product
from functools import lru_cache
from collections import Counter
import json

I = range(4)
grid = list(product(I, range(2)))

@lru_cache(None)
def witness(image):
    # Each triple records a right input, its product, and the left input.
    # A distinct top input can be reserved for every marked TOP use.
    def search(todo, outputs, used, route):
        if not todo:
            return route
        j, bit = todo[0]
        for i in I:
            z = (i, bit)
            if z in outputs:
                continue
            choices = [('TOP', i)] if i in image else []
            choices.extend((i, l) for l in (0, 1) if l == 0 or j == 0)
            for x in choices:
                if x in used:
                    continue
                new_used = used if x[0] == 'TOP' else used | {x}
                result = search(todo[1:], outputs | {z}, new_used, route + [((j, bit), z, x)])
                if result is not None:
                    return result
        return None
    return search(sorted(grid, reverse=True), set(), set(), [])

def check():
    counts = Counter()
    records = []
    for sigma in product(I, repeat=4):
        image = frozenset(sigma)
        result = witness(image)
        ok = result is not None
        if ok:
            left = [x for _,_,x in result if x[0] != 'TOP']
            if len(set(left)) != len(left) or {c for c,_,_ in result} != set(grid) or {z for _,z,_ in result} != set(grid):
                raise ValueError('coverage or repetition')
            for (j,t), (i,u), (a,b) in result:
                if t != u or not ((b == i and i in image) if a == 'TOP' else (a == i and (b == 0 or j == 0))):
                    raise ValueError('invalid product')
        if ok != (len(image) >= 2):
            raise ValueError(sigma)
        counts[len(image),ok] += 1
        if sigma in ((3,3,3,3),(0,0,1,1),(0,1,2,3)):
            records.append(dict(sigma=sigma, route=result))
    return dict(scope='middle nonzero grid only', tested=sum(counts.values()),
                groups=[dict(image_size=k,exists=ok,count=v) for (k,ok),v in sorted(counts.items())],
                examples=records)

if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
