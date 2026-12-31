"""Exhaust the topology reduction preceding the five-terminal certificate.

Place next to fivecheck.py and run with Python 3.10+. Suppress unary vertices
first. An internal edge is identified by its proper nonsingleton descendant
set. Such sets determine a rooted leaf-labelled tree exactly when they are
laminar. The root and all singleton sets are implicit. A binary refinement
adds sets, with copy probability one on the added edges.

We check every binary refinement and both possible choices of perfect root
edge after the scaling argument. Neither edge strengths nor decoders are
sampled here. The scaling inequality and the conditional cherry reduction
are separate analytical steps.
"""

from collections import Counter
from itertools import combinations, permutations

from fivecheck import SHAPES, U, V


ROOT = 31
TIPS = tuple(1 << i for i in range(5))
INTERNAL = tuple(m for m in range(1, ROOT) if m.bit_count() > 1)


def require(test, details):
    if not test:
        raise ArithmeticError(details)


def laminar(family):
    return all((a & b) in (0, a, b) for a, b in combinations(family, 2))


def children(mask, family):
    parts = [e for e in TIPS + family if e != mask and e & mask == e]
    return tuple(e for e in parts if not any(e != f and e & f == e for f in parts))


def validate(family):
    arities = []
    for parent in family + (ROOT,):
        blocks = children(parent, family)
        require(len(blocks) >= 2 and sum(blocks) == parent, (family, parent, blocks))
        require(all(a & b == 0 for a, b in combinations(blocks, 2)), blocks)
        arities.append(len(blocks))
    require(sum(k - 1 for k in arities) == 4, arities)
    return all(k == 2 for k in arities)


def rename(mask, perm):
    return sum(perm[i] for i, tip in enumerate(TIPS) if mask & tip)


def canonical(family, maps):
    return min(tuple(sorted(rename(e, p) for e in family)) for p in maps)


def main():
    require((U, V) == (3, 28), (U, V))
    # Sum of (arity - 1) is four, so at most three proper internal sets.
    all_trees = [t for k in range(4) for t in combinations(INTERNAL, k) if laminar(t)]
    binary = [t for t in all_trees if validate(t)]
    require((len(all_trees), len(binary)) == (236, 105), (len(all_trees), len(binary)))
    refinements = 0
    for family in all_trees:
        refiners = [t for t in binary if set(family) <= set(t)]
        require(refiners, family)
        refinements += len(refiners)
    # Each binary tree gives one family for every subset of its three edges.
    require(refinements == 105 * 8, refinements)
    counts = Counter()
    orbits = set()
    observed = set()
    for first in range(1, ROOT):
        if first.bit_count() != 2:
            continue
        # The other group has size three. Both names of the rare color
        # give the same cases after exchanging the two root coordinates.
        maps = [p for p in permutations(TIPS) if rename(first, p) == U]
        require(len(maps) == 12, maps)
        second = ROOT ^ first
        for family in binary:
            if any(e.bit_count() == 2 and not (e & first and e & second) for e in family):
                counts["same-color cherry"] += 1
                continue
            orbits.add(canonical(family, maps))
            counts["mixed cherries only"] += 1
            for perfect in children(ROOT, family):
                if perfect in TIPS:
                    counts["perfect leaf"] += 1
                    continue
                reduced = tuple(e for e in family if e != perfect)
                parts = children(ROOT, reduced)
                sizes = tuple(sorted(e.bit_count() for e in parts))
                require(sizes in ((1, 1, 3), (1, 2, 2)), (family, perfect, sizes))
                # At the new ternary root two singleton children can
                # have the same color. Only two-leaf clades must be mixed.
                pair = canonical(reduced, maps)
                require(pair in SHAPES, (first, family, perfect, pair))
                observed.add(pair)
                counts[str(pair)] += 1
    require(observed == set(SHAPES) and len(orbits) == 5, (observed, orbits))
    require(counts["same-color cherry"] + counts["mixed cherries only"] == 10 * 105, counts)
    require(counts["perfect leaf"] + sum(counts[str(p)] for p in SHAPES)
            == 2 * counts["mixed cherries only"], counts)
    print(f"{len(all_trees)} rooted trees, {len(binary)} binary, {refinements} refinements")
    print("Uncontracted orbits without a same-color cherry:", sorted(orbits))
    print("Across ten choices of the two-element color class:", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
