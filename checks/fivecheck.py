"""Check the five-terminal certificate using only Python 3.10+ integers.

Run with --rows to print all tight inequalities in machine-readable form.
Every row (b, h) means 2 * dot(b, signs) <= h.  The left side is
16 times the complementary correlation for a fixed equivariant decoder.
The right side is 16 times the correlation of the mixed majority rule.

Bits 0 and 1 report U.  Bits 2, 3, 4 report V.  Bit j set in a word
denotes a negative sign at terminal j.  Normalize the first U and V
outcomes to +1, then encode the three remaining signs in order 1, 3, 4.
"""

import argparse
import json
from collections import Counter


SHAPES = ((5, 10), (5, 7), (5, 13))
PAIRS = ((19, 19), (31, 31), (2, 31), (1, 31),
         (13, 19), (1, 1), (2, 2), (8, 19))
U, V = 3, 28
ODD = tuple(s for s in range(32) if s.bit_count() % 2)
MIXED = tuple(s for s in range(32)
              if (s & U).bit_count() % 2 and (s & V).bit_count() % 2)
RULES = tuple(sorted({s for pair in PAIRS for s in pair}))


def sign(mask):
    return (-1) ** (mask.bit_count() % 2)


def vote(word, rule):
    return 1 if 2 * (word & rule).bit_count() < rule.bit_count() else -1


def exact(numerator, denominator):
    value, remainder = divmod(numerator, denominator)
    if remainder:
        raise ArithmeticError((numerator, denominator))
    return value


def walsh(cuts):
    """The expanded moments that survive all edges with a fresh draw."""
    mixed = [s for s in MIXED if all(sign(s & e & U) == sign(s & e & V) == 1
                                     for e in cuts)]
    direct = [s for s in ODD if all(sign(s & e) == 1 for e in cuts)]
    words = [w for w in range(32) if not (w & 5)]
    b = tuple(sum(sign(w & s) for s in mixed) for w in words)
    d = {}
    for rule in RULES:
        if rule.bit_count() == 1:
            d[rule] = 8 * (rule in direct)
        elif rule.bit_count() == 3:
            d[rule] = 4 * (sum(s in direct for s in (1, 2, 4, 8, 16) if s & rule)
                           - (rule in direct))
        else:
            d[rule] = sum({1: 3, 3: -1, 5: 3}[s.bit_count()] for s in direct)
    return b, d


def cluster_check(cuts):
    """Independently evaluate each deterministic copy forest at root (+,+).

    Every redraw starts a new cluster.  The closest redraw to a terminal
    has the smallest descendant set containing it.  A cluster not joined
    to the root supplies independent fair signs for its distinct queries.
    """
    cluster = [min((e for e in cuts if e & (1 << i)),
                   key=int.bit_count, default=0) for i in range(5)]

    def words(split):
        groups = {}
        for i, c in enumerate(cluster):
            if c:
                key = (c, split and i >= 2)
                groups[key] = groups.get(key, 0) | (1 << i)
        out = [0]
        for group in groups.values():
            out += [w | group for w in out]
        return out

    coeff = [0] * 8
    split_words = words(True)
    for w in split_words:
        normalized = w ^ (U if w & 1 else 0) ^ (V if w & 4 else 0)
        index = ((normalized >> 1) & 1) | ((normalized >> 2) & 6)
        coeff[index] += (1 if w & 1 else -1) * (1 if w & 4 else -1)
    b = tuple(exact(8 * x, len(split_words)) for x in coeff)
    direct_words = words(False)
    d = {s: exact(8 * sum(vote(w, s) for w in direct_words), len(direct_words))
         for s in RULES}
    return b, d


def vertices():
    for shape in SHAPES:
        edges = (1, 2, 4, 8, 16) + shape
        for redraw in range(128):
            cuts = [e for i, e in enumerate(edges) if redraw & (1 << i)]
            b, d = walsh(cuts)
            if (b, d) != cluster_check(cuts):
                raise ArithmeticError(("cluster mismatch", shape, redraw))
            yield b, tuple(d[i] + d[j] for i, j in PAIRS)


def check():
    data = list(vertices())
    tight, stats = [], []
    for k in range(len(PAIRS)):
        active = [(b, h[k]) for b, h in data if any(b) and h[k] < 16]
        bound = {}
        for b, value in active:
            bound[b] = min(bound.get(b, 16), value)
        tight.append(sorted(bound.items()))
        stats.append((len(active), len(set(active)), len(bound)))

    winners = []
    for index in range(256):
        f = tuple(1 - 2 * ((index >> j) & 1) for j in range(8))
        lhs = {b: 2 * sum(x * y for x, y in zip(b, f)) for b, _ in data}
        passed = [all(lhs[b] <= value for b, value in rows) for rows in tight]
        full = [all(lhs[b] <= h[k] for b, h in data) for k in range(len(PAIRS))]
        if passed != full or not any(passed):
            raise ArithmeticError(("decoder mismatch", index, passed, full))
        winners.append(passed.index(True))

    report = {
        "pairs": PAIRS,
        "vertices": len(data),
        "zero_forms": sum(not any(b) for b, _ in data),
        "distinct_forms": len({b for b, _ in data}),
        "distinct_joint_rows": len(set(data)),
        "active_distinct_tight": stats,
        "first_cover": [Counter(winners)[k] for k in range(len(PAIRS))],
    }
    return report, tight


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", action="store_true", help="include tight rows")
    args = parser.parse_args()
    report, rows = check()
    if args.rows:
        report["tight"] = rows
    print(json.dumps(report))
