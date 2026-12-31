"""Exact five- and six-terminal checks by likelihood recursion (Python 3.10+).

Each input tree is a sequence of (copy probability, subtree) edges.
Terminal numbers increase from left to right.  A query string is fixed
before all outcomes.  The decoder sees just the resulting ordered bits.
Run with --all to include the score histogram for unbalanced queries too.
"""

import argparse
import json
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def pairs(strengths, terminal, sizes):
    """Make one small star below each child of the root."""
    leaves = iter(range(sum(sizes)))
    return tuple((q, tuple((terminal, next(leaves)) for _ in range(k)))
                 for q, k in zip(strengths, sizes, strict=True))


def likelihoods(tree, query):
    """Return the common denominator and one likelihood row per outcome.

    Column order is (++), (+-), (-+), (--).  A leaf marked '-' is hidden.
    An outcome of zero probability has a row of four zeros.
    """
    if isinstance(tree, int):
        question = query[tree]
        ones = {"U": (0, 0, 1, 1), "V": (0, 1, 0, 1), "X": (0, 1, 1, 0)}
        if question == "-":
            return 1, [(1, 1, 1, 1)]
        bit = ones[question]
        return 1, [tuple(1 - x for x in bit), bit]

    denominator = 1
    rows = [(1, 1, 1, 1)]
    for q, child in tree:
        a, b = q.numerator, q.denominator
        if not 0 <= a <= b:
            raise ValueError(q)
        local_den, local = likelihoods(child, query)
        passed = []
        for y in local:
            reset = (b - a) * sum(y)
            passed.append(tuple(4 * a * x + reset for x in y))
        denominator *= 4 * b * local_den
        rows = [tuple(x * z for x, z in zip(left, right))
                for left in rows for right in passed]
    if any(sum(col) != denominator for col in zip(*rows)):
        raise ArithmeticError("a conditional law does not sum to one")
    return denominator, rows


def success(tree, query):
    denominator, rows = likelihoods(tree, query)
    if len(rows) != 2 ** (len(query) - query.count("-")):
        raise ArithmeticError("missing outcome rows")
    return F(sum(max(a + d, b + c) for a, b, c, d in rows), 4 * denominator)


def histogram(scores):
    groups = defaultdict(list)
    for query, value in scores.items():
        groups[value].append(query)
    return [{"success": str(value), "count": len(groups[value]),
             "assignments": groups[value]} for value in sorted(groups, reverse=True)]


def trial(strengths, sizes, terminal, specified, include_all):
    tree = pairs(strengths, terminal, sizes)
    n = sum(sizes)
    singles = [success(tree, "-" * i + "X" + "-" * (n - i - 1)) for i in range(n)]
    if max(singles) != (1 + max(strengths) * terminal) / 2:
        raise ArithmeticError("best one-leaf score disagrees with path product")
    direct = success(tree, "X" * n)
    scores = {"".join(t): success(tree, t) for t in product("UV", repeat=n)}
    for query, value in scores.items():
        swapped = "".join("V" if letter == "U" else "U" for letter in query)
        if scores[swapped] != value:
            raise ArithmeticError("coordinate swap changed a score")
    if scores["U" * n] != F(1, 2) or scores["V" * n] != F(1, 2):
        raise ArithmeticError("a lone group revealed the target")
    balanced = {q: s for q, s in scores.items() if abs(n - 2 * q.count("U")) <= 1}
    chosen = balanced[specified]
    report = {
        "root_strengths": list(map(str, strengths)),
        "branch_sizes": sizes,
        "terminal_strength": str(terminal),
        "best_single_direct": str(max(singles)),
        "all_direct": str(direct),
        "specified": specified,
        "specified_success": str(chosen),
        "specified_minus_direct": str(chosen - direct),
        "specified_minus_single": str(chosen - max(singles)),
        "balanced_count": len(balanced),
        "balanced_best": str(max(balanced.values())),
        "balanced_histogram": histogram(balanced),
        "unrestricted_best": str(max(scores.values())),
        "unrestricted_winners": histogram(scores)[0]["assignments"],
    }
    if include_all:
        report["unrestricted_histogram"] = histogram(scores)
    return report


def prior_query(leaf, query):
    den, rows = likelihoods(pairs((F(1, 2),)*2, leaf, (2, 2)), query)
    return F(sum(max(9*(a+d), b+c) for a,b,c,d in rows), 20*den)


def check(include_all=False):
    six = (F(1, 3), F(1, 3), F(3, 5))
    result = {
        "five": trial((F(1, 2),) * 3, (2, 2, 1), F(1), "UVUVV", include_all),
        "six": trial(six, (2, 2, 2), F(1), "UVUVUV", include_all),
        "six_noisy": trial(six, (2, 2, 2), F(999, 1000), "UVUVUV", include_all),
    }
    expected = {
        "five": ("3/4", "27/32", "25/32"),
        "six": ("4/5", "4/5", "73/90"),
        "six_noisy": ("7997/10000", "63989327977351663/80000000000000000",
                      "32422226675994335333/40000000000000000000"),
    }
    for key, values in expected.items():
        if tuple(result[key][k] for k in
                 ("best_single_direct", "all_direct", "specified_success")) != values:
            raise ArithmeticError((key, result[key]))
        sizes = result[key]["branch_sizes"]
        winning = ["".join(blocks) for blocks in product(
            *(("UV", "VU") if k == 2 else ("U", "V") for k in sizes))]
        hist = result[key]["balanced_histogram"]
        if (hist[0]["assignments"] != winning
                or result[key]["unrestricted_winners"] != winning
                or [x["count"] for x in hist] != ([8, 8, 4] if key == "five"
                                                  else [8, 4, 8])):
            raise ArithmeticError(("wrong assignment classes", key, hist))
    if F(result["six_noisy"]["specified_minus_direct"]) <= 0:
        raise ArithmeticError("the noisy example did not reverse the ordering")
    scores = [prior_query(leaf, query) for leaf in (F(1), F(19,20))
              for query in ("XXXX", "UVUV")]
    if scores != [F(9,10), F(73,80), F(9,10), F(5783879,6400000)]:
        raise ArithmeticError(("changed prior comparison", scores))
    result["prior_9_to_1"] = list(map(str, scores))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="also list unbalanced scores")
    print(json.dumps(check(parser.parse_args().all), indent=2))
