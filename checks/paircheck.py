"""Independent finite checks for the four-terminal bound and the one-turn votes.

Run with Python 3.10 or later and assertions enabled. Only the standard library
is needed. The first check uses integers, the second uses double precision.
"""
from collections import defaultdict
from itertools import combinations, product
from math import fsum, log, prod, sqrt

SIGNS = (-1, 1)
STATES = list(product(SIGNS, repeat=2))
CHARACTERS = [(u, v, u * v) for u, v in STATES]
TOL = 1e-13


def four_terminals():
    """Compute the four coefficients from path unions on the six-edge grid."""
    designs = [(i, j, *sorted(set(range(4)) - {i, j}))
               for i, j in combinations(range(4), 2)]
    counts = [0] * 5
    equal = below = 0
    # Every copy probability has denominator 3. Number the two root edges
    # 0,1 and the four terminal edges 2,...,5 from left to right.
    paths = [{i // 2, i + 2} for i in range(4)]
    unions = {(i, j): paths[i] | paths[j] for i, j in product(range(4), repeat=2)}
    for edge in product(range(4), repeat=6):
        # Multiplying the distinct edges counts the common prefix once.
        pair = {key: prod(edge[k] for k in union) * 3**(4 - len(union))
                for key, union in unions.items()}
        single = [pair[i, i] for i in range(4)]  # scaled by 3^4
        scores = []
        for i, j, k, l in designs:
            p, q, r, s = pair[i, k], pair[i, l], pair[j, k], pair[j, l]
            val = sum(abs(p + y*q + x*r + x*y*s) for x, y in STATES)
            scores.append(val)  # correlation scaled by 4 * 3^4
        best, target = max(scores), 4 * max(single)
        assert best <= target
        active = sum(v > 0 for v in single)
        assert (best > 0) == (active >= 2)
        assert (min(scores) == 0 < best) == (active == 2)
        counts[active] += 1
        equal += best == target > 0
        below += best < target
    assert counts == [361, 684, 1350, 972, 729]
    assert (equal, below) == (355, 3380)
    print("4096 trees x 6 balanced designs. Counts by positive paths (0..4)", *counts)
    print("Among positive single-path optima, best split equal / strictly below", equal, below)


def conditional_words(root, m, n, theta, turns):
    """Propagate the hidden all-left state and emitted one-turn votes jointly."""
    grid = {(*root, ()): 1.0}
    for j in range(m + 1, n + 1):
        left = sqrt(1 - 1/j)
        if j in turns:
            # Multiply the actual suffix edges, then weaken by an independent
            # binary channel so the correlation with the departure sign is 1/sqrt(n).
            raw = sqrt((1 + theta/log(j))/j) * prod(
                sqrt(1 - 1/k) for k in range(j + 1, n + 1))
            factor = 1 / (sqrt(n) * raw)
            assert 0 <= factor <= 1 + TOL
            gain = raw * min(1.0, factor)
            assert abs(gain - 1/sqrt(n)) < TOL
        nxt = defaultdict(float)
        for (u, v, word), mass in grid.items():
            # A vote is emitted from the parent before advancing down the
            # spine. All previously emitted votes remain in the joint state.
            if j in turns:
                emissions = [(word + (y,), (1 + gain*y*v)/2) for y in SIGNS]
            else:
                emissions = [(word, 1.0)]
            for reply, weight in emissions:
                for i, k in STATES:
                    step = (1 - left)/4 + left * ((i, k) == (u, v))
                    nxt[i, k, reply] += mass * weight * step
        grid = nxt
    answers = defaultdict(float)
    for (u, _, word), mass in grid.items():
        answers[u, word] += mass
    assert len(answers) == 2**(len(turns) + 1)
    assert abs(fsum(answers.values()) - 1) < TOL
    return answers


def vote_block(m, n, theta, turns):
    """Test the local simulation for fixed one-turn positions, not label coverage."""
    assert len(set(turns)) == len(turns) and all(m < j <= n for j in turns)
    assert 0 <= theta <= 2
    if m == n//2:
        assert n >= 8 and len(turns) == n - m
        eta, minimum = 1/72, 1/24
    else:
        assert n >= 36 and m == n//9 and len(turns) == m
        assert 8*m <= n - m
        eta, minimum = 1/864, 1/288
    rows = [conditional_words(root, m, n, theta, turns) for root in STATES]
    words = sorted(rows[0])
    q, strength = len(turns)/n, sqrt(m/n)
    estimates = {}
    for word in words:
        # A zero estimate represents the conditional mean of a fair tie break.
        contrast = [fsum(row[word] * ch[j] for row, ch in zip(rows, CHARACTERS))
                    for j in range(3)]
        estimates[word] = [1 if x > TOL else -1 if x < -TOL else 0 for x in contrast]
    corr = []
    for row, ch in zip(rows, CHARACTERS):
        at = fsum(row[w]*ch[2]*w[0]*sum(w[1])/sqrt(n) for w in words)
        vt = fsum(row[w]*ch[1]*sum(w[1])/sqrt(n) for w in words)
        ua = fsum(row[w]*ch[0]*w[0] for w in words)
        second = fsum(row[w]*sum(w[1])**2/n for w in words)
        assert abs(ua - strength) < TOL
        assert abs(vt - fsum(sqrt(m/(j-1)) for j in turns)/n) < TOL
        assert abs(at - strength*q) < TOL
        assert second <= q + q*q + TOL
        corr.append([fsum(row[w]*ch[j]*estimates[w][j] for w in words)
                     for j in range(3)])
    alpha = corr[0]
    assert min(alpha) >= minimum
    assert eta * fsum(1/x for x in alpha) <= 1
    assert all(abs(x - y) < TOL for c in corr for x, y in zip(c, alpha))
    # The kernel is affine in the three estimates, so tie breaks can be
    # integrated out before checking all input and output states.
    error = 0.0
    for output, signs in zip(STATES, CHARACTERS):
        kernel = {w: (1 + eta * fsum(x*y/z for x, y, z in
                  zip(estimates[w], signs, alpha)))/4 for w in words}
        assert min(kernel.values()) >= 0
        for root, row in zip(STATES, rows):
            got = fsum(row[w]*kernel[w] for w in words)
            want = (1 - eta)/4 + eta * (root == output)
            error = max(error, abs(got - want))
    assert error < TOL
    return alpha


def one_turn_votes():
    # n is the last split index. The first case uses all one-turn reports.
    # In the other cases the selected m positions represent one fixed good block.
    cases = [(4, 8, (5, 6, 7, 8)), (4, 36, (5, 22, 26, 36)),
             (4, 44, (41, 42, 43, 44)), (6, 54, (7, 18, 27, 31, 41, 47))]
    for m, n, turns in cases:
        runs = [vote_block(m, n, theta, turns) for theta in (0, 0.5, 1, 2)]
        assert all(abs(x - y) < TOL for row in runs for x, y in zip(row, runs[0]))
        print("m, n, turns", m, n, turns, "correlations", *(f"{x:.9f}" for x in runs[0]))
    print("16 local distributions at theta = 0, 0.5, 1, 2. Channel errors below 1e-13.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    four_terminals()
    one_turn_votes()
