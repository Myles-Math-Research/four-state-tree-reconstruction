# Reproducing the checks

All commands below start in the project root unless stated otherwise. The programs run locally and use no external data. The paper and third-party build tools have [separate build instructions](../paper/BUILD.md). See the [proof map](../lean/README.md) for the scope of the formalization.

## File integrity

For an unmodified package or a checkout with LF line endings, run

```sh
python3 -B checks/verify_files.py
```

The [manifest](../SHA256SUMS) authenticates no identity on its own. Compare the archive digest with the published release digest before relying on the files. The verification script checks all listed files and local documentation links. It permits additional files, such as a locally built Mathlib cache.

## Finite calculations

Use standard Python 3.10 or later with assertions enabled. No GPU, third-party module or network connection is needed.

```sh
python3 -B checks/run.py
```

The wrapper runs all six programs below and ends with `PASS. Six finite checks.` The smaller computations can also be run individually.

| Program | Check and expected result |
| --- | --- |
| [fivecheck.py](fivecheck.py) | Evaluate all 256 eight-sign tables on three shapes with 128 redraw masks each. Integer character and independent copy-component calculations agree at all 384 vertices. The 23 distinct linear forms give first-cover counts 208, 24, 9, 6, 4, 2, 2, 1 in equation (25) order. Add `--rows` to print the tight inequalities. |
| [shapes.py](shapes.py) | Enumerate 236 rooted trees on five named terminals with unary vertices suppressed, their 105 binary cases and 840 refinement relations. Across all ten choices of two first-coordinate leaves there are 510 binary cases with a same-type terminal pair and 540 remaining cases. Both possible perfect root edges are checked. |
| [smallcheck.py](smallcheck.py) | Compute exact rational success by conditional likelihoods under every fixed split, also allowing unequal group sizes. At five terminals the best split, best single direct answer and all direct answers give 25/32, 3/4 and 27/32, respectively. At six the split and direct scores are 73/90 and 4/5. A strictly noisy variant and the four-leaf changed-prior check are included. Add `--all` for all assignment classes. |
| [paircheck.py](paircheck.py) | Use path-union probabilities on 4,096 four-terminal trees and six balanced assignments per tree. Among the 3,735 instances with positive strongest-path score, 355 equalities and 3,380 strict losses occur for the best split versus the best single direct vote. A separate calculation tests the weak four-state kernels on 16 local blocks with absolute error under $10^{-13}$. |
| [reproduce.py](reproduce.py) | Character inversion on all six-edge grids with strengths in $\{0,1/3,2/3,1\}$. Of 4,096 trees, 1,350 are sensitive to the assignment in the sense of zero versus positive advantage. In 148 positive cases $2r\le C$. No split beats direct decoding. Posterior contrasts on the grid use integers. Capacity comparisons use 70-digit decimal arithmetic. |
| [crosscheck.py](crosscheck.py) | Independently sum hidden states and pool complete outputs for nine one-bit designs plus full data on the whole grid. Check sign orbits including zero likelihoods, the completion law for 1 to 9 positions, and the two capacity recursions up to split index 4,096 at nine parameters. Compare likelihoods to the transform. |

At $\theta=1$, both depth routines give the following optimal success probabilities, rounded from floating point. These computations are checks of Table 1. They cannot locate the first eventual crossing.

| Splits | Direct | Right-turn parity |
| ---: | ---: | ---: |
| 1 | 0.933012702 | 0.784056623 |
| 2 | 0.893098857 | 0.761369649 |
| 3 | 0.872903440 | 0.765748696 |
| 4 | 0.856928364 | 0.766465491 |

In the five-terminal certificate, masks are read from the least significant bit. Redraws are latent variables. One direct rule must work for **all** masks for each fixed split table. A test that selected a different decoder at each vertex would check a different problem. The two implementations compare all vertices before and after compressing identical left-hand sides. The finite programs do not sample tree states or train models.

## Lean verification

The [toolchain](../lean/lean-toolchain) is Lean 4.33.1. The [Lake file](../lean/lakefile.toml) pins Mathlib to commit `0df444a360eaa60ab8c11dca51a86af692955474`. We tested on Linux using the matching prebuilt dependencies. In a matching environment with `lean`, `leanchecker` and Python 3.10+ on PATH and the dependency objects on LEAN_PATH, run

```sh
python3 -B checks/verify_lean.py --fresh
```

The script checks the Lean version and declared revision. When supplying prebuilt objects without a Lake manifest, verify the Mathlib checkout yourself, for example with `git rev-parse HEAD` in that checkout. Keep unrelated project objects off LEAN_PATH. The source package deliberately omits compiled artifacts.

A separate way to provision dependencies with elan and Lake is shown below. This can require a large network transfer and disk cache. It is optional for readers with the matching prebuilt environment. The clean replay for this release used the prebuilt route above.

```sh
cd lean
lake update
lake exe cache get Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum
lake env python3 -B ../checks/verify_lean.py --fresh
```

The [verifier](verify_lean.py) copies each project source into an empty temporary directory. It checks the import graph, verifies the resolved project dependencies with `lean --deps`, compiles in dependency order with one Lean thread, disables automatic implicit parameters and treats warnings as errors. It checks separately stated targets, prints the axiom dependencies of each named theorem, and checks that the graph beneath `Results` contains all project modules. The allowlist is `propext`, `Classical.choice`, `Quot.sound`.

Two deliberate errors must be rejected. The first counts a shared edge twice. The second assigns the all-direct success probability to the optimal six-leaf split. The corresponding Lean errors in a successful log are intentional. The expected summary is `axiom reports 533 project modules 55`. A successful run ends in `PASS. Temporary build released.` followed by timing information.

Omitting `--fresh` still rebuilds the project and runs both controls. The flag adds `leanchecker --fresh -v Results` to replay the imported declarations from an empty kernel environment. This uses the Lean kernel implementation. It does not constitute a separate proof of the hypotheses or an independently implemented checker. It does not verify the external computer-assisted certificate discussed in [SOURCES.md](../SOURCES.md). The temporary directory and the time needed for replay can be substantial.
