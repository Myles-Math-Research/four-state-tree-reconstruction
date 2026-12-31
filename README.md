# Complementary One-Bit Reports on Four-State Broadcast Trees

[中文](README.zh.md) · [Paper (PDF)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Lean results](lean/Results.lean) · [Proof map](lean/README.md) · [Reproduce](checks/README.md)

Two independent fair signs travel down a tree. Each edge copies the pair with its own probability or redraws both signs. Each leaf can send one bit. Should we ask all leaves whether their signs agree?

**When complete observations still reveal the root agreement but direct votes lose it, a balanced split between the two signs always retains a positive advantage.** The questions are fixed by position before any outcomes are seen. Even all the reports from either group alone are independent of the target.

This is a probability theory and information theory result for known, deterministic, locally finite trees. Only one level is observed. Equal report lengths impose a communication constraint. They do not imply equal joint information.

## What the bounds say

Let advantage mean optimal success probability minus $1/2$. Let $C$ be the normalized four-state capacity in equation (1) of the paper, $r$ the largest product of squared copy probabilities on a root-to-leaf path, and $B$ the best advantage among balanced assignments. The group sizes differ by at most one.

| Observation | Guarantee |
| --- | --- |
| All leaves give both signs | The agreement advantage is of order $\sqrt C$. The same order holds for guessing the entire pair above its $1/4$ baseline. |
| Balanced one-bit assignments | $B$ is at least a universal constant times $\sqrt{C(C-r)}$. When $2r\le C$, both the worst-case order $C$ and the best-case order $\sqrt C$ occur. |
| A uniformly random balanced assignment | With probability bounded below, its advantage reaches the same guaranteed order. For $C>0$, the chance of missing a fixed linear bound $c_* C/32$ is at most $1408r/C$. Here $c_*$ is the constant in Theorem 2. |
| A ray whose cumulative copy probability stays bounded away from zero | Side-branch capacity determines whether a balanced assignment can retain an advantage. A single path with no such branches cannot do it. |

The probabilities in the random assignment result refer to the design, before seeing any states. The constants in the proof are conservative. The decoder knows the realized questions, positions and channel parameters. It does not know which edges copied.

## Why six leaves matter

Give the root three children with copy probabilities $1/3,1/3,3/5$. Each child sends its state down two perfect edges. Six direct answers give three repeated votes. Asking one leaf in each pair about each sign reveals all three child states.

| Questions | Optimal success |
| --- | --- |
| Six direct agreement answers | $4/5$ (80%) |
| One of each question per pair | $73/90$ (about 81.11%) |
| Both signs at every leaf | $73/90$ |

The extra information breaks ties when the two weaker children agree on their entire pair. The strict improvement persists when all six final edges have copy probability $999/1000$. **Six is the minimum** under the stated uniform prior and zero-one loss. For at most five leaves all direct answers do at least as well as any fixed split, even without balance. With four leaves the comparison can change under a different prior. Section 5 gives the proof and a finite certificate.

## A fixed rule with two thresholds

On a binary tree, index splits by $k=4,\ldots,n$. The squared left and right copy probabilities are $1-1/k$ and $(1+\theta/\log k)/k$ for $0\le\theta\le 2$. Ask for the first sign after an even number of right turns and the second after an odd number.

* This particular assignment attains the full-observation order. Its advantage stays bounded below exactly when $\theta>1/2$.
* Asking everyone for agreement has this property exactly when $\theta>1$.
* At the respective critical points, the two advantages have orders $(\log\log n)^{-1/4}$ and $(\log\log n)^{-1/2}$.

At $\theta=1$, after four splits the direct rule still wins by about 85.7% to 76.6% in success probability. The eventual ordering follows from the proof. The small-depth calculations do not locate the crossover. For $n\ge36$ a uniform balanced assignment achieves the same order as full observation outside a set of probability at most $2^{-\lfloor n/9\rfloor-3}$. Section 4.4 gives a strictly noisy tree on which the advantage of this rule tends to zero along even depths and stays bounded away from zero along odd depths.

## Evidence and scope

The [paper](paper/paper.pdf) contains the proofs. The [verification map](lean/README.md) identifies the Lean 4 statements, their mathematical inputs and the remaining steps on paper. The [checks](checks/README.md) compare independent likelihood and character calculations on 4,096 small trees. They also test zero-likelihood outcomes, assignment sampling and the two capacity recursions.

The weighted complete-observation second-moment criterion is prior work. The capacity-based lower bounds here have a direct proof for the projected experiment. The converse from complete-observation success uses an external computer-assisted moment inequality. Its certificate has not been rerun here. See [sources and scope](SOURCES.md) and Table 2 of the paper.

This model concerns inference from dependent evidence with a shared source. It gives no empirical performance guarantee for an AI system. The question menu is limited to the two individual signs in the balanced protocol. Other local Boolean questions and unknown channels are outside the results.

**Version 1.0.0** · Independent preprint · No peer review or journal endorsement. OpenAI Codex assisted with the research, literature review, proof development, code, Lean verification, numerical checks and writing. The JMLR preprint style is used for typesetting.

[Licensing and attribution](LICENSE.md) · Original software and Lean sources under MIT · Original paper and documentation under CC BY 4.0
