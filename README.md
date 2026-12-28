# Disproof of Hyers–Ulam Stability for $\delta$-$\omega$-$m$-Star-Convex Functions (Lăchescu–Rovența Problem 1)

Two counterexample families in every positive dimension, with quadratic and linear moduli. [An earlier refutation](https://github.com/the-omega-institute/trureturing/issues/24616) uses a square-root modulus.

[ElonSG’s Trureturing issue 24616](https://github.com/the-omega-institute/trureturing/issues/24616) records an earlier refutation using the square-root modulus on a segment with $m$ approaching one. The issue gives an argument and a plan for formalization. Its existence is evidence of a prior mathematical claim. The present Lean witnesses use different moduli. [DeepMind’s question formalization](https://github.com/google-deepmind/formal-papers-2022/blob/f1da17ed750fed9c44eb42691a62e7c37c955608/arxiv/2207.08058/Papers/arxiv_2207_08058/FurtherResults.lean) fixes the parameters before quantifying over the error constant. It records a different quantifier order. The quadratic family includes the zero-modulus case, related to the constant-function obstruction of [Matkowski and Wróbel](https://doi.org/10.1016/j.jmaa.2017.02.041). The linear witness gives nonexistence at fixed $m=1$. A constant depending only on dimension must cover even the restricted class used here, with $0\in C$, nonnegative modulus and $\omega(0)=0$. These are sufficient choices for the counterexamples.

- **Statement specification (51 lines, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Full mathematical writeup & proof details:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (3 modules under [`Lachescu2207StarConvex/`](Lachescu2207StarConvex/))

## Formal ↔ Informal Statement Bridge (`Challenge.lean`)

In [`Challenge.lean`](Challenge.lean), `Lachescu2207StarConvex.IsDeltaOmegaMStarConvex C m δ ω Φ` formalizes $\delta$-$\omega$-$m$-star-convexity of $\Phi : \mathbb{R}^N \to \mathbb{R}$ on a convex subset $C \subseteq \mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`):
$$\forall x, y \in C,\; \forall \lambda \in (0, 1),\quad \Phi\bigl((1 - \lambda) x + (\lambda m) y\bigr) \le (1 - \lambda)\Phi(x) + m\lambda \Phi(y) - m\lambda(1 - \lambda)\omega(\|x - y\|_2) + \delta,$$
with $\delta = 0$ giving exact $\omega$-$m$-star-convexity.

| Lean Declaration (`Challenge.lean`) | Informal Mathematical Statement |
| :--- | :--- |
| `Lachescu2207StarConvex.lachescu_2207_problem1_disproof` | For every dimension $N \ge 1$, there is **no** positive constant $k > 0$ depending only on $N$ such that every $\delta$-$\omega$-$m$-star-convex function $\Phi$ on a convex set $C \subseteq \mathbb{R}^N$ with $0 \in C$ ($m \in (0, 1]$, $\omega \ge 0$, $\omega(0) = 0$, $\delta > 0$) admits an $\omega$-$m$-star-convex approximation $\Psi$ with $\sup_{x \in C} |\Phi(x) - \Psi(x)| \le k\delta$. |
| `Lachescu2207StarConvex.lachescu_2207_counterexample_m_obstruction` | **Counterexample family 1 ($m \to 1^-$ obstruction):** For every $N \ge 1$, every convex $C \subseteq \mathbb{R}^N$ with $0 \in C$, every $c \ge 0$, $\delta > 0$, and $k > 0$, choosing $K = \max(2, \lfloor k \rfloor + 1)$, $m = (K - 1)/K \in (0, 1)$, $\omega(t) = c t^2$, and $\Phi(x) = c\|x\|_2^2 + \delta/(1 - m)$ yields a $\delta$-$\omega$-$m$-star-convex function (while $\Psi_0(x) = c\|x\|_2^2$ is $\omega$-$m$-star-convex, so the class is nonempty), yet every $\omega$-$m$-star-convex $\Psi$ satisfies $\Psi(0) \le 0$ and hence $|\Phi(0) - \Psi(0)| \ge \delta/(1 - m) = K\delta > k\delta$. |
| `Lachescu2207StarConvex.lachescu_2207_counterexample_linear_modulus` | **Counterexample family 2 ($m = 1$ linear-modulus nonexistence):** For every $N \ge 1$, on the closed unit ball $C = \{x \in \mathbb{R}^N : \|x\|_2 \le 1\}$ with $m = 1$, $\omega(t) = t$, and $\delta = 1/2$, the zero function $\Phi \equiv 0$ is $(1/2)$-$\omega$-$1$-star-convex, yet **no** $\omega$-$1$-star-convex function $\Psi : C \to \mathbb{R}$ exists at all (refuting Problem 1 even if $k$ could depend on $N, m, \omega, C$ or $\Phi - \Psi$ were unbounded). |

## Local Verification

The verification results in this section refer to the [earlier public snapshot](https://github.com/lskarada/math-proofs/tree/4a53e66212feefc057ff83d08800131592354c10/results/lachescu_2207_star_convex_hyers_ulam). Check the current files before relying on them.

No `sorry`, `native_decide`, `bv_decide`, or custom axioms appear in `Solution.lean` or `Lachescu2207StarConvex/*.lean` (`Challenge.lean` holds only the 3 intentional specification holes matched by `comparator.json`). All modules build on Lean `v4.36.0` with zero warnings, include non-vacuity and anti-tautology checks in [`Lachescu2207StarConvex/Sanity.lean`](Lachescu2207StarConvex/Sanity.lean), and passed `lake comparator --config=comparator.json --paranoid` across **5 distinct Lean 4 kernels in 6 Linux `bwrap` checks** (`Lean paranoid`, `lean4lean` [`17,982` decls], `nanoda`, `con-leche --verified` [`17,981` decls], `con-ron --verified` [`17,981` decls], `Lean default`; cold wall `1m 33s`, peak cgroup RAM `2.53 GB`, consumer check `PASS`, axioms strictly `[propext, Quot.sound, Classical.choice]`).

## Module Map

| File | Lines | Role |
| :--- | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 51 | Standalone statement surface (`1` definition, `3` theorems, zero local imports) |
| [`Lachescu2207StarConvex/Defs.lean`](Lachescu2207StarConvex/Defs.lean) | 18 | Definition of `IsDeltaOmegaMStarConvex` |
| [`Lachescu2207StarConvex/Proof.lean`](Lachescu2207StarConvex/Proof.lean) | 297 | Proofs of Counterexample 1, Counterexample 2 (4$n$-grid telescoping), and `lachescu_2207_problem1_disproof` |
| [`Lachescu2207StarConvex/Sanity.lean`](Lachescu2207StarConvex/Sanity.lean) | 75 | Non-vacuity (`Ψ₀(x) = c‖x‖²`), known positive case (`m = 1, ω = 0`), and `target_not_trivial` |
| [`Solution.lean`](Solution.lean) | 42 | Thin public export matching `Challenge.lean` |

## Provenance & Related Work

- **Original open problem:** Geanina Maria Lăchescu and Ionel Rovența, *The Hardy–Littlewood–Pólya inequality of majorization in the context of $\omega$-$m$-star-convex functions*, `arXiv:2207.08058`, *Aequationes Mathematicae* 97(3), pp. 523–535 (2023), DOI `10.1007/s00010-023-00942-5`, Section 5, Problem 1.
- Evaluating at the origin gives the classical $m$-convex sign constraint. The linear-modulus witness is related to the bound in [Zălinescu, Definition 2.2 and (2.7)](https://doi.org/10.1016/0022-247X(83)90112-9), which credits Vladimirov, Nesterov and Chekanov. Here a discrete telescoping proof uses no regularity hypothesis.
- **Formal scope.** The constant must work uniformly over the modulus and $m$. The Lean statement restricts to convex sets containing zero. This ensures the interpolation stays in the domain.
- **AI disclosure:** Problem triage, symbolic checking, and Lean 4 proof engineering were carried out by Lance Skarada with assistance from Google Antigravity / Gemini. Comparator checks the proofs exported by [`Solution.lean`](Solution.lean) against the statements in [`Challenge.lean`](Challenge.lean).
