# Tight Tangent Parabolas Imply 3-Convexity (Marinescu–Niculescu Problem 1)

Pure-kernel Lean 4 (`v4.36.0`) formalization resolving Problem 1 of D.-Ş. Marinescu and C. P. Niculescu (*Mathematical Inequalities & Applications* 26(4), 2023, `arXiv:2305.04353`) in the affirmative: any function continuous on an interval $I \subseteq \mathbb{R}$ and differentiable on $\operatorname{int}(I)$ that admits a tight tangent parabola at every point of $\operatorname{int}(I)$ has a convex derivative on $\operatorname{int}(I)$ and is $3$-convex on $I$ — without requiring $f'$ to be continuous.

- **Statement specification (46 lines, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Full mathematical writeup & proof details:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (3 modules under [`Marinescu2305ThreeConvex/`](Marinescu2305ThreeConvex/))

## Formal ↔ Informal Statement Bridge (`Challenge.lean`)

In [`Challenge.lean`](Challenge.lean):
- `Marinescu2305ThreeConvex.dividedDiff3 f x₀ x₁ x₂ x₃` formalizes the third divided difference $[x_0, x_1, x_2, x_3; f]$ recursively via first and second divided differences.
- `Marinescu2305ThreeConvex.HasTightTangentParabolas I f f'` formalizes the tight-tangent-parabola hypothesis: for every $a \in \operatorname{int}(I)$, there exists $c \in \mathbb{R}$ such that $P_a(x) = f(a) + f'(a)(x - a) + c(x - a)^2$ satisfies $f(x) \le P_a(x)$ for $x \in I \cap (-\infty, a]$ and $f(x) \ge P_a(x)$ for $x \in I \cap [a, \infty)$.

| Lean Declaration (`Challenge.lean`) | Informal Mathematical Statement |
| :--- | :--- |
| `Marinescu2305ThreeConvex.marinescu_2305_deriv_convex` | For any interval $I \subseteq \mathbb{R}$ (`I.OrdConnected`) and $f, f' : \mathbb{R} \to \mathbb{R}$ with `HasDerivAt f (f' a) a` and a tight tangent parabola at every $a \in \operatorname{int}(I)$, the derivative $f'$ is convex on $\operatorname{int}(I)$ (`ConvexOn ℝ (interior I) f'`). |
| `Marinescu2305ThreeConvex.marinescu_2305_tight_tangent_parabola_three_convex` | Under the same hypotheses together with `ContinuousOn f I`, $f$ is $3$-convex on all of $I$ (including any non-differentiable endpoints): $[x_0, x_1, x_2, x_3; f] \ge 0$ for all $x_0 < x_1 < x_2 < x_3$ in $I$. |

## Local Verification

No `sorry`, `native_decide`, `bv_decide`, or custom axioms appear in `Solution.lean` or `Marinescu2305ThreeConvex/*.lean` (`Challenge.lean` holds only the 2 intentional specification holes matched by `comparator.json`). All modules build on Lean `v4.36.0` with zero warnings, include non-vacuity ($f(x) = x^3$) and anti-tautology ($f(x) = -x^3$) checks in [`Marinescu2305ThreeConvex/Sanity.lean`](Marinescu2305ThreeConvex/Sanity.lean), and passed `lake comparator --config=comparator.json --paranoid` across **5 distinct Lean 4 kernels in 6 Linux `bwrap` checks** (`Lean paranoid`, `lean4lean` [`17,220` decls], `nanoda`, `con-leche --verified` [`17,219` decls], `con-ron --verified` [`17,219` decls], `Lean default`; cold wall `1m 20s`, peak cgroup RAM `2.21 GB`, consumer check `PASS`, axioms strictly `[propext, Quot.sound, Classical.choice]`).

## Module Map

| File | Lines | Role |
| :--- | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 46 | Standalone statement surface (`2` definitions, `2` theorems, zero local imports) |
| [`Marinescu2305ThreeConvex/Defs.lean`](Marinescu2305ThreeConvex/Defs.lean) | 24 | Definitions of `dividedDiff3` and `HasTightTangentParabolas` |
| [`Marinescu2305ThreeConvex/Proof.lean`](Marinescu2305ThreeConvex/Proof.lean) | 387 | Midpoint slope inequality, USC of $f'$, leftmost-maximizer MVT convexity of $f'$, and Newton-cubic Rolle 3-convexity |
| [`Marinescu2305ThreeConvex/Sanity.lean`](Marinescu2305ThreeConvex/Sanity.lean) | 120 | Non-vacuity ($x^3$ on $[0, 1]$) and anti-tautology (`target_not_trivial` via $-x^3$) |
| [`Solution.lean`](Solution.lean) | 31 | Thin public export matching `Challenge.lean` |

## Provenance & Related Work

- **Original open problem:** Dan-Ştefan Marinescu and Constantin P. Niculescu, *Old and new on the 3-convex functions*, `arXiv:2305.04353`, *Mathematical Inequalities & Applications* 26(4), pp. 911–933 (2023), DOI `10.7153/mia-2023-26-56`, Problem 1.
- **Prior literature distinguished:** M. Bessenyei and Zs. Páles, *Characterizations of convexity via Hadamard's inequality*, *Math. Inequal. Appl.* 9(1), pp. 53–62 (2006), `doi:10.7153/mia-09-06`, Theorem A, shows that the midpoint Hermite–Hadamard inequality characterizes convexity for **continuous** functions (hence settling Problem 1 under the extra hypothesis $f \in C^1(\operatorname{int} I)$). A. Olbryś, *On a problem of T. Szostok concerning the Hermite–Hadamard inequalities*, *J. Math. Anal. Appl.* 475(1), pp. 41–50 (2019), `doi:10.1016/j.jmaa.2019.01.051`, removes continuity but requires both lower and upper Hermite–Hadamard inequalities.
- **Original contribution & scope:** Closes the non-$C^1$ gap in Problem 1 directly from differentiability on $\operatorname{int}(I)$ alone: symmetric difference quotients establish upper semicontinuity of $f'$, and applying the Mean Value Theorem at the leftmost maximizer $x_0 = \inf \operatorname{argmax}_{[u,v]} (f' - Q')$ proves convexity of $f'$ on $\operatorname{int}(I)$ without assuming continuity of $f'$ or any upper Hermite–Hadamard bound. Formalized end-to-end in pure-kernel Lean 4 (`v4.36.0`).
- **AI disclosure:** Proof discovery, symbolic testing, and Lean 4 formalization were carried out by Lance Skarada with assistance from Google Antigravity / Gemini; both theorems are machine-checked directly from [`Challenge.lean`](Challenge.lean).
