# Data Selection for Mean Estimation (COLT 2025 Question 1)

Pure-kernel Lean 4 (`v4.36.0`) formalizations resolving four major regimes of **Question 1** from Hanneke, Moran, Shlimovich, and Yehudayoff (*"Open Problem: Data Selection for Regression Tasks"*, COLT 2025, PMLR 291:6225–6229 / `arXiv:2504.14572`).

- **Start here (4 standalone specification files, zero local imports):**
  - [`PS1_COLT25_MeanSelection_Challenge.lean`](MathStudio/Specs/PS1_COLT25_MeanSelection_Challenge.lean) *(62 lines — complete $n = 2$ column + $d=4, n=3$ counterexample)*
  - [`PS1B_PhaseTransition_Challenge.lean`](MathStudio/Specs/PS1B_PhaseTransition_Challenge.lean) *(61 lines — all-$n$ $d \le 3$ theorem + universal $d \ge 4$ breakdown)*
  - [`PS1D_ColumnN3_Exact_Challenge.lean`](MathStudio/Specs/PS1D_ColumnN3_Exact_Challenge.lean) *(93 lines — complete exact $n = 3$ column, including irrational constants at $d = 4, 5$)*
  - [`PS1C_LargeD_Simplex_Challenge.lean`](MathStudio/Specs/PS1C_LargeD_Simplex_Challenge.lean) *(50 lines — universal large-$d$ regular-$d$-simplex theorem for $d \ge 400 n^4$)*
- **Full mathematical writeup & proof overview:** [`PROOF.md`](PROOF.md)
- **Proof root & library:** [`MathStudio/Solutions.lean`](MathStudio/Solutions.lean) and [`MathStudio/Lib/SupportReduction.lean`](MathStudio/Lib/SupportReduction.lean)

## Main Theorems

For any nonempty finite multiset $D = (x_1, \dots, x_N) \subset \mathbb{R}^d$, define the mean squared loss $L_D(h) = \frac{1}{N}\sum_{k=1}^N \|x_k - h\|_2^2$, its optimum $L_D^\star = L_D(\bar x)$, and the worst-case optimal $n$-point selection ratio (with repetition):
$$F(d, n) := \sup_{\substack{D \subset \mathbb{R}^d \\ 1 \le |D| < \infty,\; L_D^\star > 0}} \frac{\min_{z_1, \dots, z_n \in D} L_D\!\left(\frac{1}{n}\sum_{t=1}^n z_t\right)}{L_D^\star}.$$

| Regime of $(d, n)$ | Exact Result for $F(d, n)$ | Specification (`Challenge.lean`) | Declarations |
| :--- | :--- | :--- | :--- |
| **$n = 2$, all $d \ge 1$** | $\max\!\left(\dfrac{4}{3},\; \dfrac{3d - 1}{2d}\right)$ | [`PS1_COLT25_MeanSelection_Challenge.lean`](MathStudio/Specs/PS1_COLT25_MeanSelection_Challenge.lean) | `mean_selection_n2_upper`, `mean_selection_n2_lower`, `mean_selection_d4_n3_lower` |
| **$d \le 3$, all $n \ge 2$** | $\dfrac{2n}{2n - 1}$ | [`PS1B_PhaseTransition_Challenge.lean`](MathStudio/Specs/PS1B_PhaseTransition_Challenge.lean) | `mean_selection_d3_upper`, `mean_selection_lower` |
| **$d \ge 4$, all $n \ge 2$** *(phase transition)* | $F(d, n) > \dfrac{2n}{2n - 1}$ *(strict quantitative breakdown)* | [`PS1B_PhaseTransition_Challenge.lean`](MathStudio/Specs/PS1B_PhaseTransition_Challenge.lean) | `mean_selection_d4_breakdown` |
| **$n = 3$, $d = 4$** | $\dfrac{47 - \sqrt{13}}{36} \approx 1.20540135$ *(irrational)* | [`PS1D_ColumnN3_Exact_Challenge.lean`](MathStudio/Specs/PS1D_ColumnN3_Exact_Challenge.lean) | `mean_selection_d4_n3_upper`, `mean_selection_d4_n3_lower` |
| **$n = 3$, $d = 5$** | $\dfrac{61 - 2\sqrt{10}}{45} \approx 1.21500988$ *(irrational)* | [`PS1D_ColumnN3_Exact_Challenge.lean`](MathStudio/Specs/PS1D_ColumnN3_Exact_Challenge.lean) | `mean_selection_d5_n3_upper`, `mean_selection_d5_n3_lower` |
| **$n = 3$, all $d \ge 6$** | $\dfrac{4d - 2}{3d} = 1 + \dfrac{d - 2}{3d}$ | [`PS1D_ColumnN3_Exact_Challenge.lean`](MathStudio/Specs/PS1D_ColumnN3_Exact_Challenge.lean) | `mean_selection_dge6_n3_upper`, `mean_selection_dge6_n3_lower` |
| **All $n \ge 2$, $d \ge 400 n^4$** | $1 + \dfrac{d + 1 - n}{d n}$ *(regular $d$-simplex)* | [`PS1C_LargeD_Simplex_Challenge.lean`](MathStudio/Specs/PS1C_LargeD_Simplex_Challenge.lean) | `mean_selection_largeD_upper`, `mean_selection_regSimplex_lower` |

**Still open:** The intermediate finite-dimension regime $n \ge 4$, $4 \le d < 400 n^4$.

## Verification

No `sorry`, `native_decide`, `bv_decide`, or custom axioms appear anywhere in `MathStudio/Lib/` or `MathStudio/Solutions/`. All four milestones pass `lake comparator --paranoid` against their manifests in [`comparators/`](comparators/) across 5 distinct Lean 4 kernel implementations in 6 checks (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`) using only `[propext, Quot.sound, Classical.choice]`.

```bash
# Build all targets locally (Lean v4.36.0)
lake build

# Verify each Challenge <-> Solution pair (Linux bwrap / Docker)
lake comparator --config=comparators/PS1_COLT25_MeanSelection_comparator.json --paranoid
lake comparator --config=comparators/PS1B_PhaseTransition_comparator.json --paranoid
lake comparator --config=comparators/PS1C_LargeD_Simplex_comparator.json --paranoid
lake comparator --config=comparators/PS1D_ColumnN3_Exact_comparator.json --paranoid
```

## Credits & Related Work

- S. Hanneke, S. Moran, A. Shlimovich, and A. Yehudayoff, *"Open Problem: Data Selection for Regression Tasks"*, COLT 2025, PMLR 291:6225–6229 (`arXiv:2504.14572`) — posed Question 1, resolved $d = 1$ ($F(1, n) = \frac{2n}{2n-1}$), and proved the general upper bound $F(d, n) \le 1 + \frac{1}{n}$.
- S. Petkov (`hexagon:2611.00511v1`, Nov 2026) — resolved the planar row $d = 2$ ($F(2, n) = \frac{2n}{2n-1}$ for all $n \ge 2$).
