# Sharp Degree Thresholds for the Recht–Ré Noncommutative AM-GM Conjecture

Pure-kernel Lean 4 (`v4.36.0`) formalization pinning down the exact small-degree validity thresholds of the Recht–Ré (COLT 2012) noncommutative arithmetic–geometric mean (AM-GM) inequality over arbitrary-dimension real symmetric and complex Hermitian positive semidefinite matrices (`[RCLike 𝕜]`).

- **Start here (79 lines, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Full mathematical writeup & explicit counterexample matrices:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (6 modules under [`RechtReAMGM/`](RechtReAMGM/))

![Small-degree phase diagram for the Recht-Re noncommutative AM-GM conjecture](assets/fig1_phase_diagram_x.png)

## Main Theorems (Checked from `Challenge.lean`)

Let $d, n, m \ge 1$ ($m \le n$), $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$, and let $A_1, \dots, A_n \in \mathbb{k}^{d \times d}$ be PSD matrices with $\sum_{i=1}^n A_i \preceq n I_d$. Define
$$W_{n,m}(A) := \sum_{\sigma : \mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,n} \prod_{k=0}^{m-1} A_{\sigma(k)}, \qquad S_{n,m}(A) := \frac{(n-m)!}{n!} W_{n,m}(A).$$
In [`Challenge.lean`](Challenge.lean), `RechtReAMGM.distinctWordSum m A` formalizes $W_{n,m}(A)$, and `RechtReAMGM.qForm M v` formalizes $\operatorname{Re}(v^{\mathsf{H}} M v)$ (reducing to $v^\top M v$ over $\mathbb{R}$), so $\pm \frac{n!}{(n-m)!} \mathrm{qForm}\,1\,v$ encodes $\pm I_d \preceq S_{n,m}(A) \preceq I_d$ without division.

| # | Lean Declaration | Scope | Result |
| :--- | :--- | :--- | :--- |
| **1** | `RechtReAMGM.recht_re_deg4_all_n` | $m = 4$, **all $n \ge 4$**, $\mathbb{R}$ & $\mathbb{C}$, all $d$ | $-I_d \preceq S_{n,4}(A) \preceq I_d$ — closes $n \in \{4,5,6,7\}$ below Zhong (2026); $n^*(4) = 4$ |
| **2a** | `RechtReAMGM.recht_re_deg5_all_n_ge_6` | $m = 5$, **all $n \ge 6$**, $\mathbb{R}$ & $\mathbb{C}$, all $d$ | $-I_d \preceq S_{n,5}(A) \preceq I_d$ — slashes Zhong's $n \ge 18$ threshold down to $6$ |
| **2b** | `RechtReAMGM.recht_re_deg5_all_n_upper` | $m = 5$, **all $n \ge 5$**, $\mathbb{R}$ & $\mathbb{C}$, all $d$ | $S_{n,5}(A) \preceq I_d$ — covers $(5,5)$ on the upper side; exact $n^*_+(5) = 5$ |
| **2c** | `RechtReAMGM.recht_re_deg5_n5_counterexample` | $(5, 5)$, $3 \times 3$ real symmetric | $-S_{5,5} \npreceq I_3$ (ratio `1.02269466 > 1`) — pins down exact $n^*(5) = 6$ |
| **3a** | `RechtReAMGM.recht_re_deg6_n7_counterexample` | $(7, 6)$, $6 \times 6$ real symmetric | $-S_{7,6} \npreceq I_6$ (ratio `1.04443131 > 1`) — proves $n^*(6) \ge 8$ |
| **3b** | `RechtReAMGM.recht_re_deg6_n6_upper_counterexample` | $(6, 6)$, $6 \times 6$ real symmetric | $S_{6,6} \npreceq I_6$ (ratio `1.02071097 > 1`) — proves $m = 6$ is the exact first upper-side failure |

**Still open:** Exact $n^*(6) \in [8, 18]$ and $n^*_+(6) \in [7, 18]$ (exploratory PyTorch search at $(8, 6)$ maxed out at `0.961587 < 1`, suggesting $n^*(6) \in \{8, 9\}$).

## Verification

![5-kernel (6-check) pure-kernel Lean 4 verification summary](assets/fig2_verification_card_x.png)

No `sorry`, `native_decide`, `bv_decide`, or custom axioms appear in `Solution.lean` or `RechtReAMGM/*.lean` (`Challenge.lean` holds only the 6 intentional specification proof holes matched by `comparator.json`). All six proof modules build with zero warnings and pass `lake comparator --config=comparator.json --paranoid` across 5 distinct Lean 4 kernels in 6 checks inside Linux `bwrap` (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, `Lean default`), using strictly `[propext, Quot.sound, Classical.choice]`.

```bash
# Build all targets locally (Lean v4.36.0)
lake build

# Verify Challenge <-> Solution equivalence across independent kernels (Linux bwrap / Docker)
lake comparator --config=comparator.json --paranoid
```

## Module Map

| File | Lines | Role |
| :--- | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 79 | Standalone statement surface (6 theorems, 2 definitions, zero local imports) |
| [`RechtReAMGM/Part1_WordAlgebra.lean`](RechtReAMGM/Part1_WordAlgebra.lean) | 2,026 | Pure-kernel `NP := Nat × Nat` ring, congruence DD reflection, free-index peeling, noncommutative inclusion-exclusion |
| [`RechtReAMGM/Part1B_WedderburnExpand.lean`](RechtReAMGM/Part1B_WedderburnExpand.lean) | 4,211 | 51-word canonicalizer, 97 sparse symmetric basis vectors, master degree-4 & degree-5 bounds |
| [`RechtReAMGM/Part2_Deg4Cert.lean`](RechtReAMGM/Part2_Deg4Cert.lean) | 1,658 | Degree-4 all-$n \ge 4$ certificates (`48` DD pieces) |
| [`RechtReAMGM/Part3_Deg5Cert.lean`](RechtReAMGM/Part3_Deg5Cert.lean) | 1,595 | Degree-5 all-$n \ge 5$ upper (`22` pieces) and all-$n \ge 6$ lower (`22` pieces) certificates |
| [`RechtReAMGM/Part4_Counterexamples.lean`](RechtReAMGM/Part4_Counterexamples.lean) | 1,450 | Exact rational counterexamples at $(5,5)$ lower, $(7,6)$ lower, and $(6,6)$ upper |
| [`Solution.lean`](Solution.lean) | 3 | Thin public export root |

## Credits & Related Work

- B. Recht and C. Ré, *Toward a Noncommutative Arithmetic-Geometric Mean Inequality*, COLT 2012 (PMLR 23:11.1–11.24).
- A. Israel, F. Krahmer, and R. Ward, *Linear Algebra Appl.* 488 (2016), 1–12; T. Zhang, *Electron. J. Linear Algebra* 34 (2018), 283–287.
- Z. Lai and L.-H. Lim, *Recht–Ré Noncommutative Arithmetic-Geometric Mean Conjecture is False*, ICML 2020 (`arXiv:2006.01510`).
- C. M. De Sa, *Random Reshuffling is Not Always Better*, NeurIPS 2020.
- Y. Zhong, *When the noncommutative AM-GM inequality holds*, `arXiv:2610.04874` (Oct 2026).
- Prior Palomar Registry entries: `PALOMAR-2026-10-17-000006` / `2026-12-08-000077` (standalone $(5,5)$ counterexamples) and `PALOMAR-2026-11-19-000002` / `2026-11-21-000005` (Lean formalization of Zhong's quadratic bound over $\mathbb{R}$).
