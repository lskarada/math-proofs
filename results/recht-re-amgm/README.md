# Sharp Degree Thresholds for the Recht–Ré Noncommutative AM-GM Conjecture

The [Lean statement of the sine bound](https://github.com/lowrank/noncommutative-amgm-lean/blob/26ecfa508fd375e3d8fae87a4526d0be5efd8b3f/Challenge.lean), `AMGMSubmission.sine_bounds`, includes the real case at degree four and seven matrices under its size and sine conditions. This comparison concerns the statement only.

[Eriksson’s related paper, Theorems 1.1–1.4](https://airr.science/papers/ARR-2026-19FR723G7D8K9VWA/) also addresses degrees four and five. [A separate version](https://airr.science/papers/ARR-2026-45YXX5MHPT9RQB27/) was withdrawn in its favor. In the specification comment on Theorem 3b, “First Upper Failure” refers to the order of the product lengths compared here. It makes no claim about who obtained the example or when.

Degree-four and degree-five bounds with [overlapping earlier work](https://github.com/ipitchford/exact-low-length-recht-re-inequalities). The degree-six witnesses concern the upper side for six matrices and the lower side for seven.

Use $(n,m)$ for the number of matrices and the product length. The [anonymous exact-certificate package](https://github.com/ipitchford/exact-low-length-recht-re-inequalities#main-mathematical-results) reports both degree-four bounds for $n\ge4$, the degree-five upper bound for $n\ge5$ and the lower bound for $n\ge6$ with failure at five. Its normalization divides the ordered sum by the falling factorial. The [updated package](https://zenodo.org/records/22037371) also reports these overlapping bounds. Eriksson's [degree-four and five working paper](https://airr.science/papers/ARR-2026-5YG0TT1H3V9EP97Z/) reports related results and supporting Lean work. His [degree-six follow-up, Theorem 1 on the landing page and Theorem 1.1(a) in the PDF](https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/versions/v1/) claims a two-sided threshold of eight and lower failures at six and seven. Its seven-matrix example uses dimension seven. This project gives a dimension-six lower witness at $(7,6)$ and an **upper** failure at $(6,6)$. The latter has the opposite sign from a lower failure. These references describe claims, without certifying their proofs or establishing priority.

[JD Jones’s signed diagonal example](https://github.com/JD-Jones-ASES/rr-exact/blob/141bddb9f263aa99c0c6a8be4af469389d2afca2/RRExact/Canonical.lean) also gives a real dimension-three lower failure at $(5,5)$. In `RRExact.real_counterexample`, scaling each matrix by $1/20$ takes the sum from $100I$ to $5I$. The normalized average has entry $-3305280/20^5=-10329/10000$ in coordinate zero. That sign gives the lower violation. [Zhong’s sine criterion](https://arxiv.org/abs/2610.04874) already covers degree four at $n=7$, since $7\sin^2(\pi/8)>1$.

Eriksson’s [separate octahedral construction](https://github.com/lluiseriksson/recht-re-upper-threshold-m6-bargmann-galois-fourier) also gives an **upper** violation for six matrices at length six. Its complex dimension-three witness has ratio $81/80$ and realifies to dimension six. Our real dimension-six example has a different ratio. [Bailian He, Theorems 1.2–1.4, Table 2 and §11](https://zenodo.org/records/25621995) reports the overlapping degree-four and degree-five results, degree-six lower failures at six and seven, upper failure at six, and supporting Lean work. His stated lower failure at seven applies in dimensions at least seven. Our witness for that sign uses dimension six. This comparison concerns the stated results, without an independent rebuild of those sources.

[Dominic de Vries, Theorem 2 and Corollary 3](https://github.com/Horizonfocus/recht-re-m4/blob/4982457e69fa06d47fd0da4cc7278977f7316b86/paper/recht-re-m4.pdf) gives exact degree-four certificates at $n=4,5,6,7$ with sharper lower constants. The real result for all $n\ge4$ follows with [Zhong, Theorem 1.2](https://arxiv.org/pdf/2610.04874v1#page=3) for $n\ge8$. [Eriksson’s Theorem 1.1](https://airr.science/papers/ARR-2026-00KMYD0W1K9MWAVD/) gives both signs under the sufficient condition $n\ge\csc^2(\pi/(2m))$, including $(n,m)=(7,4)$ and $(11,5)$.

[Eren Ercan, Theorem 1.4(ii) and §7](https://hexagonmath.org/pdf/2612.08401v1) gives real lower violations in dimension $n$, including $(n,m)=(5,5),(6,6),(7,6)$. At $(7,6)$ that construction uses dimension seven. The present lower witness uses six. At $(6,6)$ our witness violates the upper bound. In [Eriksson’s octahedral Lean source](https://github.com/lluiseriksson/recht-re-upper-threshold-m6-bargmann-galois-fourier/blob/a1158dd9f8f29f12bc820f164b0fc48e5445b8b8/lean/RechtReUpperThreshold.lean), `real_oct_witness_complete` checks integer matrix properties and `oct_dp_bridge_and_exact_720` checks the ordered sum over 720 tuples. Those checks are ingredients of the real upper counterexample. Our declaration quantifies over real matrices and a real vector.

The [HABAI182 Lean project](https://github.com/HABAI182/recht-re-m4/tree/36cd145e87dd2099d10a62d882464832fb299ac5/AutoMath) includes `target_proof` declarations for `RechtRe4`, `RechtRe5`, `RechtRe5Upper` and `RechtRe6`. For positive dimensions these concern complex matrices. Under the sum bound here, the mean is a positive contraction. Reversing each word shows that the distinct-word average is Hermitian, so the operator norm bounds give both signs. The degree-five upper result at five matrices supplies the remaining upper endpoint. At length six the project gives upper failure at six matrices for complex dimension at least three and lower failure at seven for complex dimension at least seven. The latter statement leaves open the real dimension-six witness checked here. We inspected the source without independently rebuilding it.

- **Start here (80 lines, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Full mathematical writeup & explicit counterexample matrices:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (5 modules under [`RechtReAMGM/`](RechtReAMGM/))

The table below records the coverage of this package.

## Main theorems stated in `Challenge.lean`

Let $d, n, m \ge 1$ ($m \le n$), $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$, and let $A_1, \dots, A_n \in \mathbb{k}^{d \times d}$ be PSD matrices with $\sum_{i=1}^n A_i \preceq n I_d$. Define
$$W_{n,m}(A) := \sum_{\sigma : \mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,n} \prod_{k=0}^{m-1} A_{\sigma(k)}, \qquad S_{n,m}(A) := \frac{(n-m)!}{n!} W_{n,m}(A).$$
In [`Challenge.lean`](Challenge.lean), `RechtReAMGM.distinctWordSum m A` formalizes $W_{n,m}(A)$, and `RechtReAMGM.qForm M v` formalizes $\operatorname{Re}(v^{\mathsf{H}} M v)$ (reducing to $v^\top M v$ over $\mathbb{R}$), so $\pm \frac{n!}{(n-m)!} \mathrm{qForm}\,1\,v$ encodes $-I_d \preceq S_{n,m}(A) \preceq I_d$ without division.

The counterexample declarations assert strict violations. The decimal ratios below describe the particular witnesses used in the proofs.

| # | Lean Declaration | Scope | Result |
| :--- | :--- | :--- | :--- |
| **1** | `RechtReAMGM.recht_re_deg4_all_n` | $m = 4$, **all $n \ge 4$**, $\mathbb{R}$ & $\mathbb{C}$, all $d$ | $-I_d \preceq S_{n,4}(A) \preceq I_d$ — $n^*(4) = 4$ |
| **2a** | `RechtReAMGM.recht_re_deg5_all_n_ge_6` | $m = 5$, **all $n \ge 6$**, $\mathbb{R}$ & $\mathbb{C}$, all $d$ | $-I_d \preceq S_{n,5}(A) \preceq I_d$ |
| **2b** | `RechtReAMGM.recht_re_deg5_all_n_upper` | $m = 5$, **all $n \ge 5$**, $\mathbb{R}$ & $\mathbb{C}$, all $d$ | $S_{n,5}(A) \preceq I_d$ — covers $(5,5)$ on the upper side; exact $n^*_+(5) = 5$ |
| **2c** | `RechtReAMGM.recht_re_deg5_n5_counterexample` | $(5, 5)$, $3 \times 3$ real symmetric | $-S_{5,5} \npreceq I_3$ (ratio `1.02269466 > 1`) — pins down exact $n^*(5) = 6$ |
| **3a** | `RechtReAMGM.recht_re_deg6_n7_counterexample` | $(7, 6)$, $6 \times 6$ real symmetric | $-S_{7,6} \npreceq I_6$ (ratio `1.04443131 > 1`) — proves $n^*(6) \ge 8$ |
| **3b** | `RechtReAMGM.recht_re_deg6_n6_upper_counterexample` | $(6, 6)$, $6 \times 6$ real symmetric | $S_{6,6} \npreceq I_6$ (ratio `1.02071097 > 1`) — upper failure at degree six |

The six Lean statements do not settle the full degree-six threshold. The related working papers and the signs of the witnesses are discussed above.

## Verification

The verification results in this section refer to the [earlier public snapshot](https://github.com/lskarada/math-proofs/tree/4a53e66212feefc057ff83d08800131592354c10/results/recht-re-amgm). Check the current files before relying on them.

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
| [`Challenge.lean`](Challenge.lean) | 80 | Standalone statement surface (6 theorems, 2 definitions, zero local imports) |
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
