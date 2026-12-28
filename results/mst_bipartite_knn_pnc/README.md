# All-$n$ Pairwise Negative Correlation for the Random Minimum Spanning Tree of $K_{n,n}$

This is a partial Lean formalization of strict pairwise negative correlation for the random minimum spanning tree of $K_{n,n}$ with i.i.d. atomless weights. The paper treats all $n\ge 2$. The proof in Lean works in the finite coalescent model. It covers all adjacent pairs and disjoint pairs for $n=2$ and $n\ge 17$. The bridge from Kruskal’s process, the random graph conditioning, the $K_{2,n}$ sampling law and the disjoint cases $3\le n\le 16$ are outside Lean. The [writeup](PROOF.md) includes the integer interval verifier for the finite cases.

[Gupta, Problem 7.4](https://arxiv.org/pdf/2608.06816v1#page=18) asks several questions. This project addresses the balanced complete bipartite case of its opening question. [Tang and Zhang, Remark 1.2](https://arxiv.org/pdf/2605.01444v2#page=2) give the large-$n$ result for disjoint edges. [Scott Schubr, edition 4, §§9–10](https://research.luminaryoddities.org/LO-2026-0136/v/4) already states the all-$n$ balanced result in Theorem 9.1. Proposition 9.2 gives the balanced degree identity, Lemma 9.4 gives the same colour comparison and Theorem 10.1(1) gives the $K_{2,n}$ covariances. Schubr credits the conditioning method of [van Hintum and Lammers](https://doi.org/10.1016/j.ejc.2018.10.002) in §9.3. In [edition 6, Proposition 10.4](https://research.luminaryoddities.org/LO-2026-0136/v/6), Schubr gives the row and column degree moments for $K_{m,n}$. Multiplying those formulas by $m^2$ and $n^2$, respectively, and adding them gives the rectangular skewed-imbalance identity used here. The large-$n$ disjoint argument uses a rational potential. No priority claim is made.

This revision documents [Lance Skarada’s existing Lean development](https://github.com/lskarada/math-proofs/tree/4a53e66212feefc057ff83d08800131592354c10/results/mst_bipartite_knn_pnc).

- **Statement specification (333 lines, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Full mathematical writeup & proof details:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (3 modules under [`BipartiteMstPnc/`](BipartiteMstPnc/))

## Formal ↔ Informal Statement Bridge (`Challenge.lean`)

### Definitions (`BipartiteMST.*`)
- **Cross-multiplicative coalescent states:** `BipState` (with projections `BipState.k`, `BipState.a`, `BipState.b` encoding a bipartite-valid partition of $K_{m,n}$ into $k \ge 1$ components), `s` ($s_i = a_i + b_i$), `d` ($d_i = a_i - b_i$), `wNat` / `w` (cross-edge count $w_{ij} = a_i b_j + b_i a_j$), `pairs` (ordered pairs $i < j$), `Z` (total cross-edges $\sum_{i < j} w_{ij}$), `initState` (isolated vertices), `skipIdx`, `mergeVec`, `mergeState` (merging components $i < j$).
- **Finite-horizon Markov chain expectations:** `stepExpect`, `coalescentExpectAux`, `coalescentExpect`, one-step increments `expectedDeltaPhiL`, `expectedDeltaPhiR`, `expectedDeltaPhi`, total expectations `expectedPhiL`, `expectedPhiR`, `expectedPhi`, `expectedLength`, `skewedImbRate`, `expectedSkewedImb`, balanced functionals `W` ($\sum d_i^2$), `expectedBalImb`, and edge-pair probabilities `p0` ($(m+n-1)/(mn)$), `pAdj`, `pDisj`.
- **$K_{2,n}$ and percolation models:** `OmegaK2n` ($\mathrm{Fin}\,n \times (\mathrm{Fin}\,n \to \mathrm{Bool})$), `inK2nMST`, `probK2n`, non-bridging factor `pi` ($q^a + q^b - q^{a+b}$), component-sum kernel `percSum`, and isolated-vertex count `N1`.

### Main Theorems (`Challenge.lean`)

| Lean Declaration (`Challenge.lean`) | Informal Mathematical Statement |
| :--- | :--- |
| `BipartiteMST.theorem1` | **Theorem 1 (Finite-$(m, n)$ Skewed-Imbalance Master Identity):** For all $m, n \ge 2$, $m^2 \mathbb{E}[\Phi_L] + n^2 \mathbb{E}[\Phi_R] = 2(m+n)^2(m+n-1) - 2mn(m+n)\mathbb{E}[L_{m,n}] - 2\mathbb{E}[\mathrm{Imb}_{m,n}]$. |
| `BipartiteMST.theorem1_balanced` | Balanced $m = n$ specialization linking $\mathbb{E}[\Phi]$, $\mathbb{E}[L_{n,n}]$, and $\mathbb{E}[\mathrm{Imb}_{n,n}^{\mathrm{bal}}]$. |
| `BipartiteMST.theorem2` | **Theorem 2 (Exact Closed-Form Strict p-NC for $K_{2,n}$, all $n \ge 2$):** On `OmegaK2n n`, proves $p_0 = \frac{n+1}{2n}$, $p_R = p_0^2 - \frac{(n-1)^2}{4n^2} < p_0^2$, and $p_L = p_{\mathrm{disj}} = p_0^2 - \frac{1}{4n^2} < p_0^2$. |
| `BipartiteMST.theorem3_percSum_bounds` | **Theorem 3a (Percolation Kernel Bounds):** Nonnegativity of every component term, strict positivity of `percSum q S` on unbalanced partitions, and isolated-vertex lower bound $N_1(S)(1 - q)q^{m - 1} \le \mathrm{percSum}(q, S)$. |
| `BipartiteMST.theorem3_integral_and_bound` | **Theorem 3b (Improper Integral Identity):** Exact Bochner integral $\int_0^\infty (1 - e^{-t})e^{-(2n-2)t}\,dt = \frac{1}{2(n-1)(2n-1)}$ and its substitution into the scalar bound. The probabilistic interpretation is in the manuscript. |
| `BipartiteMST.theorem4_disjoint_pnc_n2` | Exact coalescent proof of disjoint strict p-NC $p_{\mathrm{disj}}(2) < p_0(2, 2)^2$ at $n = 2$. |
| `BipartiteMST.theorem4_adjacent_pnc` | **Theorem 4 (Adjacent p-NC, all $n \ge 2$):** $p_{\mathrm{adj}}(n) < p_0(n, n)^2$ for every $n \ge 2$ by exact evaluation at $n=2$ and, for $n\ge 3$, the deterministic harmonic bound $\mathbb{E}[Q_{\mathrm{tot}}] \ge 4(H_{2n} - 1)$. |
| `BipartiteMST.theorem4_disjoint_pnc_ge17` | **Theorem 4 (Disjoint p-NC, all $n \ge 17$):** $p_{\mathrm{disj}}(n) < p_0(n, n)^2$ for every $n \ge 17$ via sharpened Hilbert–Gupta inequality + two-term rational Lyapunov potential $V(S) = F(S) + \frac{17}{20} B(S)$. |
| `BipartiteMST.theorem4_pnc_ge17` | Combined adjacent + disjoint strict p-NC bundle for all $n \ge 17$. |

## Local Verification

The [earlier public snapshot](https://github.com/lskarada/math-proofs/tree/4a53e66212feefc057ff83d08800131592354c10/results/mst_bipartite_knn_pnc) reports local kernel checks. Verify this copy in a Linux environment with the pinned Lean toolchain, Mathlib and working bubblewrap support. `Challenge.lean` contains the nine specification holes. The corresponding proofs are in `Solution.lean` and the imported modules.

```sh
lake build Challenge Solution
lake comparator --config=comparator.json --paranoid
```

### Exact Scope Notes (`CLAIM_SCOPE: PARTIAL_LEAF`)
- **Inside Lean 4:** Proves the finite-horizon cross-multiplicative coalescent core (Theorems 1–4 above: all $n \ge 2$ adjacent p-NC, $n = 2$ and all $n \ge 17$ disjoint p-NC, exact `OmegaK2n` closed forms, and percolation kernel/integral bounds).
- **Outside Lean 4 (proved in `PROOF.md` and its C++ appendix):** Derivation of the coalescent transition rates from the graph model + i.i.d. $\mathrm{Exp}(1)$ Kruskal weights, derivation of the `OmegaK2n` law from continuous edge weights on $K_{2,n}$, the $G(n, n; p)$ conditioning derivation of Theorem 3 Eq. (4), and the 14 finite disjoint values $3 \le n \le 16$ (certified by an independent pure-integer 128-bit outward-rounded interval DP with zero floating-point operations in probability propagation).

## Module Map

| File | Lines | Role |
| :--- | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 333 | Standalone statement surface (`37` definitions, `9` theorems, zero local imports) |
| [`BipartiteMstPnc/Defs.lean`](BipartiteMstPnc/Defs.lean) | 263 | Statement definitions matching `Challenge.lean` verbatim |
| [`BipartiteMstPnc/Proof.lean`](BipartiteMstPnc/Proof.lean) | 5,510 | Proofs of the formal statements for Theorems 1–4 (`namespace BipartiteMSTProof`) |
| [`BipartiteMstPnc/Sanity.lean`](BipartiteMstPnc/Sanity.lean) | 238 | Concrete checks and sharpness anti-tautologies (`n = 15`, `n = 7`) |
| [`Solution.lean`](Solution.lean) | 82 | Thin public export matching `Challenge.lean` |

## Provenance & Related Work

- **Prior literature & problem source:** Y. Kovchegov, P. T. Otto, and A. Yambartsev (*ALEA* 2021, `arXiv:1702.07764`) introduced the cross-multiplicative coalescent for bipartite MST lengths.
- **Computational evidence.** The [C++ appendix](PROOF.md#integer-verifier) checks both inequalities with outward rounding for sizes 2 through 16. This overlaps the Lean result at size 2.
- **AI disclosure:** Coalescent analysis, symbolic polynomial certification, C++ interval DP, and Lean 4 formalization were carried out by Lance Skarada with assistance from Google Antigravity / Gemini. OpenAI Codex assisted with the release review and reproducibility checks.
