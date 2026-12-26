# All-$n$ Pairwise Negative Correlation for the Random Minimum Spanning Tree of $K_{n,n}$

Pure-kernel Lean 4 (`v4.36.0`) formalization of the cross-multiplicative coalescent core settling Open Problem 7.4 of Anish Gupta (`arXiv:2608.06816v1`, Aug 2026) — proving exact finite-$(m, n)$ skewed-imbalance identities for $K_{m,n}$, exact closed-form strict p-NC on $K_{2,n}$, percolation positivity bounds, all-$n \ge 2$ adjacent strict p-NC on $K_{n,n}$, and $n = 2$ plus all-$n \ge 17$ disjoint strict p-NC on $K_{n,n}$ (paired with an independent pure-integer 128-bit outward-rounded interval DP covering $3 \le n \le 16$ outside Lean).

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
| `BipartiteMST.theorem3_integral_and_bound` | **Theorem 3b (Improper Integral Identity):** Exact Bochner integral $\int_0^\infty (1 - e^{-t})e^{-(2n-2)t}\,dt = \frac{1}{2(n-1)(2n-1)}$ yielding the imbalance bound $4 - \frac{2}{n} - \frac{n}{2n-1}$. |
| `BipartiteMST.theorem4_disjoint_pnc_n2` | Exact coalescent proof of disjoint strict p-NC $p_{\mathrm{disj}}(2) < p_0(2, 2)^2$ at $n = 2$. |
| `BipartiteMST.theorem4_adjacent_pnc` | **Theorem 4 (Adjacent p-NC, all $n \ge 2$):** $p_{\mathrm{adj}}(n) < p_0(n, n)^2$ for every $n \ge 2$ via the deterministic harmonic bound $\mathbb{E}[Q_{\mathrm{tot}}] \ge 4(H_{2n} - 1)$. |
| `BipartiteMST.theorem4_disjoint_pnc_ge17` | **Theorem 4 (Disjoint p-NC, all $n \ge 17$):** $p_{\mathrm{disj}}(n) < p_0(n, n)^2$ for every $n \ge 17$ via sharpened Hilbert–Gupta inequality + two-term rational Lyapunov potential $V(S) = F(S) + \frac{17}{20} B(S)$. |
| `BipartiteMST.theorem4_pnc_ge17` | Combined adjacent + disjoint strict p-NC bundle for all $n \ge 17$. |

## Local Verification

No `sorry`, `native_decide`, `bv_decide`, or custom axioms appear in `Solution.lean` or `BipartiteMstPnc/*.lean` (`Challenge.lean` holds only the 9 intentional specification holes matched by `comparator.json`). All modules build on Lean `v4.36.0` with zero warnings, include 13 concrete instantiations and sharpness anti-tautology checks ($n = 15$ violation of $V_{\mathrm{pot}}$ init threshold and explicit $n = 7$ negative `B_term` state) in [`BipartiteMstPnc/Sanity.lean`](BipartiteMstPnc/Sanity.lean), and passed `lake comparator --config=comparator.json --paranoid` across **5 distinct Lean 4 kernels in 6 Linux `bwrap` checks** (`Lean paranoid`, `lean4lean` [`40,636` decls], `nanoda`, `con-leche --verified` [`40,635` decls], `con-ron --verified` [`40,635` decls], `Lean default`; cold wall `3m 32s`, peak cgroup RAM `4.29 GB`, consumer check `PASS`, axioms strictly `[propext, Quot.sound, Classical.choice]`).

### Exact Scope Notes (`CLAIM_SCOPE: PARTIAL_LEAF`)
- **Inside Lean 4:** Proves the finite-horizon cross-multiplicative coalescent core (Theorems 1–4 above: all $n \ge 2$ adjacent p-NC, $n = 2$ and all $n \ge 17$ disjoint p-NC, exact `OmegaK2n` closed forms, and percolation kernel/integral bounds).
- **Outside Lean 4 (proved in `PROOF.md` and companion C++ verifier):** Derivation of the coalescent transition rates from `SimpleGraph` + i.i.d. $\mathrm{Exp}(1)$ Kruskal weights, derivation of the `OmegaK2n` law from continuous edge weights on $K_{2,n}$, the $G(n, n; p)$ conditioning derivation of Theorem 3 Eq. (4), and the 14 finite disjoint values $3 \le n \le 16$ (certified by an independent pure-integer 128-bit outward-rounded interval DP with zero floating-point operations in probability propagation).

## Module Map

| File | Lines | Role |
| :--- | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 333 | Standalone statement surface (`37` definitions, `9` theorems, zero local imports) |
| [`BipartiteMstPnc/Defs.lean`](BipartiteMstPnc/Defs.lean) | 263 | Statement definitions matching `Challenge.lean` verbatim |
| [`BipartiteMstPnc/Proof.lean`](BipartiteMstPnc/Proof.lean) | 5,510 | Complete proofs of Theorems 1–4 (`namespace BipartiteMSTProof`) |
| [`BipartiteMstPnc/Sanity.lean`](BipartiteMstPnc/Sanity.lean) | 238 | Concrete checks and sharpness anti-tautologies (`n = 15`, `n = 7`) |
| [`Solution.lean`](Solution.lean) | 82 | Thin public export matching `Challenge.lean` |

## Provenance & Related Work

- **Prior literature & problem source:** Y. Kovchegov, P. T. Otto, and A. Yambartsev (*ALEA* 2021, `arXiv:1702.07764`) introduced the cross-multiplicative coalescent for bipartite MST lengths. P. Tang and Z. Zhang (*From second moments to pairwise negative correlation: applications to minimal and uniform spanning trees*, `arXiv:2605.01444v2`, Sep 2026, Remark 1.2) proved disjoint p-NC on $K_{n,n}$ for sufficiently large $n$ (without an explicit threshold or adjacent pairs). A. Gupta (`arXiv:2608.06816v1`, Aug 2026) proved all-$n$ p-NC on $K_n$ ($n \ge 3$) and posed all-$n$ p-NC on $K_{n,n}$ as Open Problem 7.4.
- **Original contribution & scope:** Establishes the finite-$(m, n)$ skewed-imbalance identity, closed-form $K_{2,n}$ strict p-NC, percolation positivity bounds, all-$n \ge 2$ adjacent p-NC, and $n = 2$ plus all-$n \ge 17$ disjoint p-NC inside pure-kernel Lean 4 (`v4.36.0`), with $3 \le n \le 16$ disjoint p-NC certified by an exact 128-bit integer interval DP in the accompanying manuscript.
- **AI disclosure:** Coalescent analysis, symbolic polynomial certification, C++ interval DP, and Lean 4 formalization were carried out by Lance Skarada with assistance from Google Antigravity / Gemini; all 9 theorems are machine-checked directly from [`Challenge.lean`](Challenge.lean).
