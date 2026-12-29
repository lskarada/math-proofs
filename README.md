# All-$n$ Pairwise Negative Correlation for the Random Minimum Spanning Tree of $K_{n,n}$

Give the edges of $K_{n,n}$ independent real weights with a common atomless law. For all $n\ge 2$, Lean proves that the minimum spanning tree $T$ is almost surely unique and that any two distinct edges $e,f$ satisfy
$$
\mathbb P(e,f\in T)<\mathbb P(e\in T)\mathbb P(f\in T)
=\left(\frac{2n-1}{n^2}\right)^2.
$$
Each marginal is $(2n-1)/n^2$. The weights induce a uniform random order. A cut exchange shows that Kruskal’s algorithm selects the minimizing tree. The proof computes the adjacent and disjoint joint probabilities from the finite coalescent.

The disjoint proof combines direct evaluation at $n=2$, an exact triangular table for $3\le n\le 16$ and a rational potential for $n\ge 17$. The C++ appendix checks the small cases independently of Lean.

Lean also proves the two-row sampling law for $K_{2,n}$ and the percolation identity (4) with its lower bound at each $0<p<1$. For rectangular graphs, Lean proves the degree identity (2) using integrals of independent percolation expectations. For rate-one exponential weights, these integrals give the expected tree length and expected integrated skewed imbalance. In the balanced case Lean proves the integrated imbalance bound $4-2/n-n/(2n-1)$ and equality $7/3$ at $n=2$.

[Gupta, Problem 7.4](https://arxiv.org/pdf/2608.06816v1#page=18) asks several questions. This project addresses the balanced complete bipartite case of its opening question. [Tang and Zhang, Remark 1.2](https://arxiv.org/pdf/2605.01444v2#page=2) give the large-$n$ result for disjoint edges. [Scott Schubr, edition 4, §§9–10](https://research.luminaryoddities.org/LO-2026-0136/v/4) already states the all-$n$ balanced result in Theorem 9.1. Proposition 9.2 gives the balanced degree identity, the proof of Lemma 9.4 gives the conditional product formula used in (4) and Theorem 10.1(1) gives the $K_{2,n}$ covariances. Schubr credits the conditioning method of [van Hintum and Lammers](https://doi.org/10.1016/j.ejc.2018.10.002) in §9.3. In Proposition 10.4 of [edition 5](https://research.luminaryoddities.org/LO-2026-0136/v/5) and [edition 6](https://research.luminaryoddities.org/LO-2026-0136/v/6), Schubr gives the row and column degree moments for $K_{m,n}$. Multiplying those formulas by $m^2$ and $n^2$, respectively, and adding them gives the rectangular skewed-imbalance identity used here. No priority claim is made.

[Babson et al., Appendix C.1](https://arxiv.org/pdf/2407.20226v1#page=35) give the uniform spanning tree law for generalized theta graphs with equal path lengths. Taking $n\ge 3$ paths of length two gives the uniform tree distribution on $K_{2,n}$. For $n=2$ the graph is a four-cycle and the same conclusion follows by symmetry. The sampling law here also records which edge is cheaper in the column where both are kept. The tree alone does not determine that bit.

The [earlier Lean development by Lance Skarada](https://github.com/lskarada/math-proofs/tree/b3d6efce0ddc09d79d05053c76ac756a2fc50308/results/mst_bipartite_knn_pnc) gives the adjacent result and the two outer ranges for disjoint pairs. See also the [earlier standalone project](https://github.com/lskarada/bipartite-mst-pnc/tree/63238df4c2eb1aca33c3d9c502ce049c3cd8a08b). The weighted merges and degree increment also appear in Schubr’s §9.1. This revision proves the fourteen intervening cases and connects the coalescent calculation to the minimum spanning tree under the product law.

- **Statement specification (standalone, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Full mathematical writeup & proof details:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) with the [finite calculation](BipartiteMstPnc/Finite/)

## Guide to the Lean statements

### Definitions (`BipartiteMST.*`)
- **Cross-multiplicative coalescent states:** `BipState` (with projections `BipState.k`, `BipState.a`, `BipState.b` encoding a bipartite-valid partition of $K_{m,n}$ into $k \ge 1$ components), `s` ($s_i = a_i + b_i$), `d` ($d_i = a_i - b_i$), `wNat` / `w` (cross-edge count $w_{ij} = a_i b_j + b_i a_j$), `pairs` (ordered pairs $i < j$), `Z` (total cross-edges $\sum_{i < j} w_{ij}$), `initState` (isolated vertices), `skipIdx`, `mergeVec`, `mergeState` (merging components $i < j$).
- **Finite-horizon Markov chain expectations:** `stepExpect`, `coalescentExpectAux`, `coalescentExpect`, one-step increments `expectedDeltaPhiL`, `expectedDeltaPhiR`, `expectedDeltaPhi`, total expectations `expectedPhiL`, `expectedPhiR`, `expectedPhi`, `expectedLength`, `skewedImbRate`, `expectedSkewedImb`, balanced functionals `W` ($\sum d_i^2$), `expectedBalImb`, and coalescent formulas for `p0` ($(m+n-1)/(mn)$), `pAdj`, `pDisj`.
- **$K_{2,n}$ and percolation models:** `OmegaK2n` ($\mathrm{Fin}\,n \times (\mathrm{Fin}\,n \to \mathrm{Bool})$), `inK2nMST`, `probK2n`, non-bridging factor `pi` ($q^a + q^b - q^{a+b}$), component-sum kernel `percSum`, and isolated-vertex count `N1`.
- `spanningTree` requires one fewer edge than vertices and an edge across every nontrivial cut. The predicate `isMinimumTree` minimizes total weight among these trees.
- `twoRowCell` records the cheaper edge in each column and the column with the least maximum. For percolation, `edgeMass` gives the Bernoulli product mass, `linked` tests connectivity by cuts and `coreParts` lists the distinct components of the graph after deleting one vertex on each side.

### Main Theorems (`Challenge.lean`)

| Lean Declaration (`Challenge.lean`) | Informal Mathematical Statement |
| :--- | :--- |
| `BipartiteMST.theorem1` | In the finite coalescent, for all $m, n \ge 2$, $m^2 \mathbb{E}[\Phi_L] + n^2 \mathbb{E}[\Phi_R] = 2(m+n)^2(m+n-1) - 2mn(m+n)\mathbb{E}[L_{m,n}] - 2\mathbb{E}[\mathrm{Imb}_{m,n}]$. |
| `BipartiteMST.theorem1_iid_moments` | For part sizes $r=m+1$ and $s=n+1$, both at least two, the unique minimizer under i.i.d. atomless weights satisfies (2) with the two percolation integrals. The theorem proves integrability, identifies the length integral under the exponential CDF and gives the sharp balanced bound in Theorem 3. |
| `BipartiteMST.theorem1_balanced` | Balanced $m = n$ coalescent specialization linking $\mathbb{E}[\Phi]$, $\mathbb{E}[L_{n,n}]$, and $\mathbb{E}[\mathrm{Imb}_{n,n}^{\mathrm{bal}}]$. |
| `BipartiteMST.theorem2` | For $n\ge 2$, the representative edge and pairs in `OmegaK2n n` satisfy $p_0 = \frac{n+1}{2n}$, $p_R = p_0^2 - \frac{(n-1)^2}{4n^2} < p_0^2$, and $p_L = p_{\mathrm{disj}} = p_0^2 - \frac{1}{4n^2} < p_0^2$. |
| `BipartiteMST.theorem2_iid_sampling` | For $n\ge 2$ and i.i.d. atomless real weights, almost every sample lies in a unique cell $(J,X)$ of mass $1/(n2^n)$. On each cell the unique minimizer contains $(b,j)$ exactly when $j=J$ or $b=X_j$. |
| `BipartiteMST.theorem3_conditioning` | With $m=n-1\ge 1$, $0<p<1$ and $q=1-p$, the Bernoulli graph on $n+n$ vertices satisfies (4) and $P_{LR}-P_{LL}\ge p q^{2m}>0$ for any fixed comparison vertex on the left distinct from the marked left vertex. |
| `BipartiteMST.theorem3_percSum_bounds` | For $m\ge 1$ and $0<q<1$, nonnegativity of every component term, strict positivity of `percSum q S` on unbalanced partitions, and isolated-vertex lower bound $N_1(S)(1 - q)q^{m - 1} \le \mathrm{percSum}(q, S)$. |
| `BipartiteMST.theorem3_integral_and_bound` | For $n\ge 2$, the exact integral $\int_0^\infty (1 - e^{-t})e^{-(2n-2)t}\,dt = \frac{1}{2(n-1)(2n-1)}$ and its substitution into the scalar bound. The graph bound follows in `theorem1_iid_moments`. |
| `BipartiteMST.theorem4_disjoint_pnc_n2` | Exact coalescent proof of disjoint strict p-NC $p_{\mathrm{disj}}(2) < p_0(2, 2)^2$ at $n = 2$. |
| `BipartiteMST.theorem4_adjacent_pnc` | $p_{\mathrm{adj}}(n) < p_0(n, n)^2$ for every $n \ge 2$ by exact evaluation at $n=2$ and, for $n\ge 3$, the deterministic harmonic bound $\mathbb{E}[Q_{\mathrm{tot}}] \ge 4(H_{2n} - 1)$. |
| `BipartiteMST.theorem4_disjoint_pnc_ge17` | $p_{\mathrm{disj}}(n) < p_0(n, n)^2$ for every $n \ge 17$ via a sharpened Hilbert–Gupta inequality and the two-term rational Lyapunov potential $V(S) = F(S) + \frac{17}{20} B(S)$. |
| `BipartiteMST.theorem4_pnc_ge17` | Both strict inequalities for all $n \ge 17$. |
| `BipartiteMST.theorem4_disjoint_pnc_3_16` | The same strict disjoint inequality for $3\le n\le 16$, obtained by an exact finite recurrence on pairs of component counts. |
| `BipartiteMST.theorem4_pnc` | For every integer $n\ge 2$, both `pAdj n` and `pDisj n` are strictly less than `(p0 n n) ^ 2`. |
| `BipartiteMST.theorem4_kruskal` | For $n\ge 2$ and any distinct edges, both marginals equal `p0 n n`, the joint equals `pAdj n` or `pDisj n` as appropriate, and the joint is strictly less than the product of marginals. |
| `BipartiteMST.theorem4_iid_mst` | For $n\ge 2$ and i.i.d. atomless real weights, the minimizing tree is almost surely unique. For any two distinct edges each marginal is $(2n-1)/n^2$ and the joint probability is strictly less than their product. |

## From edge weights to Kruskal’s algorithm

[Atomlessness](BipartiteMstPnc/WeightLaw.lean) rules out ties almost surely. After any given prefix of the order, swapping two unseen weights preserves the event that this prefix occurs. Each remaining edge therefore has the same chance to come next. The [cut exchange](BipartiteMstPnc/WeightCut.lean) forces each accepted edge into every minimizer. After the last draw the accepted set has $2n-1$ edges, so it equals every minimizing tree. [`RankMST.iid_draw`](BipartiteMstPnc/WeightDraw.lean) transfers probabilities of tree events to the finite draw process.

[`rankDraw`](BipartiteMstPnc/RankDefs.lean) averages a terminal statistic over successive draws without replacement. The initial pool contains every edge. Connectivity starts as equality on two disjoint vertex sets. Each draw removes one edge. When the endpoints are in different components the algorithm joins their classes and increments the selected edge’s coordinate. The observables `kruskalMarg` and `kruskalJoint` read one coordinate and a product of two coordinates.

The proof tracks component labels and sums of degrees. It treats skipped edges explicitly and sums the contributions of accepted edges over the two orientations between each pair of components. Relabeling vertices then recovers probabilities for individual edges from expected counts. See the [derivation](PROOF.md#the-effect-of-skipped-edges).

## Two rows and percolation

For $K_{2,n}$, column permutations and independent swaps within columns make all $n2^n$ labels $(J,X)$ equally likely. The cut isolating column $j$ forces the cheaper edge $(X_j,j)$. One further edge joins the two rows, so the minimum uses the column $J$ with the smallest maximum. [`twoRowTransfer`](BipartiteMstPnc/TwoRowLaw.lean) identifies each tree event with the corresponding event in the finite model.

To compare opposite-side and same-side connections, the proof [exchanges vertices](BipartiteMstPnc/PercExchange.lean) before conditioning on the graph left after deleting the two marked vertices. The incident edges then split into [independent groups](BipartiteMstPnc/PercBlocks.lean) indexed by the remaining components. Summing over these edges gives the [percolation identity (4)](PROOF.md#proof-of-theorem-3). Keeping just the [isolated vertices](BipartiteMstPnc/PercLower.lean) gives $P_{LR}-P_{LL}\ge p(1-p)^{2n-2}$.

## From the edge order to time integrals

For a set of revealed edges, `rectParts` lists the distinct connected components. Two vertices lie in the same component exactly when every cut respecting the revealed edges puts them on the same side. In [the prefix argument](BipartiteMstPnc/RectPrefix.lean), the number of tree edges heavier than a threshold is the number of components at that threshold minus one. [Integration over thresholds](BipartiteMstPnc/RectLength.lean) gives the expected length. The same module proves that the integrated expected skew equals the expected integral of the skew.

[The degree calculation](BipartiteMstPnc/RectDrift.lean) sums the change in the factorial moment over the unseen edges. This sum accounts for rejected edges as well as accepted ones. [Differentiating the finite product law](BipartiteMstPnc/RectFlow.lean) converts the sum into the two time integrals in (2). [Vertex symmetry](BipartiteMstPnc/RectVertex.lean) gives (3) for every fixed vertex. In the balanced case, [counting ordered pairs](BipartiteMstPnc/RectBalance.lean) expresses expected imbalance in terms of the connection probabilities in (4). [Integrating the resulting inequality](BipartiteMstPnc/RectBound.lean) gives Theorem 3, with equality [from the one-edge core](BipartiteMstPnc/RectSharp.lean) when $n=2$.

## Finite proof

A single [153-cell triangular table](BipartiteMstPnc/Finite/Triangle.lean) covers all fourteen sizes. Each cell represents choices of two counts and stores exact values for several integer offsets. [`TriangleSound.lean`](BipartiteMstPnc/Finite/TriangleSound.lean) proves that reflecting the lower triangle recovers the full recurrence. [`Readout.lean`](BipartiteMstPnc/Finite/Readout.lean) recovers the scaled expectation, and [`Pinned.lean`](BipartiteMstPnc/Finite/Pinned.lean) transfers the comparison to the definitions used by the earlier theorems.

For the concrete base $2^{368}$, the evaluator reads a block of digits with a right shift and a mask. [`fastSlice_eq`](BipartiteMstPnc/Finite/FastSound.lean) proves that this gives the same quotient and remainder calculation as the mathematical definition, including the empty block.

## Local Verification

Use Lean `v4.36.0` and the pinned dependencies in a Linux environment with working bubblewrap support. The intentional specification holes in `Challenge.lean` correspond to the proofs exported by `Solution.lean`. The [comparator configuration](comparator.json) lists each theorem and definition.

```sh
lake build Challenge Solution
lake comparator --config=comparator.json --paranoid
```

## Module Map

| File | Role |
| :--- | :--- |
| [`Challenge.lean`](Challenge.lean) and [`Solution.lean`](Solution.lean) | Standalone statements and matching proofs |
| [`Defs.lean`](BipartiteMstPnc/Defs.lean) | State transitions, rewards and comparison functions |
| [`Scalar.lean`](BipartiteMstPnc/Scalar.lean) | Improper exponential integral used in the balanced bound |
| [`Proof.lean`](BipartiteMstPnc/Proof.lean) | Coalescent identities, finite model for Theorem 2, percolation bounds and outer ranges |
| [`RankDefs.lean`](BipartiteMstPnc/RankDefs.lean) and [`RankEvaluate.lean`](BipartiteMstPnc/RankEvaluate.lean) | Uniform draws, skipped edges and coalescent expectations |
| [`WeightHistory.lean`](BipartiteMstPnc/WeightHistory.lean) and [`WeightDraw.lean`](BipartiteMstPnc/WeightDraw.lean) | Product measure on weights, order probabilities and uniqueness of the minimum tree |
| [`TwoRowLaw.lean`](BipartiteMstPnc/TwoRowLaw.lean) | Joint distribution of the doubled column and all cheaper edges |
| [`PercValue.lean`](BipartiteMstPnc/PercValue.lean) and [`PercLower.lean`](BipartiteMstPnc/PercLower.lean) | Graph conditioning, exact connection probability difference and lower bound |
| [`Finite/`](BipartiteMstPnc/Finite/) | Exact table, soundness proof and comparison with the original recurrence |
| [`Sanity.lean`](BipartiteMstPnc/Sanity.lean) | Concrete checks of the bounds at sizes 15 and 7 |

## Provenance & Related Work

- **Prior literature & problem source:** Y. Kovchegov, P. T. Otto, and A. Yambartsev (*ALEA* 2021, `arXiv:1702.07764`) introduced the cross-multiplicative coalescent for bipartite MST lengths.
- **Computational evidence.** The [C++ appendix](PROOF.md#integer-verifier) checks both inequalities with outward rounding for sizes 2 through 16. Its interval computations provide a separate check of the exact Lean inequalities for those sizes.
- **AI disclosure:** Coalescent analysis, symbolic polynomial certification, C++ interval DP, and Lean 4 formalization were carried out by Lance Skarada with assistance from Google Antigravity / Gemini. OpenAI Codex assisted with the finite calculation, the random order and product measure proofs, two-row sampling, percolation, integration, vertex symmetry, source comparisons and reproducibility checks.
