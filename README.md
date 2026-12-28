# math-proofs

Machine-checked proofs and counterexamples in pure-kernel **Lean 4**, curated by **Lance Skarada**.

Open a project for its exact scope, related work and verification notes. The statement gives the Lean assumptions and conclusions. The proof explains the argument and identifies any steps covered only in the manuscript.

## Results

| Project | Lean specification | Writeup |
| :--- | :--- | :--- |
| [**Random minimum spanning trees on $K_{n,n}$**](results/mst_bipartite_knn_pnc/) | [Statement](results/mst_bipartite_knn_pnc/Challenge.lean) | [Proof](results/mst_bipartite_knn_pnc/PROOF.md) |
| [**Multidimensional Lambert–Euler Post-Gelation Monotonicity Phase Diagram**](results/coalescent_lambert_nonmonotonicity/) | [Statement](results/coalescent_lambert_nonmonotonicity/Challenge.lean) | [Proof](results/coalescent_lambert_nonmonotonicity/PROOF.md) |
| [**DXZ Unitary Decomposition ($n=6$, three $2 \times 2$ blocks)**](results/dxz_unitary_decomp_6_3/) | [Statement](results/dxz_unitary_decomp_6_3/Challenge.lean) | [Proof](results/dxz_unitary_decomp_6_3/PROOF.md) |
| [**Alishahi–Barzegar Conjecture 4.15 (SR Majorization)**](results/alishahi_2006_sr_majorization/) | [Statement](results/alishahi_2006_sr_majorization/Challenge.lean) | [Proof](results/alishahi_2006_sr_majorization/PROOF.md) |
| [**Marinescu–Niculescu Problem 1 (3-convexity)**](results/marinescu_2305_3convex_parabola/) | [Statement](results/marinescu_2305_3convex_parabola/Challenge.lean) | [Proof](results/marinescu_2305_3convex_parabola/PROOF.md) |
| [**Lăchescu–Rovența Problem 1 (Hyers–Ulam stability)**](results/lachescu_2207_star_convex_hyers_ulam/) | [Statement](results/lachescu_2207_star_convex_hyers_ulam/Challenge.lean) | [Proof](results/lachescu_2207_star_convex_hyers_ulam/PROOF.md) |
| [**Lyons ICM 2014 §2.5 Determinantal Mixtures of Projection DPPs**](results/lyons_1406_dpp_mixture_sr/) | [Statement](results/lyons_1406_dpp_mixture_sr/Challenge.lean) | [Proof](results/lyons_1406_dpp_mixture_sr/PROOF.md) |
| [**COLT 2025 Data Selection for Mean Estimation**](results/colt25-mean-selection/) | [Statement](results/colt25-mean-selection/MathStudio/Specs/) | [Proof](results/colt25-mean-selection/PROOF.md) |
| [**Recht–Ré Noncommutative AM-GM**](results/recht-re-amgm/) | [Statement](results/recht-re-amgm/Challenge.lean) | [Proof](results/recht-re-amgm/PROOF.md) |
| [**3-Qubit Stabilizer Purity Threshold**](results/stab3-purity-threshold/) | [Statement](results/stab3-purity-threshold/Challenge.lean) | [Proof](results/stab3-purity-threshold/PROOF.md) |

[Browse all projects](results/)

## Verification

For standalone projects, `Challenge.lean` states the specification and `Solution.lean` exports the proofs. The comparator lists the checked declarations and allowed axioms. Results apply to the version tested.

## License

[MIT](LICENSE) — Copyright (c) 2026 Lance Skarada.
