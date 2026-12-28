# Sharp `2/15` Purity Threshold for Three-Qubit Stabilizer States

Three-qubit membership at purity at most 2/15 and sharpness, with an exact Clifford-symmetric certificate. The general threshold was also claimed by [Mahmud](https://github.com/jpbruneton/open_quantum_problems/issues/74).

[Yujie Zhang’s three-qubit proof](https://open-context.jan-bulling.com/contribution/5.10) of 19 November 2026 uses polynomial witness certificates, interpolation and a contact state for sharpness. [Yixuan Wang’s OpenContexts contribution 5.18](https://open-context.jan-bulling.com/contribution/5.18) formalizes [Rafael Wagner’s argument](https://open-context.jan-bulling.com/contribution/5.14). The [Lean development](https://github.com/Chaossssssssss/lean_magic_witness/blob/1c302e2e41b8a54ffc2d98ecd80dd164654a10d8/src/Main.lean#L21-L43) states both results for every positive qubit count. `OpenContext514.stabilizer_inball` assumes a Hermitian trace-one matrix and includes equality. `OpenContext514.stabilizer_inball_optimal` gives a positive semidefinite exterior state with purity strictly below any larger bound. Taking three qubits and $R=2/15+\varepsilon$ gives the stated endpoints under the corresponding stabilizer and basis conventions. Wang uses a Clifford orbit and this package uses commuting Pauli generators. We compared the declarations without rebuilding that project or formalizing a translation between the two representations.

[Zhang and Wagner](https://github.com/yujie4phy/stabilizer-inradius/blob/da02c9ce3e03784517149d9377bc06f1ccec8cd1/README.md#the-opencontexts-collaboration) credit their OpenContexts contributions 5.13 and 5.14 of 19 November 2026. The inductive argument uses Aronszajn’s inequality. Their [moment argument](https://github.com/yujie4phy/stabilizer-inradius/blob/da02c9ce3e03784517149d9377bc06f1ccec8cd1/StabilizerInradius/Theorem2.lean#L27-L40) establishes a maximum witness purity of two in `StabilizerInradius.maximum_witness_purity` and the reciprocal parameter $1/2$ in `StabilizerInradius.theorem2_qubit_inradius`. The geometric threshold is a consequence of that dual result. The contribution here is an explicit degree-eight certificate for three qubits.

Wagner’s [first](https://open-context.jan-bulling.com/contribution/5.11) and [second](https://open-context.jan-bulling.com/contribution/5.12) reports of 19 November also state the sharp value for up to five qubits. [Zhang’s 21 November proof](https://open-context.jan-bulling.com/contribution/5.17) states the sharp threshold for all positive qubit counts.

[Mahmud and Saikot, Corollary 2](https://zenodo.org/records/25581341) give the general containment and sharpness claim in their December revision. They acknowledge concurrent work by Jinfu Gu. Gu’s [issue 70](https://github.com/jpbruneton/open_quantum_problems/issues/70) is marked withdrawn.

[PR 283011](https://github.com/lefttosolve2/open-math-agents/pull/283011) reports containment via a degree-six Clifford-invariant sum-of-squares argument. The certificate here uses degree eight. [PR 245595](https://github.com/lefttosolve2/open-math-agents/pull/245595) includes `Checks.F4_sharp`, which puts the exterior state's purity strictly between $2/15$ and $2/15+\varepsilon$. That implies the weak upper endpoint used here. The author reports a separate containment proof. The main declaration in the cited file still has a proof hole. These comparisons do not certify the other projects’ builds.

The Lean results concern exactly three qubits. The formula $1/(d-1/2)$ at $d=8$ gives $2/15$. The E29 report on Mahmud’s submission describes partial Lean support and a different proof via Pauli compression. [The E29 catalogue](https://openquantumproblems.com/p/E29) discusses the general result. [MoistGavin’s Lean source](https://gist.github.com/MoistGavin/ecaf2ed74af7a8d21375385da448205b) of 12 December 2026 also states containment through $2/15$. Its theorem `OMA.S_three_qubit_magic_purity_threshold.main` uses weights on valid generating triples. It does not state the sharpness conclusion. The comparison concerns the posted declaration and does not attest to a rebuild of that code.

Iris Ye supplied the [Prove2Me statement](https://prove2.me/theorems/dfdfbf9d-ba1d-5d79-8fa1-7b9ee2bb8c6a) of `TriangleMagic.theorem_5`. The separate [solution by @wurtle](https://github.com/prove2me/formalpedia/blob/919d330fa98a790175cff0dde487f3b2602b875f/envs/0df444a/Solutions/hex_df/hex_df/Sol_TriangleMagic_theorem_5.lean#L870) is marked [accepted](https://prove2.me/submissions/d53b5899-3cf6-401b-a3be-ca60e6958447) and dated 18 December 2026. For every positive qubit count it gives an exterior density matrix within any positive tolerance of the threshold. At three qubits this yields the sharpness bound used here under the respective stabilizer conventions. We inspected the published source without rebuilding that project.

> Every three-qubit density matrix $\rho \in M_8(\mathbb{C})$ with purity $\operatorname{Tr}(\rho^2) \le \frac{2}{15}$ is a convex combination of pure three-qubit stabilizer states ($\rho \in \mathrm{STAB}_3$), and the threshold $\frac{2}{15}$ is sharp.

- **Start here (64 lines, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Complete mathematical writeup:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (89 modules under [`Stab3Purity/`](Stab3Purity/))
- **Independent exact Python certificate checks (stdlib only):** [`verify_exact.py`](verify_exact.py)

[Liu, Haug, Ye, Liu and Roth, Theorem 5 and Appendix C](https://arxiv.org/pdf/2512.16777v2#page=4) already give the exterior states required for sharpness. Conjecture 1 there asks for the matching containment bound. This package checks the three-qubit specialization and an explicit sharpness construction.

## Statement Surface & Definition Bridge (`Challenge.lean`)

The standalone specification [`Challenge.lean`](Challenge.lean) (64 lines) introduces four definitions and two theorem statements (using `sorry` solely as the specification holes matched by `comparator.json`) with Mathlib imports only:

- `pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ` — the single-qubit Pauli matrices $I, X, Y, Z$ indexed by `0, 1, 2, 3`.
- `pauli3 (a b c : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ` — the three-qubit tensor-product Pauli operator $P_a \otimes P_b \otimes P_c$ on $\mathbb{C}^8$.
- `signedPauli3 (s : Bool) (a b c : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ` — the signed Pauli operator $\pm (P_a \otimes P_b \otimes P_c)$.
- `StabilizerStates3 : Set (Matrix (Fin 8) (Fin 8) ℂ)` — the set of pure three-qubit stabilizer states $|\psi\rangle\langle\psi| = \frac{1}{8}(I + g_1)(I + g_2)(I + g_3)$ generated by pairwise commuting signed three-qubit Pauli operators $g_1, g_2, g_3$ with $\operatorname{Tr}(\rho) = 1$ (equivalently, the `1,080` pure stabilizer states of three qubits).

| # | Lean Declaration | Statement |
| :--- | :--- | :--- |
| **1** | `Stab3Purity.stab3_purity_threshold` | For every $\rho \in M_8(\mathbb{C})$ with `ρ.PosSemidef`, `ρ.trace = 1`, and `(ρ * ρ).trace.re ≤ 2 / 15`, we have `ρ ∈ convexHull ℝ StabilizerStates3`. |
| **2** | `Stab3Purity.stab3_purity_threshold_sharp` | For every $\varepsilon > 0$, there exists $\rho \in M_8(\mathbb{C})$ with `ρ.PosSemidef`, `ρ.trace = 1`, `(ρ * ρ).trace.re ≤ 2 / 15 + ε`, and `ρ ∉ convexHull ℝ StabilizerStates3`. |

## Proof Architecture at a Glance

1. **Bloch-Sphere Separation (`PauliBloch.lean`, `Stab1080.lean`):** Expanding $\rho = \frac{1}{8}(I + \sum_{a=1}^{63} r_a P_a)$ equates $\operatorname{Tr}(\rho^2) \le \frac{2}{15}$ to $\|r\|_2^2 \le \frac{1}{15}$. If $r \notin \operatorname{conv}(\{v_k\}_{k=0}^{1079})$, Hahn–Banach gives a separator $x \in \mathbb{R}^{63}$ with $\|x\|_2^2 = 15$ and $\langle x, v_k \rangle < 1$ for all `1,080` stabilizer Bloch vectors $v_k$.
2. **Degree-8 Spherical Design Inequality (`Stab1080.lean`, `CliffordOrbits.lean`):** Consider
   $$P_8(u) := (1 - u)(u + 7)(u + 1)^2(u + 3)^4.$$
   Since the `1,080` stabilizer states partition into `135` stabilizer eigenbases $B_L$ of `8` orthonormal states each (corresponding to the `135` Lagrangian subspaces of $\mathbb{F}_2^6$), the eight states in each basis sum to $I_8$, giving $\sum_{j \in B_L} u_j = 0$ within every basis; combined with the strict upper bound $u_j < 1$, this forces $u_k = -\sum_{j \in B_L \setminus \{k\}} u_j > -7$, so $u_k \in (-7, 1)$ and $P_8(u_k) \ge 0$ for all `1,080` states. Globally, $\sum_{k=0}^{1079} u_k = 0$ and $\sum_{k=0}^{1079} u_k^2 = 120 \|x\|_2^2 = 1{,}800$ guarantee at least one positive overlap $u_k > 0$ (where $P_8(u_k) > 0$), so $\sum_{k=0}^{1079} P_8(\langle x, v_k \rangle) > 0$ and hence the Clifford average $\operatorname{Av}_{C_3}[P_8(\langle \cdot, v_0 \rangle)](x) > 0$.
3. **Exact Clifford-Symmetric SOS Certificate (`B0*`, `B1*`, `Proof.lean`):** Averaging over the finite group $C_3$ generated by twelve signed permutations in [CliffordGenerators.lean](Stab3Purity/CliffordGenerators.lean) collapses $-\operatorname{Av}_{C_3}[P_8(\langle \cdot, v_0 \rangle)]$ into `251` indexed orbit representatives of degree at most eight (`CliffordOrbits.lean`). Using Wedderburn symmetry reduction, we certify the exact identity
   $$-\operatorname{Av}_{C_3}[P_8(\langle \cdot, v_0 \rangle)](x) = \operatorname{Av}_{C_3}[m_0^\top Q_0 m_0](x) + 63\,\operatorname{Av}_{C_3}[m_1^\top Q_1 m_1](x) + \left(\sum_{a=1}^{63} x_a^2 - 15\right)\sum_{j=0}^{36} h_j\,\operatorname{Av}_{C_3}[\eta_j](x)$$
   across all `251` orbits in exact integer arithmetic (common denominator $D_{\text{tot}}$ has `36` digits; `0` floating point), where:
   - $Q_0$ is a $3{,}340 \times 3{,}340$ $C_3$-equivariant symmetric matrix spanning `7` monomial orbits (`147` symmetric orbit parameters), certified $Q_0 \succeq 0$ in Lean via $Q_0 = R_0^2 + \varepsilon_0 P_0 + \Delta_0$ with $P_0^2 = P_0$, $P_0 \Delta_0 = \Delta_0$, $\varepsilon_0 = \frac{73}{1024}$, and exact integer bound $\|\Delta_0\|_F^2 \le \varepsilon_0^2$ (`verify_exact.py` witness ratio: $\|\Delta_0\|_F / \varepsilon_0 \approx 0.463229 < 1$).
   - $Q_1$ is a $2{,}300 \times 2{,}300$ $\operatorname{Stab}_{C_3}(Z_1)$-equivariant symmetric matrix spanning `16` monomial orbits (`701` symmetric orbit parameters, multiplicity `63`), certified $Q_1 \succeq 0$ in Lean via $Q_1 = R_1^2 + \varepsilon_1 P_1 + \Delta_1$ with $P_1^2 = P_1$, $P_1 \Delta_1 = \Delta_1$, $\varepsilon_1 = \frac{5}{1024}$, and exact integer bound $\|\Delta_1\|_F^2 \le \varepsilon_1^2$ (`verify_exact.py` witness ratio: $\|\Delta_1\|_F / \varepsilon_1 \approx 0.995876 < 1$).
   - Matrix products $P^2, P\Delta + \Delta P, R^2$ are checked inside the Lean kernel without `native_decide` using Kronecker-shifted bit-packed integer arithmetic (`KronShift.lean`, `CommutantEngine.lean`) on `49` covering vertices (`2` shards) for `B0` and `176` covering vertices (`4` shards) for `B1`.
4. **Sharpness (`Stab1080.lean`):** An explicit 15-term witness $x^* \in \{-1, 0, +1\}^{63}$ with $\|x^*\|_2^2 = 15$ satisfies $\langle x^*, v_k \rangle \le 1$ on all `1,080` stabilizer states (certified exhaustively in Lean over all `135` Lagrangian subspaces $\times$ `8` sign assignments; `verify_exact.py` additionally observes equality at `621` states), yielding states $\rho_\delta = \frac{1}{8}(I + \frac{1+\delta}{15}\sum_a x^*_a P_a) \notin \mathrm{STAB}_3$ with $\rho_\delta \succeq 0$ and $\operatorname{Tr}(\rho_\delta^2) = \frac{2}{15} + \frac{2\delta + \delta^2}{120} \le \frac{2}{15} + \varepsilon$.

## Local verification

The statement contains two specification holes. The public proofs are exported by `Solution.lean`. The former kernel counts and timing card describe [the earlier version](https://github.com/lskarada/math-proofs/tree/4a53e66212feefc057ff83d08800131592354c10/results/stab3-purity-threshold). Recheck this version with the commands below. The Python certificate check does not check the Lean proofs.

```bash
# Build Challenge and Solution locally (Lean v4.36.0)
lake build

# Verify Challenge <-> Solution equivalence across 5 distinct kernels (6 checks, Linux bwrap / Docker)
lake comparator --config=comparator.json --paranoid

# Optional standalone Python zero-float sanity check (stdlib only)
python3 -B verify_exact.py
```

## Module Map

| File | Lines | Role |
| :--- | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 64 | Standalone specification (2 theorem statements, 4 definitions, zero local imports) |
| [`Stab3Purity/B0Action.lean`](Stab3Purity/B0Action.lean) | 652 | `B0` ($N = 3{,}340$) sorted monomial basis and 12-generator $C_3$ signed permutation action |
| [`Stab3Purity/B0Cover000.lean`](Stab3Purity/B0Cover000.lean) | 18 | Exact certificate for covering vertices 0 through 5 |
| [`Stab3Purity/B0Cover006.lean`](Stab3Purity/B0Cover006.lean) | 18 | Exact certificate for covering vertices 6 through 11 |
| [`Stab3Purity/B0Cover012.lean`](Stab3Purity/B0Cover012.lean) | 18 | Exact certificate for covering vertices 12 through 17 |
| [`Stab3Purity/B0Cover018.lean`](Stab3Purity/B0Cover018.lean) | 18 | Exact certificate for covering vertices 18 through 23 |
| [`Stab3Purity/B0Cover024.lean`](Stab3Purity/B0Cover024.lean) | 13 | Exact certificate for covering vertices 24 through 24 |
| [`Stab3Purity/B0Cover025.lean`](Stab3Purity/B0Cover025.lean) | 18 | Exact certificate for covering vertices 25 through 30 |
| [`Stab3Purity/B0Cover031.lean`](Stab3Purity/B0Cover031.lean) | 18 | Exact certificate for covering vertices 31 through 36 |
| [`Stab3Purity/B0Cover037.lean`](Stab3Purity/B0Cover037.lean) | 18 | Exact certificate for covering vertices 37 through 42 |
| [`Stab3Purity/B0Cover043.lean`](Stab3Purity/B0Cover043.lean) | 18 | Exact certificate for covering vertices 43 through 48 |
| [`Stab3Purity/B0Kron.lean`](Stab3Purity/B0Kron.lean) | 146 | `B0` assembly: $P_0^2 = P_0$, $P_0 \Delta_0 = \Delta_0$, $Q_0 = R_0^2 + \varepsilon_0 P_0 + \Delta_0$, $\|\Delta_0\|_F^2 \le \varepsilon_0^2$, `B0.AvC3_Q_nonneg` |
| [`Stab3Purity/B0KronData.lean`](Stab3Purity/B0KronData.lean) | 1,577 | Exact Kronecker data and integer checking engine |
| [`Stab3Purity/B0Kron_0.lean`](Stab3Purity/B0Kron_0.lean) | 48 | `B0` Kronecker shard 0 (covering vertices `[0, 25)`) |
| [`Stab3Purity/B0Kron_1.lean`](Stab3Purity/B0Kron_1.lean) | 47 | `B0` Kronecker shard 1 (covering vertices `[25, 49)`) |
| [`Stab3Purity/B0Orbits.lean`](Stab3Purity/B0Orbits.lean) | 434 | Representatives, covering pairs and the averaged expansion |
| [`Stab3Purity/B0Phase.lean`](Stab3Purity/B0Phase.lean) | 87 | Local signs and packed row signatures |
| [`Stab3Purity/B0RowOrbits.lean`](Stab3Purity/B0RowOrbits.lean) | 547 | Raw orbit rows, search trees and cardinalities |
| [`Stab3Purity/B0Signatures.lean`](Stab3Purity/B0Signatures.lean) | 215 | Distinctness and inverse lookup for row signatures |
| [`Stab3Purity/B0SymBasis.lean`](Stab3Purity/B0SymBasis.lean) | 223 | Symmetric orbit basis and disjointness |
| [`Stab3Purity/B0VertexOrbits.lean`](Stab3Purity/B0VertexOrbits.lean) | 434 | Vertex orbit sizes and stabilizer generators |
| [`Stab3Purity/B1Action.lean`](Stab3Purity/B1Action.lean) | 581 | `B1` ($N = 2{,}300$) sorted monomial basis and 9-generator $\operatorname{Stab}_{C_3}(Z_1)$ action |
| [`Stab3Purity/B1Cover000.lean`](Stab3Purity/B1Cover000.lean) | 18 | Exact certificate for covering vertices 0 through 5 |
| [`Stab3Purity/B1Cover006.lean`](Stab3Purity/B1Cover006.lean) | 18 | Exact certificate for covering vertices 6 through 11 |
| [`Stab3Purity/B1Cover012.lean`](Stab3Purity/B1Cover012.lean) | 18 | Exact certificate for covering vertices 12 through 17 |
| [`Stab3Purity/B1Cover018.lean`](Stab3Purity/B1Cover018.lean) | 18 | Exact certificate for covering vertices 18 through 23 |
| [`Stab3Purity/B1Cover024.lean`](Stab3Purity/B1Cover024.lean) | 18 | Exact certificate for covering vertices 24 through 29 |
| [`Stab3Purity/B1Cover030.lean`](Stab3Purity/B1Cover030.lean) | 18 | Exact certificate for covering vertices 30 through 35 |
| [`Stab3Purity/B1Cover036.lean`](Stab3Purity/B1Cover036.lean) | 18 | Exact certificate for covering vertices 36 through 41 |
| [`Stab3Purity/B1Cover042.lean`](Stab3Purity/B1Cover042.lean) | 15 | Exact certificate for covering vertices 42 through 44 |
| [`Stab3Purity/B1Cover045.lean`](Stab3Purity/B1Cover045.lean) | 18 | Exact certificate for covering vertices 45 through 50 |
| [`Stab3Purity/B1Cover051.lean`](Stab3Purity/B1Cover051.lean) | 18 | Exact certificate for covering vertices 51 through 56 |
| [`Stab3Purity/B1Cover057.lean`](Stab3Purity/B1Cover057.lean) | 18 | Exact certificate for covering vertices 57 through 62 |
| [`Stab3Purity/B1Cover063.lean`](Stab3Purity/B1Cover063.lean) | 18 | Exact certificate for covering vertices 63 through 68 |
| [`Stab3Purity/B1Cover069.lean`](Stab3Purity/B1Cover069.lean) | 18 | Exact certificate for covering vertices 69 through 74 |
| [`Stab3Purity/B1Cover075.lean`](Stab3Purity/B1Cover075.lean) | 18 | Exact certificate for covering vertices 75 through 80 |
| [`Stab3Purity/B1Cover081.lean`](Stab3Purity/B1Cover081.lean) | 18 | Exact certificate for covering vertices 81 through 86 |
| [`Stab3Purity/B1Cover087.lean`](Stab3Purity/B1Cover087.lean) | 14 | Exact certificate for covering vertices 87 through 88 |
| [`Stab3Purity/B1Cover089.lean`](Stab3Purity/B1Cover089.lean) | 18 | Exact certificate for covering vertices 89 through 94 |
| [`Stab3Purity/B1Cover095.lean`](Stab3Purity/B1Cover095.lean) | 18 | Exact certificate for covering vertices 95 through 100 |
| [`Stab3Purity/B1Cover101.lean`](Stab3Purity/B1Cover101.lean) | 18 | Exact certificate for covering vertices 101 through 106 |
| [`Stab3Purity/B1Cover107.lean`](Stab3Purity/B1Cover107.lean) | 18 | Exact certificate for covering vertices 107 through 112 |
| [`Stab3Purity/B1Cover113.lean`](Stab3Purity/B1Cover113.lean) | 18 | Exact certificate for covering vertices 113 through 118 |
| [`Stab3Purity/B1Cover119.lean`](Stab3Purity/B1Cover119.lean) | 18 | Exact certificate for covering vertices 119 through 124 |
| [`Stab3Purity/B1Cover125.lean`](Stab3Purity/B1Cover125.lean) | 18 | Exact certificate for covering vertices 125 through 130 |
| [`Stab3Purity/B1Cover131.lean`](Stab3Purity/B1Cover131.lean) | 14 | Exact certificate for covering vertices 131 through 132 |
| [`Stab3Purity/B1Cover133.lean`](Stab3Purity/B1Cover133.lean) | 18 | Exact certificate for covering vertices 133 through 138 |
| [`Stab3Purity/B1Cover139.lean`](Stab3Purity/B1Cover139.lean) | 18 | Exact certificate for covering vertices 139 through 144 |
| [`Stab3Purity/B1Cover145.lean`](Stab3Purity/B1Cover145.lean) | 18 | Exact certificate for covering vertices 145 through 150 |
| [`Stab3Purity/B1Cover151.lean`](Stab3Purity/B1Cover151.lean) | 18 | Exact certificate for covering vertices 151 through 156 |
| [`Stab3Purity/B1Cover157.lean`](Stab3Purity/B1Cover157.lean) | 18 | Exact certificate for covering vertices 157 through 162 |
| [`Stab3Purity/B1Cover163.lean`](Stab3Purity/B1Cover163.lean) | 18 | Exact certificate for covering vertices 163 through 168 |
| [`Stab3Purity/B1Cover169.lean`](Stab3Purity/B1Cover169.lean) | 18 | Exact certificate for covering vertices 169 through 174 |
| [`Stab3Purity/B1Cover175.lean`](Stab3Purity/B1Cover175.lean) | 13 | Exact certificate for covering vertices 175 through 175 |
| [`Stab3Purity/B1Kron.lean`](Stab3Purity/B1Kron.lean) | 152 | `B1` assembly: $P_1^2 = P_1$, $P_1 \Delta_1 = \Delta_1$, $Q_1 = R_1^2 + \varepsilon_1 P_1 + \Delta_1$, $\|\Delta_1\|_F^2 \le \varepsilon_1^2$, `B1.AvC3_Q_nonneg` |
| [`Stab3Purity/B1KronConstants.lean`](Stab3Purity/B1KronConstants.lean) | 760 | Part of the B1 certificate check |
| [`Stab3Purity/B1KronData.lean`](Stab3Purity/B1KronData.lean) | 390 | Exact Kronecker data and integer checking engine |
| [`Stab3Purity/B1Kron_0.lean`](Stab3Purity/B1Kron_0.lean) | 71 | `B1` Kronecker shard 0 (covering vertices `[0, 45)`) |
| [`Stab3Purity/B1Kron_1.lean`](Stab3Purity/B1Kron_1.lean) | 71 | `B1` Kronecker shard 1 (covering vertices `[45, 89)`) |
| [`Stab3Purity/B1Kron_2.lean`](Stab3Purity/B1Kron_2.lean) | 71 | `B1` Kronecker shard 2 (covering vertices `[89, 133)`) |
| [`Stab3Purity/B1Kron_3.lean`](Stab3Purity/B1Kron_3.lean) | 70 | `B1` Kronecker shard 3 (covering vertices `[133, 176)`) |
| [`Stab3Purity/B1LocalPhaseA.lean`](Stab3Purity/B1LocalPhaseA.lean) | 56 | Part of the B1 certificate check |
| [`Stab3Purity/B1LocalPhaseB.lean`](Stab3Purity/B1LocalPhaseB.lean) | 47 | Part of the B1 certificate check |
| [`Stab3Purity/B1Orbits.lean`](Stab3Purity/B1Orbits.lean) | 572 | Representatives, covering pairs and the averaged expansion |
| [`Stab3Purity/B1PackedChecks.lean`](Stab3Purity/B1PackedChecks.lean) | 375 | Part of the B1 certificate check |
| [`Stab3Purity/B1PackedRows.lean`](Stab3Purity/B1PackedRows.lean) | 384 | Part of the B1 certificate check |
| [`Stab3Purity/B1Phase.lean`](Stab3Purity/B1Phase.lean) | 166 | Local signs and packed row signatures |
| [`Stab3Purity/B1RawSigA.lean`](Stab3Purity/B1RawSigA.lean) | 55 | Part of the B1 certificate check |
| [`Stab3Purity/B1RowChecksA.lean`](Stab3Purity/B1RowChecksA.lean) | 55 | Part of the B1 certificate check |
| [`Stab3Purity/B1RowChecksB.lean`](Stab3Purity/B1RowChecksB.lean) | 55 | Part of the B1 certificate check |
| [`Stab3Purity/B1RowData.lean`](Stab3Purity/B1RowData.lean) | 352 | Part of the B1 certificate check |
| [`Stab3Purity/B1RowOrbits.lean`](Stab3Purity/B1RowOrbits.lean) | 457 | Raw orbit rows, search trees and cardinalities |
| [`Stab3Purity/B1Signatures.lean`](Stab3Purity/B1Signatures.lean) | 303 | Distinctness and inverse lookup for row signatures |
| [`Stab3Purity/B1SymBasis.lean`](Stab3Purity/B1SymBasis.lean) | 263 | Symmetric orbit basis and disjointness |
| [`Stab3Purity/B1VertexOrbits.lean`](Stab3Purity/B1VertexOrbits.lean) | 566 | Vertex orbit sizes and stabilizer generators |
| [`Stab3Purity/CliffordGenerators.lean`](Stab3Purity/CliffordGenerators.lean) | 448 | Generator inverses, symplectic action and vertex tables |
| [`Stab3Purity/CliffordGroup.lean`](Stab3Purity/CliffordGroup.lean) | 331 | Group averaging and monomial orbit identities |
| [`Stab3Purity/CliffordOrbits.lean`](Stab3Purity/CliffordOrbits.lean) | 1,261 | `251` canonical $C_3$-orbits, radix verification of $-\operatorname{Av}_{C_3}[P_8]$ and all `37` sphere multipliers |
| [`Stab3Purity/CommutantEngine.lean`](Stab3Purity/CommutantEngine.lean) | 1,843 | Pure-kernel `NatTree8`/`Tree8`, `pairSigNat` orbit-disjointness invariants, `AvC3` commutant lift |
| [`Stab3Purity/Defs.lean`](Stab3Purity/Defs.lean) | 44 | Core definitions (`pauli1`, `pauli3`, `signedPauli3`, `StabilizerStates3`) matching `Challenge.lean` |
| [`Stab3Purity/KronShift.lean`](Stab3Purity/KronShift.lean) | 311 | Binary exponentiation and exact Kronecker-shifted dot products using precomputed powers of two (`kronShiftDotFast`) |
| [`Stab3Purity/KroneckerCommutant.lean`](Stab3Purity/KroneckerCommutant.lean) | 365 | Abstract `SignedPermAction`, `IsEquivMat`, Jordan-projector + Frobenius PSD lemma (`quadForm_nonneg_of_sqrt_frob`) |
| [`Stab3Purity/OrbitMatrices.lean`](Stab3Purity/OrbitMatrices.lean) | 27 | Matrix entry and transpose formulas polymorphic in both index types |
| [`Stab3Purity/PauliAlgebra.lean`](Stab3Purity/PauliAlgebra.lean) | 730 | Binary range checks, Pauli multiplication and signed products |
| [`Stab3Purity/PauliBloch.lean`](Stab3Purity/PauliBloch.lean) | 661 | Bloch representation, separation and positivity for zero-sum octets |
| [`Stab3Purity/Proof.lean`](Stab3Purity/Proof.lean) | 246 | Exact 251-orbit integer identity combining `B0`, `63 * B1`, and `37` sphere multipliers → `stab3_purity_threshold` |
| [`Stab3Purity/Stab1080.lean`](Stab3Purity/Stab1080.lean) | 1,460 | Stabilizer bases, the 1,080 vertices and the sharpness proof |
| [`Stab3Purity/VertexAction.lean`](Stab3Purity/VertexAction.lean) | 539 | Vertex injectivity, permutation action and transitivity |
| [`Stab3Purity/VertexChecksA.lean`](Stab3Purity/VertexChecksA.lean) | 23 | Stabilizer permutations for generators 0 through 5 |
| [`Stab3Purity/VertexChecksB.lean`](Stab3Purity/VertexChecksB.lean) | 23 | Stabilizer permutations for generators 6 through 11 |
| [`Solution.lean`](Solution.lean) | 28 | Public export wrapper matching `Challenge.lean` exact typeclass instances (`Stab3Purity.Defs` + private proof imports) |

## Provenance & Related Work

- **Prior literature & problem formulation:** The purity threshold conjecture for $n$-qubit stabilizer states (Conjecture 1, with $n = 3$ giving threshold $\frac{2}{15}$) was posed by Z. Liu, T. Haug, Q. Ye, Z.-W. Liu, and I. Roth, *Triangle Criterion: a mixed-state magic criterion with applications in distillation and detection*, *PRX Quantum* **7**, 033016 (2026), `arXiv:2512.16777`, with further geometric analysis in Z. Liu and Z.-W. Liu, *On the geometry, typicality, and detectability of quantum magic*, `arXiv:2609.03944` (2026), and listed as Open Quantum Problem E29.
- **Certificate and formalization.** Lance Skarada developed this certificate and proof with Google Antigravity and Gemini. The maintenance revision used OpenAI Codex with a separate Gemini review of the dimension parameters. It separates Pauli algebra, generator checks and the matrix identities shared by the two orbit blocks. The two exported theorem statements are unchanged.
