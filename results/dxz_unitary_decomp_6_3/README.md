# DXZ Unitary Matrix Decomposition for $n = 6$ with Three $2 \times 2$ Blocks

Pure-kernel Lean 4 (`v4.36.0`) formalization proving the $n = 6$, three $2 \times 2$-block case ($r = 3$ blocks of size $m = 2$ in the notation $n = r m$ of De Vos–Idel–De Baerdemacker, *Linear Algebra and its Applications* 652, 2022, `arXiv:2112.00226`, §9): every $6 \times 6$ unitary matrix $U \in U(6)$ factors as $U = D X Z$, where $D, Z \in U(6)$ are $2 \times 2$ block-diagonal and $X \in U(6)$ is $2 \times 2$ block-bistochastic.

- **Statement specification (35 lines, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Full mathematical writeup & proof details:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (8 modules under [`DxzUnitaryDecomp63/`](DxzUnitaryDecomp63/))

## Formal ↔ Informal Statement Bridge (`Challenge.lean`)

In [`Challenge.lean`](Challenge.lean):
- `DxzUnitaryDecomp63.blockIdx a r` maps block index `a : Fin 3` and intra-block index `r : Fin 2` to `2 * a + r : Fin 6`, partitioning $6 \times 6$ matrices into a $3 \times 3$ grid of $2 \times 2$ blocks.
- `DxzUnitaryDecomp63.IsBlockDiag2 M` states that every off-diagonal $2 \times 2$ block vanishes (`a ≠ b → M (blockIdx a r) (blockIdx b s) = 0`), i.e., $M = \operatorname{diag}(M_1, M_2, M_3)$ with $M_a \in M_2(\mathbb{C})$.
- `DxzUnitaryDecomp63.IsBlockBistochastic2 X` states that the three $2 \times 2$ blocks along every block row and every block column sum to $I_2$: $\sum_{b=0}^2 X_{ab} = I_2$ and $\sum_{a=0}^2 X_{ab} = I_2$.

| Lean Declaration (`Challenge.lean`) | Informal Mathematical Statement |
| :--- | :--- |
| `DxzUnitaryDecomp63.dxz_unitary_decomp_6_3` | For every $U \in U(6)$ (`U ∈ Matrix.unitaryGroup (Fin 6) ℂ`), there exist $D, X, Z \in U(6)$ with `IsBlockDiag2 D`, `IsBlockDiag2 Z`, `IsBlockBistochastic2 X`, and $U = D X Z$. |

## Local Verification

No `sorry`, `native_decide`, `bv_decide`, or custom axioms appear in `Solution.lean` or `DxzUnitaryDecomp63/*.lean` (`Challenge.lean` holds only the 1 intentional specification hole matched by `comparator.json`). All modules build on Lean `v4.36.0` with zero warnings, include block-indexing, known-case ($I_6, -I_6$, block shift), and non-triviality checks in [`DxzUnitaryDecomp63/Sanity.lean`](DxzUnitaryDecomp63/Sanity.lean), and passed `lake comparator --config=comparator.json --paranoid` across **5 distinct Lean 4 kernels in 6 Linux `bwrap` checks** (`Lean paranoid`, `lean4lean` [`51,787` decls], `nanoda`, `con-leche --verified` [`51,786` decls], `con-ron --verified` [`51,786` decls], `Lean default`; cold wall `4m 12s`, peak cgroup RAM `13.37 GB`, consumer check `PASS`, axioms strictly `[propext, Quot.sound, Classical.choice]`).

## Module Map

| File | Lines | Role |
| :--- | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 35 | Standalone statement surface (`3` definitions, `1` theorem, zero local imports) |
| [`DxzUnitaryDecomp63/Defs.lean`](DxzUnitaryDecomp63/Defs.lean) | 22 | Definitions of `blockIdx`, `IsBlockDiag2`, and `IsBlockBistochastic2` |
| [`DxzUnitaryDecomp63/Kramers.lean`](DxzUnitaryDecomp63/Kramers.lean) | 1,306 | Vector-block reformulation, quaternionic operator $T_U(\phi, \psi)$, and Kramers degeneracy $K_\phi^2 = -I_6$ |
| [`DxzUnitaryDecomp63/Eigenphases.lean`](DxzUnitaryDecomp63/Eigenphases.lean) | 1,403 | Newton identity for constant $\lambda_1\lambda_2\lambda_3$ and globally smooth eigenphases $F_1 < F_2 < F_3$ on the 4-torus |
| [`DxzUnitaryDecomp63/HellmannFeynman.lean`](DxzUnitaryDecomp63/HellmannFeynman.lean) | 753 | Polynomial spectral projection $P_2$, degenerate Hellmann–Feynman differential $dF_2$, and existence on non-degenerate $G$ |
| [`DxzUnitaryDecomp63/SymplecticCharts.lean`](DxzUnitaryDecomp63/SymplecticCharts.lean) | 949 | Surjectivity of $\exp : \mathfrak{sp}(3) \to \operatorname{Sp}(3)$ ($\dim_\mathbb{R} = 21$) and smooth $\mathbb{H}P^2$ charts $Q(z, w) \in \operatorname{Sp}(3)$ |
| [`DxzUnitaryDecomp63/Density.lean`](DxzUnitaryDecomp63/Density.lean) | 1,413 | Three $C^\infty$ maps $\Psi_j : \mathbb{R}^{35} \to U(6)$ covering $U(6) \setminus G$, subcube measure-zero bound, and density of $G$ |
| [`DxzUnitaryDecomp63/Proof.lean`](DxzUnitaryDecomp63/Proof.lean) | 130 | Compactness closure from dense $G$ to all $U \in U(6)$ |
| [`DxzUnitaryDecomp63/Sanity.lean`](DxzUnitaryDecomp63/Sanity.lean) | 238 | Indexing bijection, known unitary cases, and `target_not_trivial` |
| [`Solution.lean`](Solution.lean) | 22 | Thin public export matching `Challenge.lean` |

## Provenance & Related Work

- **Original open problem:** Alexis De Vos, Martin Idel, and Stijn De Baerdemacker, *Conjectured DXZ decompositions of a unitary matrix*, `arXiv:2112.00226`, *Linear Algebra and its Applications* 652, pp. 196–212 (2022), DOI `10.1016/j.laa.2022.07.012`.
- **Prior resolved cases distinguished (in De Vos–Idel–De Baerdemacker's notation $n = r m$, with $r$ blocks of size $m \times m$):** The scalar ($1 \times 1$-block) case $m = 1, r = n$ was proved by M. Idel and M. M. Wolf, *Sinkhorn normal form for unitary matrices*, *Linear Algebra Appl.* 471, pp. 76–84 (2015), `arXiv:1408.5728`. The two-block case $r = 2$ (for all even $n = 2m$, hence $m = 3$ at $n = 6$) was proved by H. Führ and Z. Rzeszotnik, *A note on factoring unitary matrices*, *Linear Algebra Appl.* 547, pp. 32–44 (2018), `doi:10.1016/j.laa.2018.02.017`.
- **Original contribution & scope:** Resolves the $n = 6$, three $2 \times 2$-block case ($r = 3$ blocks of size $m = 2$ in De Vos et al.'s notation; note the folder slug `dxz_unitary_decomp_6_3` indexes by $(n, r) = (6, 3)$) via an elementary quaternionic Kramers-spectral reduction, degenerate Hellmann–Feynman optimization of the middle eigenphase $F_2$ on the compact 4-torus, and CSE codimension-5 density of the non-degenerate set $G \subseteq U(6)$ ($\dim \mathbb{R}^{35} < 36 = \dim U(6)$), formalized end-to-end in pure-kernel Lean 4 (`v4.36.0`). General orders $n = r m$ with $r \ge 3$ and $m \ge 2$ beyond $(n = 6, r = 3, m = 2)$ remain open.
- **AI disclosure:** Proof discovery, symbolic/numerical checking, and Lean 4 formalization were carried out by Lance Skarada with assistance from Google Antigravity / Gemini; the theorem is machine-checked directly from [`Challenge.lean`](Challenge.lean).
