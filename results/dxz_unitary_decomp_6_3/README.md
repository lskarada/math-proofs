# DXZ Unitary Matrix Decomposition for $n = 6$ with Three $2 \times 2$ Blocks

Three blocks of size two. Lean proves the factorization with the leading block of Z free. The writeup derives the additional normalization in [Conjecture 1](https://arxiv.org/pdf/2112.00226#page=2).

[Conjecture 1 in §2](https://arxiv.org/pdf/2112.00226#page=2) also fixes $Z_{11}=I_2$. The Lean conclusion leaves this block free. To recover the normalization in ordinary mathematics, take $W=Z_{11}$, $B=\operatorname{diag}(W,W,W)$ and replace $(D,X,Z)$ by $(DB,B^*XB,B^*Z)$. Each diagonal block of the unitary $Z$ is unitary. The product is unchanged, each block sum of the middle factor becomes $W^*I_2W=I_2$, and the initial block of the last factor becomes $I_2$. This normalization is outside the stated Lean conclusion. See also §§6–7 for the biunitary-vector argument and normalization, and [Führ and Rzeszotnik, Theorem 8.1](https://arxiv.org/pdf/1506.06738#page=13) for the two-block case.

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

The verification results in this section refer to the [earlier public snapshot](https://github.com/lskarada/math-proofs/tree/4a53e66212feefc057ff83d08800131592354c10/results/dxz_unitary_decomp_6_3). Check the current files before relying on them.

No `sorry`, `native_decide`, `bv_decide`, or custom axioms appear in `Solution.lean` or `DxzUnitaryDecomp63/*.lean` (`Challenge.lean` holds only the 1 intentional specification hole matched by `comparator.json`). All modules build on Lean `v4.36.0` with zero warnings, include block-indexing, known-case ($I_6, -I_6$, block shift), and non-triviality checks in [`DxzUnitaryDecomp63/Sanity.lean`](DxzUnitaryDecomp63/Sanity.lean), and passed `lake comparator --config=comparator.json --paranoid` across **5 distinct Lean 4 kernels in 6 Linux `bwrap` checks** (`Lean paranoid`, `lean4lean` [`51,787` decls], `nanoda`, `con-leche --verified` [`51,786` decls], `con-ron --verified` [`51,786` decls], `Lean default`; cold wall `4m 12s`, peak cgroup RAM `13.37 GB`, consumer check `PASS`, axioms strictly `[propext, Quot.sound, Classical.choice]`).

## Module Map

| File | Lines | Role |
| :--- | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 35 | Standalone statement surface (`3` definitions, `1` theorem, zero local imports) |
| [`DxzUnitaryDecomp63/Defs.lean`](DxzUnitaryDecomp63/Defs.lean) | 22 | Definitions of `blockIdx`, `IsBlockDiag2`, and `IsBlockBistochastic2` |
| [`DxzUnitaryDecomp63/Kramers.lean`](DxzUnitaryDecomp63/Kramers.lean) | 1,306 | Vector-block reformulation, quaternionic operator $T_U(\phi, \psi)$, and Kramers degeneracy $K_\phi^2 = -I_6$ |
| [`DxzUnitaryDecomp63/Eigenphases.lean`](DxzUnitaryDecomp63/Eigenphases.lean) | 1,403 | Continuous periodic eigenphase lifts and derivatives along lines |
| [`DxzUnitaryDecomp63/HellmannFeynman.lean`](DxzUnitaryDecomp63/HellmannFeynman.lean) | 753 | Eigenphase variation and the block norm identities |
| [`DxzUnitaryDecomp63/SymplecticCharts.lean`](DxzUnitaryDecomp63/SymplecticCharts.lean) | 949 | Translated Cayley charts and quaternionic lines |
| [`DxzUnitaryDecomp63/Density.lean`](DxzUnitaryDecomp63/Density.lean) | 1,413 | Images of null sets in local coordinates and density of the regular locus |
| [`DxzUnitaryDecomp63/Proof.lean`](DxzUnitaryDecomp63/Proof.lean) | 130 | Compactness closure from dense $G$ to all $U \in U(6)$ |
| [`DxzUnitaryDecomp63/Sanity.lean`](DxzUnitaryDecomp63/Sanity.lean) | 238 | Indexing bijection, known unitary cases, and `target_not_trivial` |
| [`Solution.lean`](Solution.lean) | 22 | Thin public export matching `Challenge.lean` |

## Provenance & Related Work

- **Original open problem:** Alexis De Vos, Martin Idel, and Stijn De Baerdemacker, *Conjectured DXZ decompositions of a unitary matrix*, `arXiv:2112.00226`, *Linear Algebra and its Applications* 652, pp. 196–212 (2022), DOI `10.1016/j.laa.2022.07.012`.
- The scalar case is treated by [Idel and Wolf](https://arxiv.org/abs/1408.5728) and the two-block case by [Führ and Rzeszotnik, Theorem 8.1](https://arxiv.org/pdf/1506.06738#page=13).
- The Lean declaration concerns three blocks of order two. It makes no assertion for other block sizes or counts.
- **AI disclosure:** Proof discovery, symbolic/numerical checking, and Lean 4 formalization were carried out by Lance Skarada with assistance from Google Antigravity / Gemini. Comparator checks the proofs exported by [`Solution.lean`](Solution.lean) against the statements in [`Challenge.lean`](Challenge.lean).
