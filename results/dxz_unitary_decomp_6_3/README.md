# DXZ Unitary Matrix Decomposition for $n = 6$ with Three $2 \times 2$ Blocks

Every complex unitary matrix of order six factors as $U=DXZ$ with all three factors unitary. Both $D$ and $Z$ are block diagonal on the three consecutive pairs of coordinates. Each block row and each block column of $X$ sums to $I_2$. The normalized Lean theorem also sets the leading block of Z equal to the identity $I_2$, as required in [De Vos, Idel and De Baerdemacker, Section 2, Conjecture 1](https://arxiv.org/pdf/2112.00226#page=2) for this block size and count.

The [proof of normalization](DxzUnitaryDecomp63/Normalization.lean) starts from the factorization in the [earlier order-six package](https://github.com/lskarada/math-proofs/tree/b3d6efce0ddc09d79d05053c76ac756a2fc50308/results/dxz_unitary_decomp_6_3). With $W=Z_{11}$ and $B=\operatorname{diag}(W,W,W)$, the new factors are $DB$, $B^*XB$ and $B^*Z$. The product stays fixed, and each block sum of the middle factor becomes $W^*I_2W=I_2$.

- **Statement specification (49 lines, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Full mathematical writeup & proof details:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (9 modules under [`DxzUnitaryDecomp63/`](DxzUnitaryDecomp63/))

## Formal ↔ Informal Statement Bridge (`Challenge.lean`)

In [`Challenge.lean`](Challenge.lean):
- `DxzUnitaryDecomp63.blockIdx a r` maps block index `a : Fin 3` and intra-block index `r : Fin 2` to `2 * a + r : Fin 6`, partitioning $6 \times 6$ matrices into a $3 \times 3$ grid of $2 \times 2$ blocks.
- `DxzUnitaryDecomp63.IsBlockDiag2 M` states that every off-diagonal $2 \times 2$ block vanishes (`a ≠ b → M (blockIdx a r) (blockIdx b s) = 0`), i.e., $M = \operatorname{diag}(M_1, M_2, M_3)$ with $M_a \in M_2(\mathbb{C})$.
- `DxzUnitaryDecomp63.IsBlockBistochastic2 X` states that the three $2 \times 2$ blocks along every block row and every block column sum to $I_2$: $\sum_{b=0}^2 X_{ab} = I_2$ and $\sum_{a=0}^2 X_{ab} = I_2$.

| Lean Declaration (`Challenge.lean`) | Informal Mathematical Statement |
| :--- | :--- |
| `DxzUnitaryDecomp63.dxz_unitary_decomp_6_3` | For every $U \in U(6)$ (`U ∈ Matrix.unitaryGroup (Fin 6) ℂ`), there exist $D, X, Z \in U(6)$ with `IsBlockDiag2 D`, `IsBlockDiag2 Z`, `IsBlockBistochastic2 X`, and $U = D X Z$. |
| `DxzUnitaryDecomp63.dxz_unitary_decomp_6_3_normalized` | The same conclusion with $Z_{11}=I_2$. The indices `blockIdx 0 r` and `blockIdx 0 s` address the four entries of that block in Lean. |

## Local Verification

`Challenge.lean` contains 2 intentional specification holes. `Solution.lean` exports both proofs. The [sanity checks](DxzUnitaryDecomp63/Sanity.lean) include normalized decompositions of $I_6$, $-I_6$ and a cyclic block shift. They also show that the zero matrix cannot admit such a decomposition.

Use Lean `v4.36.0` with the pinned dependencies and a Linux comparator environment supporting bubblewrap.

```sh
lake build Challenge Solution
lake comparator --config=comparator.json --paranoid
```

## Module Map

| File | Lines | Role |
| :--- | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 49 | Standalone statement surface (`3` definitions, `2` theorems, zero local imports) |
| [`DxzUnitaryDecomp63/Defs.lean`](DxzUnitaryDecomp63/Defs.lean) | 22 | Definitions of `blockIdx`, `IsBlockDiag2`, and `IsBlockBistochastic2` |
| [`DxzUnitaryDecomp63/Kramers.lean`](DxzUnitaryDecomp63/Kramers.lean) | 1,306 | Vector-block reformulation, quaternionic operator $T_U(\phi, \psi)$, and Kramers degeneracy $K_\phi^2 = -I_6$ |
| [`DxzUnitaryDecomp63/Eigenphases.lean`](DxzUnitaryDecomp63/Eigenphases.lean) | 1,403 | Continuous periodic eigenphase lifts and derivatives along lines |
| [`DxzUnitaryDecomp63/HellmannFeynman.lean`](DxzUnitaryDecomp63/HellmannFeynman.lean) | 753 | Eigenphase variation and the block norm identities |
| [`DxzUnitaryDecomp63/SymplecticCharts.lean`](DxzUnitaryDecomp63/SymplecticCharts.lean) | 949 | Translated Cayley charts and quaternionic lines |
| [`DxzUnitaryDecomp63/Density.lean`](DxzUnitaryDecomp63/Density.lean) | 1,413 | Images of null sets in local coordinates and density of the regular locus |
| [`DxzUnitaryDecomp63/Proof.lean`](DxzUnitaryDecomp63/Proof.lean) | 130 | Compactness closure from dense $G$ to all $U \in U(6)$ |
| [`DxzUnitaryDecomp63/Sanity.lean`](DxzUnitaryDecomp63/Sanity.lean) | 307 | Indexing, explicit normalized examples and checks on the hypotheses |
| [`DxzUnitaryDecomp63/Normalization.lean`](DxzUnitaryDecomp63/Normalization.lean) | 117 | Simultaneous block conjugation and normalization of $Z_{11}$ |
| [`Solution.lean`](Solution.lean) | 37 | Thin public export matching `Challenge.lean` |

## Provenance & Related Work

- **Source problem.** Alexis De Vos, Martin Idel, and Stijn De Baerdemacker, *Conjectured DXZ decompositions of a unitary matrix*, `arXiv:2112.00226`, *Linear Algebra and its Applications* 652, pp. 196–212 (2022), DOI `10.1016/j.laa.2022.07.012`.
- [Jaime Nistal, *The block DXZ conjecture for unitary matrices*, Theorem 1](https://aixiv.online/pdf/2612.05106v1#page=1) claims the normalized factorization for every divisor of the matrix order. The [December 15, 2026 preprint](https://aixiv.online/abs/2612.05106) includes both statements here by taking $m=2$ and $q=3$. Nistal uses Lagrangian intersections on a Grassmannian and discloses that the preprint has not undergone human specialist review. The order-six Lean proof uses paired eigenphases and a block change of basis. It makes no claim about the general case.
- The scalar case is treated by [Idel and Wolf](https://arxiv.org/abs/1408.5728) and the two-block case by [Führ and Rzeszotnik, Theorem 8.1](https://arxiv.org/pdf/1506.06738#page=13).
- Both Lean declarations concern three blocks of order two. Other block sizes and counts are outside their scope.
- **AI disclosure:** Proof discovery, symbolic/numerical checking, and Lean 4 formalization were carried out by Lance Skarada with assistance from Google Antigravity / Gemini and OpenAI Codex. Comparator checks the proofs exported by [`Solution.lean`](Solution.lean) against the statements in [`Challenge.lean`](Challenge.lean).
