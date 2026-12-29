# DXZ Unitary Matrix Decomposition for $n = 6$ with Three $2 \times 2$ Blocks

We treat [De Vos, Idel and De Baerdemacker, Conjecture 1 in Section 2](https://arxiv.org/pdf/2112.00226#page=2) for three blocks of size two. The Lean proof obtains an unrestricted factorization and then makes the leading block of Z the identity. The construction follows the [earlier order-six argument](https://github.com/lskarada/math-proofs/tree/b3d6efce0ddc09d79d05053c76ac756a2fc50308/results/dxz_unitary_decomp_6_3) and the normalization in Sections 6–7 of the source paper.

**Author:** Lance Skarada  
**Formalization.** [Statement](Challenge.lean) and [Lean proof](Solution.lean). See the [verification notes](README.md) for version details.

---

## 1. Theorem Statement

Let $\Omega_2 := \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in U(2)$ and $\Omega := \operatorname{diag}(\Omega_2, \Omega_2, \Omega_2) \in U(6)$. Partition $6 \times 6$ complex matrices into a $3 \times 3$ grid of $2 \times 2$ blocks via $\operatorname{blockIdx}(a, r) = 2a + r$.

**Theorem (`dxz_unitary_decomp_6_3` — unnormalized factorization for $n = 6$, $r = 3$ blocks of size $m = 2$):**
For every unitary matrix $U \in U(6)$, there exist unitary matrices $D, X, Z \in U(6)$ such that $U = D X Z$, where $D = \operatorname{diag}(D_1, D_2, D_3)$ and $Z = \operatorname{diag}(Z_1, Z_2, Z_3)$ are $2 \times 2$ block-diagonal ($D_a, Z_b \in U(2)$), and $X$ is $2 \times 2$ block-bistochastic:
$$\sum_{b=1}^3 X_{ab} = I_2 \quad (\forall a \in \{1, 2, 3\}), \qquad \sum_{a=1}^3 X_{ab} = I_2 \quad (\forall b \in \{1, 2, 3\}).$$

**Normalized theorem (`dxz_unitary_decomp_6_3_normalized`).** All the preceding conditions hold simultaneously with $Z_1=I_2$. We write $Z_1=Z_{11}$ for the full first diagonal block, indexed by the pair $(0,0)$ in Lean.

---

## 2. Proof Overview (Five Modular Lemmas)

### Lemma 1: Vector-Block Reformulation (`Kramers.lean`)
A matrix $U \in U(6)$ admits a $(6, 3)$ DXZ decomposition if and only if there exist $W_1, W_2, W_3 \in U(2)$ and $D_1, D_2, D_3 \in U(2)$ such that $U [W_1; W_2; W_3] = [D_1; D_2; D_3]$ as $6 \times 2$ matrices. Indeed, with $J := \frac{1}{\sqrt{3}}[I_2; I_2; I_2]$, setting $D = \operatorname{diag}(D_1, D_2, D_3)$, $Z = \operatorname{diag}(W_1^*, W_2^*, W_3^*)$, and $X = D^* U Z^*$ yields $X J = J$ and (by unitarity of $X$) $J^* X = J^*$.

### Lemma 2: Quaternionic Reduction & Kramers Degeneracy (`Kramers.lean`)
Set $U^\# := -\Omega \overline{U} \Omega \in U(6)$, $\Phi(\phi) := \operatorname{diag}(e^{i\phi_1} I_2, e^{i\phi_2} I_2, e^{i\phi_3} I_2)$, and $\Psi(\psi) := \operatorname{diag}(e^{i\psi_1} I_2, e^{i\psi_2} I_2, e^{i\psi_3} I_2)$. Define the unitary family and anti-linear isometry
$$T_U(\phi, \psi) := U^* \Psi(\psi) U^\# \Phi(\phi)^* \in U(6), \qquad K_\phi(v) := \Phi(\phi)\Omega \overline{v}.$$
Then:
1. $K_\phi^2 = -I_6$ and $\langle v, K_\phi(v) \rangle = 0$ for all $v \in \mathbb{C}^6$.
2. If $T_U(\phi, \psi) u = \lambda u$, then $U K_\phi(u) = \overline{\lambda} K_\psi(U u)$ and $T_U(\phi, \psi) K_\phi(u) = \lambda K_\phi(u)$. Thus every eigenspace is $K_\phi$-invariant of even complex dimension, and the 6 eigenvalues of $T_U(\phi, \psi)$ come in 3 Kramers pairs $(\lambda_1, \lambda_1, \lambda_2, \lambda_2, \lambda_3, \lambda_3)$.
3. If a unit eigenvector $u$ satisfies $\|u_b\|_2^2 = 1/3$ ($b = 1, 2, 3$) and $\|(U u)_a\|_2^2 = 1/3$ ($a = 1, 2, 3$), then $W_b := \sqrt{3}[u_b, e^{i\phi_b}\Omega_2 \overline{u_b}] \in U(2)$ and $D_a := \sqrt{3}[(U u)_a, \overline{\lambda} e^{i\psi_a}\Omega_2 \overline{(U u)_a}] \in U(2)$ satisfy $U[W_1; W_2; W_3] = [D_1; D_2; D_3]$, yielding a DXZ decomposition by Lemma 1.

### Lemma 3. Eigenphases on the regular locus

Subtract the respective phase means $\bar\phi$ and $\bar\psi$ from the two triples. This multiplies $T_U$ by $e^{i(\bar\phi-\bar\psi)}$, so its eigenspaces and collisions are unchanged. We now take both triples to have sum zero and use coordinates $(s,t,-s-t)$ independently for each triple, as in `Eigenphases.lean`. Then $\det\Phi=\det\Psi=1$ and $\det T_U=(\overline{\det U})^2$.

Let $G$ consist of the unitaries for which the three paired eigenvalues remain distinct for every choice of phases. On $G$ each distinct eigenvalue occurs twice. For fixed $U$, the square of the product of the three distinct eigenvalues equals this constant determinant, so continuity fixes the product on the connected phase parameter space. After a common rotation, order the three lifts with sum zero and span less than $2\pi$. The Lean argument in `Eigenphases.lean` constructs continuous periodic lifts. Only the derivatives along parameter lines are needed.

### Lemma 4. Equal block norms

At an extremum of the middle lift on a period cell, its line derivatives vanish. The two independent zero-sum variations of $\phi$ give equality of the three squared input block norms by the Hellmann–Feynman formula. The two variations of $\psi$ do the same for the output blocks. With unit normalization these squared norms are $1/3$ on all three blocks of each vector. Pairing with the quaternionic partner and rescaling produces the unitary blocks in Lemma 1.

### Lemma 5. Density

The exceptional locus allows a repeated eigenphase. Write $D_\phi=\operatorname{diag}(e^{i\phi_b/2}I_2)$ and $D_\psi=\operatorname{diag}(e^{-i\psi_a/2}I_2)$. For $V=D_\psi U D_\phi$, the eigenspaces of $V^*V^\#=D_\phi^*T_U D_\phi$ are invariant under the fixed quaternionic structure. A collision gives a quaternionic plane and line, with an arbitrary such splitting in the scalar case. The line has three coordinate charts, each with eight real parameters. The remaining freedom uses translated Cayley charts on the compact symplectic group (21 parameters), two phases and four torus parameters. Thus each chart uses 35 parameters. In local Cayley coordinates on the 36-dimensional unitary group the exceptional set is covered by differentiable images of null hyperplanes. This gives empty interior and density of the regular locus. The detailed constructions are in `SymplecticCharts.lean` and `Density.lean`.

### Closing All $U \in U(6)$ (`Proof.lean`)
For any $U \in U(6)$, density of $G$ gives a sequence $U_r \in G$ with $U_r \to U$ and decompositions $U_r = D^{(r)} X^{(r)} Z^{(r)}$ inside the compact subset $\{(D, X, Z) \in U(6)^3 : \operatorname{IsBlockDiag2}(D),\, \operatorname{IsBlockDiag2}(Z),\, \operatorname{IsBlockBistochastic2}(X)\}$. Passing to a convergent subsequence gives $U = D X Z$. This proves the unrestricted factorization.

### Fixing the leading block of Z ([`Normalization.lean`](DxzUnitaryDecomp63/Normalization.lean))

Write $W=Z_{11}$. The first diagonal blocks of $Z^*Z$ and $ZZ^*$ are $W^*W$ and $WW^*$ because the other blocks in the first row and column vanish. Thus $W$ is unitary. Put $B=\operatorname{diag}(W,W,W)$ and form
$$D'=DB,\qquad X'=B^*XB,\qquad Z'=B^*Z.$$
All factors are unitary. Both exterior factors are block diagonal, and $Z'_{11}=W^*W=I_2$. Their product satisfies $D'X'Z'=D(BB^*)X(BB^*)Z=U$.

For every $a,b$, the block $X'_{ab}$ equals $W^*X_{ab}W$. Summing over either index carries the corresponding sum $I_2$ to $W^*I_2W=I_2$. This proves the normalized theorem. $\blacksquare$

---

## 3. Provenance & Related Work

- **Source problem:** A. De Vos, M. Idel, and S. De Baerdemacker, *Linear Algebra Appl.* 652, pp. 196–212 (2022), `arXiv:2112.00226`.
- [Jaime Nistal, *The block DXZ conjecture for unitary matrices*, Theorem 1](https://aixiv.online/pdf/2612.05106v1#page=1) claims the normalized factorization for every divisor of the matrix order. The [December 15, 2026 preprint](https://aixiv.online/abs/2612.05106) includes both statements here by taking $m=2$ and $q=3$. Nistal uses Lagrangian intersections on a Grassmannian and discloses that the preprint has not undergone human specialist review. The order-six Lean proof uses paired eigenphases and a block change of basis. It makes no claim about the general case.
- The scalar case is treated by [Idel and Wolf](https://arxiv.org/abs/1408.5728) and the two-block case by [Führ and Rzeszotnik, Theorem 8.1](https://arxiv.org/pdf/1506.06738#page=13).
- The two declarations in [`Challenge.lean`](Challenge.lean) are proved in [`Solution.lean`](Solution.lean). The [module map](README.md#module-map) identifies the steps used by each proof.
