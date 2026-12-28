# DXZ Unitary Matrix Decomposition for $n = 6$ with Three $2 \times 2$ Blocks

[Conjecture 1 in §2](https://arxiv.org/pdf/2112.00226#page=2) also fixes $Z_{11}=I_2$. The Lean conclusion leaves this block free. To recover the normalization in ordinary mathematics, take $W=Z_{11}$, $B=\operatorname{diag}(W,W,W)$ and replace $(D,X,Z)$ by $(DB,B^*XB,B^*Z)$. Each diagonal block of the unitary $Z$ is unitary. The product is unchanged, each block sum of the middle factor becomes $W^*I_2W=I_2$, and the initial block of the last factor becomes $I_2$. This normalization is outside the stated Lean conclusion. See also §§6–7 for the biunitary-vector argument and normalization, and [Führ and Rzeszotnik, Theorem 8.1](https://arxiv.org/pdf/1506.06738#page=13) for the two-block case.

**Author:** Lance Skarada  
**Formalization.** [Statement](Challenge.lean) and [Lean proof](Solution.lean). See the [verification notes](README.md) for version details.

---

## 1. Theorem Statement

Let $\Omega_2 := \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in U(2)$ and $\Omega := \operatorname{diag}(\Omega_2, \Omega_2, \Omega_2) \in U(6)$. Partition $6 \times 6$ complex matrices into a $3 \times 3$ grid of $2 \times 2$ blocks via $\operatorname{blockIdx}(a, r) = 2a + r$.

**Theorem (`dxz_unitary_decomp_6_3` — unnormalized factorization for $n = 6$, $r = 3$ blocks of size $m = 2$):**
For every unitary matrix $U \in U(6)$, there exist unitary matrices $D, X, Z \in U(6)$ such that $U = D X Z$, where $D = \operatorname{diag}(D_1, D_2, D_3)$ and $Z = \operatorname{diag}(Z_1, Z_2, Z_3)$ are $2 \times 2$ block-diagonal ($D_a, Z_b \in U(2)$), and $X$ is $2 \times 2$ block-bistochastic:
$$\sum_{b=1}^3 X_{ab} = I_2 \quad (\forall a \in \{1, 2, 3\}), \qquad \sum_{a=1}^3 X_{ab} = I_2 \quad (\forall b \in \{1, 2, 3\}).$$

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
For any $U \in U(6)$, density of $G$ gives a sequence $U_r \in G$ with $U_r \to U$ and decompositions $U_r = D^{(r)} X^{(r)} Z^{(r)}$ inside the compact subset $\{(D, X, Z) \in U(6)^3 : \operatorname{IsBlockDiag2}(D),\, \operatorname{IsBlockDiag2}(Z),\, \operatorname{IsBlockBistochastic2}(X)\}$. Passing to a convergent subsequence gives $U = D X Z$. $\blacksquare$

---

## 3. Provenance & Related Work

- **Source problem:** A. De Vos, M. Idel, and S. De Baerdemacker, *Linear Algebra Appl.* 652, pp. 196–212 (2022), `arXiv:2112.00226`.
- The scalar case is treated by [Idel and Wolf](https://arxiv.org/abs/1408.5728) and the two-block case by [Führ and Rzeszotnik, Theorem 8.1](https://arxiv.org/pdf/1506.06738#page=13).
- **Formalization:** Specified in [`Challenge.lean`](Challenge.lean) (`35` lines) and `7` library modules (`5,976` lines) plus [`Sanity.lean`](DxzUnitaryDecomp63/Sanity.lean) (`238` lines), exported in [`Solution.lean`](Solution.lean) (`22` lines).
