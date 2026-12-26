# DXZ Unitary Matrix Decomposition for $n = 6$ with Three $2 \times 2$ Blocks

**Author:** Lance Skarada  
**Lean 4 Spec:** [`Challenge.lean`](Challenge.lean) (35 lines, 1 intentional specification hole) · **Verified Proofs:** [`Solution.lean`](Solution.lean) (`v4.36.0`, 5 distinct Lean 4 kernels in 6 Linux `bwrap` checks, 0 `sorry` and 0 `native_decide` in `Solution.lean` and `DxzUnitaryDecomp63/*.lean`; axioms strictly `[propext, Quot.sound, Classical.choice]`)

---

## 1. Theorem Statement

Let $\Omega_2 := \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in U(2)$ and $\Omega := \operatorname{diag}(\Omega_2, \Omega_2, \Omega_2) \in U(6)$. Partition $6 \times 6$ complex matrices into a $3 \times 3$ grid of $2 \times 2$ blocks via $\operatorname{blockIdx}(a, r) = 2a + r$.

**Theorem (`dxz_unitary_decomp_6_3` — De Vos–Idel–De Baerdemacker Conjecture for $n = 6$, $r = 3$ blocks of size $m = 2$):**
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

### Lemma 3: Smooth Global Eigenphases on the Compact 4-Torus (`Eigenphases.lean`)
Let $V_0 := \{(\phi, \psi) \in \mathbb{R}^3 \times \mathbb{R}^3 : \sum \phi_b = \sum \psi_a = 0\} \cong \mathbb{R}^4$, $\Lambda := V_0 \cap (2\pi\mathbb{Z})^6$, and $M := V_0/\Lambda \cong \mathbb{T}^4$. Define the non-degenerate set
$$G := \bigl\{U \in U(6) : \forall (\phi, \psi) \in V_0,\; T_U(\phi, \psi) \text{ has 3 distinct eigenvalues}\bigr\}.$$
For $U \in G$, Newton's identity expresses $s_3(p) := \lambda_1\lambda_2\lambda_3 = \frac{1}{6}(p_1^3 - 3 p_1 p_2 + 2 p_3)$ smoothly via $p_k(p) = \frac{1}{2}\operatorname{Tr}(T_U(p)^k)$, while $s_3(p)^2 = \det T_U(p) = (\det U)^{-2}$ is constant on connected $V_0$; hence $s_3(p) \equiv c_0 \in S^1$ is constant. Dividing by a fixed cube root $c_0^{1/3}$, the three distinct normalized eigenvalues $\mu_j = c_0^{-1/3}\lambda_j$ satisfy $\mu_1\mu_2\mu_3 = 1$, which uniquely determines ordered lifts $F_1(p) < F_2(p) < F_3(p) < F_1(p) + 2\pi$ with $F_1 + F_2 + F_3 = 0$. By the real Implicit Function Theorem on $Q(t; p) = \sin(3t/2) - \operatorname{Im}(w(p)e^{it/2})$, $F_1, F_2, F_3 : M \to \mathbb{R}$ are globally single-valued and $C^\infty$.

### Lemma 4: Degenerate Hellmann–Feynman Formula & Existence on $G$ (`HellmannFeynman.lean`)
For $U \in G$, the orthogonal spectral projection onto the 2-dimensional middle eigenspace $E_{\lambda_2(p)}$ is given explicitly by the smooth Lagrange polynomial
$$P_2(p) := \frac{(T_U(p) - \lambda_1(p) I_6)(T_U(p) - \lambda_3(p) I_6)}{(\lambda_2(p) - \lambda_1(p))(\lambda_2(p) - \lambda_3(p))}, \qquad \operatorname{Tr}(P_2) = 2.$$
Differentiating $\operatorname{Tr}(T_U P_2) = 2\lambda_2$ (using $\operatorname{Tr}(T_U P_2') = \lambda_2\frac{d}{dt}\operatorname{Tr}(P_2) = 0$) and expressing $P_2 = u u^* + K_\phi(u) K_\phi(u)^*$ for any unit $u \in E_{\lambda_2(p)}$ gives
$$d(F_2|_{V_0})(\dot{\phi}, \dot{\psi}) = \sum_{a=1}^3 \|(U u)_a\|_2^2\,\dot{\psi}_a - \sum_{b=1}^3 \|u_b\|_2^2\,\dot{\phi}_b.$$
Because $M \cong \mathbb{T}^4$ is compact, $F_2$ attains a global maximum $p_0 \in M$ where $d(F_2|_{V_0})(p_0) = 0$. Testing $\dot{\phi}, \dot{\psi}$ in $V_0$ forces $\|u_1\|_2^2 = \|u_2\|_2^2 = \|u_3\|_2^2 = 1/3$ and $\|(U u)_1\|_2^2 = \|(U u)_2\|_2^2 = \|(U u)_3\|_2^2 = 1/3$. Lemma 2(3) then yields a DXZ decomposition for every $U \in G$.

### Lemma 5: CSE Codimension-5 Density of $G$ in $U(6)$ (`SymplecticCharts.lean` & `Density.lean`)
Let $\operatorname{Sp}(3) := \{Q \in U(6) : Q^\top \Omega Q = \Omega\}$ and $\mathfrak{sp}(3) := \{A \in \mathbb{C}^{6 \times 6} : A^* = -A,\; A^\top\Omega + \Omega A = 0\}$.
1. **Surjective exponential (`SymplecticCharts.lean`):** $\dim_{\mathbb{R}}\mathfrak{sp}(3) = 21$, and $\exp : \mathfrak{sp}(3) \to \operatorname{Sp}(3)$ is surjective (by $K_0$-paired eigenspace decomposition).
2. **Smooth $\mathbb{H}P^2$ charts (`SymplecticCharts.lean`):** Explicit globally $C^\infty$ quaternionic maps $Q : \mathbb{C}^4 \to \operatorname{Sp}(3)$ together with the three $2 \times 2$-block permutations $P_1, P_2, P_3 \in \operatorname{Sp}(3)$ cover every $K_0$-invariant 2-plane in $\mathbb{C}^6$.
3. **Covering $U(6) \setminus G$ from $\mathbb{R}^{35}$ (`Density.lean`):** For each $j \in \{1, 2, 3\}$, the $C^\infty$ map $\Psi_j : \mathfrak{sp}(3) \times \mathbb{R}^2 \times \mathbb{C}^4 \times V_0 \cong \mathbb{R}^{35} \to U(6)$,
   $$\Psi_j(A, \alpha_1, \alpha_2, z, w, \phi, \psi) := D_\psi^* \exp(A) \operatorname{diag}(e^{-i\alpha_1/2} I_4, e^{-i\alpha_2/2} I_2) (P_j Q(z, w))^* D_\phi^*,$$
   satisfies $U(6) \setminus G \subseteq \bigcup_{j=1}^3 \operatorname{im}(\Psi_j)$: any degenerate $T_U(\phi, \psi)$ splits $\mathbb{C}^6 = E^{(1)} \oplus E^{(2)}$ into $K_0$-invariant 4D and 2D eigenspaces, putting $U$ in the image of one of the three charts.
4. **Elementary measure-zero / density (`Density.lean`):** Mapping neighborhoods into $\mathfrak{u}(6) \cong \mathbb{R}^{36}$ via the power-series matrix logarithm, each compact cube in $\mathbb{R}^{35}$ has Lipschitz image of 36-dimensional outer measure $O(1/N) \to 0$ (codimension $36 - 35 = 1$, reflecting CSE eigenvalue-collision codimension $5 > 4 = \dim \mathbb{T}^4$). Thus $\bigcup_{j=1}^3 \operatorname{im}(\Psi_j)$ has empty interior, so $G$ is dense in $U(6)$.

### Closing All $U \in U(6)$ (`Proof.lean`)
For any $U \in U(6)$, density of $G$ gives a sequence $U_r \in G$ with $U_r \to U$ and decompositions $U_r = D^{(r)} X^{(r)} Z^{(r)}$ inside the compact subset $\{(D, X, Z) \in U(6)^3 : \operatorname{IsBlockDiag2}(D),\, \operatorname{IsBlockDiag2}(Z),\, \operatorname{IsBlockBistochastic2}(X)\}$. Passing to a convergent subsequence gives $U = D X Z$. $\blacksquare$

---

## 3. Provenance & Related Work

- **Source problem:** A. De Vos, M. Idel, and S. De Baerdemacker, *Linear Algebra Appl.* 652, pp. 196–212 (2022), `arXiv:2112.00226`.
- **Prior resolved orders (in De Vos et al.'s notation $n = r m$, $r$ blocks of size $m \times m$):** M. Idel and M. M. Wolf (*LAA* 471, 2015, `arXiv:1408.5728`, $m = 1, r = n$); H. Führ and Z. Rzeszotnik (*LAA* 547, pp. 32–44, 2018, `doi:10.1016/j.laa.2018.02.017`, $r = 2, m = n/2$).
- **Formalization:** Proved in [`Challenge.lean`](Challenge.lean) (`35` lines) and `7` library modules (`5,976` lines) plus [`Sanity.lean`](DxzUnitaryDecomp63/Sanity.lean) (`238` lines), exported in [`Solution.lean`](Solution.lean) (`22` lines).
