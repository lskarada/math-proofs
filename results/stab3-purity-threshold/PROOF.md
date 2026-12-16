# Mathematical Proof: Sharp `2/15` Purity Threshold for Three-Qubit Stabilizer States

**Author:** Lance Skarada  
**Formalization:** Pure-kernel Lean 4 (`v4.36.0`), [`Challenge.lean`](Challenge.lean) (63 lines) & [`Solution.lean`](Solution.lean)

---

## 1. Theorem Statement & Provenance

Let $\mathcal{P}_3 = \{I, X, Y, Z\}^{\otimes 3}$ be the 64 three-qubit Pauli operators on $\mathbb{C}^8$, and let $\mathrm{StabilizerStates}_3 \subset M_8(\mathbb{C})$ be the set of pure three-qubit stabilizer states
$$|\psi\rangle\langle\psi| = \frac{1}{8}(I + g_1)(I + g_2)(I + g_3), \qquad \operatorname{Tr}(|\psi\rangle\langle\psi|) = 1,$$
where $g_1, g_2, g_3 \in \{\pm P : P \in \mathcal{P}_3\}$ pairwise commute. There are exactly `1,080` such pure states, grouped into `135` Lagrangian subspaces of $\mathbb{F}_2^6$ with `8` orthogonal states per subspace. Let $\mathrm{STAB}_3 := \operatorname{conv}_{\mathbb{R}}(\mathrm{StabilizerStates}_3)$ be the three-qubit stabilizer polytope.

**Theorem 1 (`Stab3Purity.stab3_purity_threshold`).** *Every three-qubit density matrix $\rho \in M_8(\mathbb{C})$ ($\rho \succeq 0$, $\operatorname{Tr}(\rho) = 1$) satisfying*
$$\operatorname{Tr}(\rho^2) \le \frac{2}{15}$$
*lies in $\mathrm{STAB}_3$.*

**Theorem 2 (`Stab3Purity.stab3_purity_threshold_sharp`).** *The constant $\frac{2}{15}$ is sharp: for every $\varepsilon > 0$, there exists a three-qubit density matrix $\rho \in M_8(\mathbb{C})$ with $\operatorname{Tr}(\rho^2) \le \frac{2}{15} + \varepsilon$ and $\rho \notin \mathrm{STAB}_3$.*

*Provenance.* The $n$-qubit stabilizer purity threshold conjecture was posed in Liu, Haug, Ye, Liu, and Roth (*PRX Quantum* 7, 033016, 2026 / `arXiv:2512.16777`, Conjecture 1) and discussed further in Liu and Liu (`arXiv:2609.03944`, 2026), with the $n = 3$ case cataloged as Open Quantum Problem E29. The proof below—the degree-8 witness $P_8$, the exact rational Clifford-symmetric Wedderburn sum-of-squares certificate, the Jordan-projector + Frobenius PSD argument, the 15-Pauli sharpness proof, and the from-scratch pure-kernel Lean 4 formalization—is original to this repository.

---

## 2. Reduction to the 62-Sphere via Hahn–Banach Separation

Write any Hermitian trace-1 matrix $\rho \in M_8(\mathbb{C})$ in the Pauli Bloch basis:
$$\rho = \frac{1}{8}\left(I_8 + \sum_{a=1}^{63} r_a P_a\right), \qquad r_a = \operatorname{Tr}(\rho P_a) \in \mathbb{R}.$$
Since $\operatorname{Tr}(P_a P_b) = 8 \delta_{ab}$, the purity of $\rho$ is
$$\operatorname{Tr}(\rho^2) = \frac{1 + \|r\|_2^2}{8}.$$
Hence $\operatorname{Tr}(\rho^2) \le \frac{2}{15}$ is equivalent to $\|r\|_2^2 \le \frac{1}{15}$.

Each pure stabilizer state $s_k \in \mathrm{StabilizerStates}_3$ ($k \in \{0, \dots, 1079\}$) has Bloch vector $v_k \in \{-1, 0, +1\}^{63}$ supported on its `7` nontrivial commuting stabilizer elements, so $\|v_k\|_2^2 = 7$. The map $r \mapsto \frac{1}{8}(I_8 + \sum_{a=1}^{63} r_a P_a)$ is an affine isomorphism sending $\operatorname{conv}(\{v_k\}_{k=0}^{1079})$ onto $\mathrm{STAB}_3$.

Suppose for contradiction that $\|r\|_2^2 \le \frac{1}{15}$ yet $r \notin \operatorname{conv}(\{v_k\})$. By the finite-dimensional Hahn–Banach separation theorem (`exists_sphere_separator_of_not_mem_convexHull` in `Stab3Purity/PauliBloch.lean`), there exists a vector $x \in \mathbb{R}^{63}$ normalized to the sphere of squared radius `15`,
$$\sum_{a=1}^{63} x_a^2 = 15,$$
such that
$$u_k(x) := \sum_{a=1}^{63} x_a (v_k)_a < 1 \qquad \text{for every } k \in \{0, \dots, 1079\}.$$
(Indeed, separating $r$ strictly from the compact convex set $K = \operatorname{conv}(\{v_k\})$ gives $\langle w, v_k \rangle < \langle w, r \rangle \le \|w\|_2 \|r\|_2 \le \|w\|_2 / \sqrt{15}$; rescaling $x := \frac{\sqrt{15}}{\|w\|_2} w$ yields $\|x\|_2^2 = 15$ and $\langle x, v_k \rangle < 1$.)

---

## 3. Degree-8 Polynomial Witness on the 135 Stabilizer Bases

Define the univariate degree-8 polynomial
$$P_8(u) := (1 - u)(u + 7)(u + 1)^2(u + 3)^4.$$
Expanding $-P_8(u)$ gives exact integer coefficients:
$$-P_8(u) = u^8 + 20 u^7 + 156 u^6 + 604 u^5 + 1166 u^4 + 780 u^3 - 756 u^2 - 1404 u - 567.$$

**Lemma 3.1 (`sum_P8_pos_of_lt_one` in `Stab3Purity/Stab1080.lean`).** *For any $x \in \mathbb{R}^{63}$ with $\|x\|_2^2 = 15$ and $\max_{k} u_k(x) < 1$, we have*
$$\sum_{k=0}^{1079} P_8(u_k(x)) > 0.$$

*Proof.* Partition $\{0, \dots, 1079\}$ into the `135` stabilizer bases $B_L$ ($|B_L| = 8$). Within each basis $B_L$, the 8 stabilizer states sum to $I_8$, so $\sum_{k \in B_L} v_k = 0$ and therefore $\sum_{k \in B_L} u_k = 0$. Across all `1,080` states, every nontrivial Pauli $P_a$ belongs to exactly `15` Lagrangian subspaces (`15 × 8 = 120` states with sign $\pm 1$), giving
$$\sum_{k=0}^{1079} u_k = 0, \qquad \sum_{k=0}^{1079} u_k^2 = 120 \sum_{a=1}^{63} x_a^2 = 1{,}800.$$
Notice that for every $u < 1$:
- If $u > -7$, then $(1 - u) > 0$, $(u + 7) > 0$, $(u + 1)^2 \ge 0$, and $(u + 3)^4 \ge 0$, so $P_8(u) \ge 0$ (with strict inequality unless $u \in \{-1, -3\}$).
- Could $u_k \le -7$ for some $k$? Since $k$ lies in a basis $B_L$ of size `8` with $\sum_{j \in B_L} u_j = 0$ and $u_j < 1$ for all $j \in B_L \setminus \{k\}$, we have
  $$u_k = -\sum_{j \in B_L \setminus \{k\}} u_j > -7.$$
Thus $u_k \in (-7, 1)$ for **every** $k \in \{0, \dots, 1079\}$, making every summand $P_8(u_k) \ge 0$. Finally, could $u_k \in \{-1, -3\}$ for all `1,080` indices? No, because that would force $\sum_k u_k \le -1{,}080 < 0$, contradicting $\sum_k u_k = 0$. Therefore at least one term is strictly positive, so $\sum_{k=0}^{1079} P_8(u_k) > 0$. $\square$

---

## 4. Three-Qubit Clifford Symmetrization and 251 Canonical Orbits

The projective 3-qubit Clifford group $C_3$ acts transitively on the `1,080` pure stabilizer states by signed permutations of the 63 nontrivial Pauli operators (`Stab3Purity/CliffordGroup.lean`, generated by 12 explicit generators: single-qubit $H, S$ and controlled-$Z$ / CNOT gates, $|C_3| = 1{,}451{,}520$). Define the Clifford average of any function $f : \mathbb{R}^{63} \to \mathbb{R}$ by
$$\operatorname{Av}_{C_3}[f](x) := \frac{1}{|C_3|} \sum_{g \in C_3} f(g \cdot x).$$
By transitivity of $C_3$ on the `1,080` stabilizer states (`avg_P8_eq_AvC3`),
$$\frac{1}{1080}\sum_{k=0}^{1079} P_8(\langle x, v_k \rangle) = \operatorname{Av}_{C_3}\big[P_8(\langle \cdot, v_0 \rangle)\big](x),$$
where $v_0$ is the Bloch vector of $|000\rangle\langle 000|$ (supported on the 7 diagonal $Z$-type Paulis).

Under $C_3$, the space of even/odd monomials of degree $\le 8$ on $\mathbb{R}^{63}$ that do not vanish identically under Clifford averaging collapses to exactly **`251` canonical $C_3$-orbits** (`canonRep : Fin 251 → List (Fin 63)` in `Stab3Purity/CliffordOrbits.lean`). Expanding $-\operatorname{Av}_{C_3}[P_8(\langle \cdot, v_0 \rangle)]$ into this 251-orbit basis is certified in pure-kernel Lean via radix-packed exact integer arithmetic (`negAvP8_eq_sum_orbits`).

---

## 5. Wedderburn Block Sum-of-Squares Certificate

To obtain a contradiction with Lemma 3.1, it suffices to prove
$$\operatorname{Av}_{C_3}\big[P_8(\langle \cdot, v_0 \rangle)\big](x) \le 0 \qquad \text{whenever } \sum_{a=1}^{63} x_a^2 = 15.$$
Equivalently, we exhibit two exact rational positive semidefinite matrices $Q_0, Q_1$ and `37` rational sphere-ideal multipliers $h_0, \dots, h_{36}$ (associated with `37` canonical degree-$\le 6$ orbits $\eta_j$) such that, as an **exact polynomial identity in $\mathbb{Q}[x_1, \dots, x_{63}]$**,
$$-\operatorname{Av}_{C_3}[P_8(\langle \cdot, v_0 \rangle)](x) = \operatorname{Av}_{C_3}\!\left[m_0^\top Q_0 m_0\right]\!(x) + 63\,\operatorname{Av}_{C_3}\!\left[m_1^\top Q_1 m_1\right]\!(x) + \left(\sum_{a=1}^{63} x_a^2 - 15\right)\sum_{j=0}^{36} h_j\,\operatorname{Av}_{C_3}[\eta_j](x).$$

The two SOS blocks correspond to the two relevant isotypic / induced blocks of $C_3$ acting on degree-$\le 4$ monomials:

| Block | Symmetry Group $G$ | Multiplicity | Basis Size $N$ | Monomial Orbits $K$ | Raw Pair Orbits $M_{\text{raw}}$ | Sym. Basis $M_{\text{sym}}$ | Covering Vertices | Margin $\varepsilon$ | $\|\Delta\|_F / \varepsilon$ (`verify_exact.py`) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`B0`** | $C_3$ (12 gens) | `1` | `3,340` | `7` | `252` | `147` | `49` (`2` shards) | `73 / 1024` | `0.463229 < 1` |
| **`B1`** | $\operatorname{Stab}_{C_3}(Z_1)$ (9 gens) | `63` | `2,300` | `16` | `1,267` | `701` | `176` (`4` shards) | `5 / 1024` | `0.995876 < 1` |

- **Sphere-ideal multipliers `H`:** `37` degree-$\le 6$ orbits (`32` nonzero rational coefficients).
- **Exact 251-orbit integer verification (`Stab3Purity/Proof.lean`):** Clearing denominators (`lcm` of $D_{Q_0}$, $D_{Q_1}$, $D_H$) yields a `36`-digit common denominator
  $$D_{\text{tot}} = 123\,826\,996\,834\,849\,952\,677\,325\,501\,890\,560\,000$$
  for which all `251` linear orbit equations hold with **exact integer equality** (`checkOrbitEq_0` through `checkOrbitEq_15`, `0` mismatches).

### 5.1 Exact Zero-Float PSD Certification (Jordan-Projector + Frobenius-Norm Lemma)

Because $Q_0$ and $Q_1$ have nontrivial nullspaces (enforced by algebraic dependencies among monomials on the sphere), we cannot use strict Cholesky directly without projecting onto the support subspace. Instead, for each block $B \in \{B_0, B_1\}$, we store four $G$-equivariant symmetric matrices $P, R, Q, \Delta \in \mathbb{Q}^{N \times N}$ expanded in the symmetric commutant basis $\{E_s\}_{s=0}^{M_{\text{sym}}-1}$ and prove the following four exact properties (`quadForm_nonneg_of_sqrt_frob` in `Stab3Purity/KroneckerCommutant.lean`):

1. **Orthogonal Projector:** $P^\top = P$ and $P^2 = P$.
2. **Range Containment via 3-Line Jordan Lemma:** $P\Delta + \Delta P = 2\Delta$ together with $P^2 = P$ implies $P\Delta = \Delta$ (multiply on the left and right by $P$ to obtain $P\Delta P = P\Delta$ and $P\Delta P = \Delta P$, hence $P\Delta = \Delta P = \Delta$).
3. **Exact Decomposition:** $Q = R^2 + \varepsilon P + \Delta$ with $R^\top = R$, $\Delta^\top = \Delta$, and $\varepsilon > 0$.
4. **Frobenius Spectral Bound:** $\|\Delta\|_F^2 = \sum_{s=0}^{M_{\text{sym}}-1} \mathrm{nnz}(E_s)\,\Delta_s^2 \le \varepsilon^2$ (certified directly in exact integer arithmetic in `B0Kron.lean` and `B1Kron.lean`; the decimal ratios `0.463229` and `0.995876` above are auxiliary witness readouts from `verify_exact.py`).

From (1)–(4), for every $v \in \mathbb{R}^N$:
$$v^\top Q v = \|R v\|_2^2 + \varepsilon \|P v\|_2^2 + (P v)^\top \Delta (P v) \ge \varepsilon \|P v\|_2^2 - \|\Delta\|_F \|P v\|_2^2 = (\varepsilon - \|\Delta\|_F)\|P v\|_2^2 \ge 0,$$
where $(P v)^\top \Delta (P v) = v^\top P \Delta P v = v^\top \Delta v$ uses $P\Delta = \Delta = \Delta P$ and Cauchy–Schwarz bounds $|w^\top \Delta w| \le \|\Delta\|_F \|w\|_2^2$.

### 5.2 Equivariant Covering Reduction & Pure-Kernel Kronecker Checking

Because $P, R, Q, \Delta$ and their products/sums are all symmetric and $G$-equivariant, two such matrices agree globally on all $N^2$ entries if and only if they agree on **one representative entry $(r_s, v_s)$ per symmetric pair orbit** $s \in \{0, \dots, M_{\text{sym}}-1\}$ (`eq_of_agree_on_cover`). Greedily sharing column vertices compresses all `147` entries of `B0` onto `49` covering vertices (`2` shards) and all `701` entries of `B1` onto `176` covering vertices (`4` shards). Each dot product $\sum_{j=0}^{N-1} A_{r,j} B_{v,j}$ is verified in exact integer arithmetic inside the Lean kernel without `native_decide` by bit-packing 128-term chunks via Kronecker shifting (`KronShift.lean`).

Combining `B0.AvC3_Q_nonneg`, `B1.AvC3_Q_nonneg`, and the exact 251-orbit identity gives $\operatorname{Av}_{C_3}[P_8(\langle \cdot, v_0 \rangle)](x) \le 0$ whenever $\|x\|_2^2 = 15$, contradicting Lemma 3.1 and completing the proof of Theorem 1. $\square$

---

## 6. Proof of Sharpness (Theorem 2)

Define the 15-term witness operator $W = \sum_{a=1}^{63} x^*_a P_a$ with $x^* \in \{-1, 0, +1\}^{63}$ given explicitly by:
$$\begin{aligned}
W &= I \otimes I \otimes (-X + Y + Z) \\
  &\quad + (Y \otimes Z + Z \otimes Y - X \otimes X) \otimes (I + X - Y - Z).
\end{aligned}$$
Explicitly, the 15 nonzero Pauli terms are:
$$-IIX + IIY + IIZ + YZI + YZX - YZY - YZZ + ZYI + ZYX - ZYY - ZYZ - XXI - XXX + XXY + XXZ.$$
Then:
1. **Exact Norm:** $\|x^*\|_2^2 = 15$ (`xStar_norm_sq` in `Stab3Purity/Stab1080.lean`).
2. **Facet Bound on $\mathrm{STAB}_3$:** Exhaustive pure-kernel verification over all `135` Lagrangian subspaces $\times$ `8` sign assignments (`any_valid_triple_overlap_le_one`, `xStar_dot_blochVec_le_one`) proves
   $$\operatorname{Tr}(W s) = \sum_{a=1}^{63} x^*_a \operatorname{Tr}(s P_a) \le 1 \qquad \forall s \in \mathrm{StabilizerStates}_3,$$
   hence $\operatorname{Tr}(W \sigma) \le 1$ for every $\sigma \in \mathrm{STAB}_3$ (in addition, `verify_exact.py` observes that equality $\operatorname{Tr}(W s) = 1$ is attained on `621` of the `1,080` pure stabilizer states).
3. **Outside Family:** Given any $\varepsilon > 0$, set $\delta := \min\!\left(\frac{1}{10}, 40\varepsilon\right) > 0$ and define
   $$\rho_\delta := \frac{1}{8}\left(I_8 + \frac{1 + \delta}{15} W\right).$$
   Then $\rho_\delta$ is Hermitian with $\operatorname{Tr}(\rho_\delta) = 1$, purity
   $$\operatorname{Tr}(\rho_\delta^2) = \frac{1 + \frac{(1 + \delta)^2}{15}}{8} = \frac{2}{15} + \frac{2\delta + \delta^2}{120} \le \min\!\left(\frac{1}{7},\; \frac{2}{15} + \varepsilon\right),$$
   which implies $\rho_\delta \succeq 0$ (any $8 \times 8$ Hermitian trace-1 matrix with $\operatorname{Tr}(\rho^2) \le \frac{1}{7}$ is PSD by Cauchy–Schwarz on its non-minimum eigenvalues: `posSemidef_of_trace_one_purity_le_one_seventh`). Finally,
   $$\operatorname{Tr}(W \rho_\delta) = \frac{1 + \delta}{15}\|x^*\|_2^2 = 1 + \delta > 1,$$
   so $\rho_\delta \notin \mathrm{STAB}_3$. $\square$
