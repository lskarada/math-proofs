# Strongly Rayleigh Kernel-Root Product-Bernoulli Majorization (Alishahi–Barzegar Conjecture 4.15)

[Alishahi and Barzegar, Theorem 4.7](https://arxiv.org/pdf/2006.13923#page=20) gives the root location. [Remark 4.14 and Conjecture 4.15](https://arxiv.org/pdf/2006.13923#page=25) distinguish the determinantal case from the general strongly Rayleigh question. The projection mixture and doubly stochastic matrix in the remark preserve cardinality. See also [Borcea and Brändén, Corollary 6.7](https://arxiv.org/pdf/math/0606360#page=28) for an earlier determinantal representation. The Lean result treats arbitrary finite strongly Rayleigh laws at each cardinality and derives the global comparison.

**Author:** Lance Skarada  
**Formalization.** [Statement](Challenge.lean) and [Lean proof](Solution.lean). See the [verification notes](README.md) for version details.

---

## 1. Theorem Statement

Let $n \ge 0$ and let $X$ be a **Strongly Rayleigh** probability distribution on $2^{[n]}$: $p_A = \mathbb{P}(X = A) \ge 0$, $\sum_{A \subseteq [n]} p_A = 1$, and its multivariate generating polynomial $f_X(z_1, \dots, z_n) = \sum_{A \subseteq [n]} p_A \prod_{i \in A} z_i$ has no zeros in $\mathcal{H}_+^n = \{z \in \mathbb{C}^n : \forall i,\, \operatorname{Im}(z_i) > 0\}$. Define its univariate diagonal kernel polynomial
$$\overline{g}_X(t) := \sum_{S \subseteq [n]} (-1)^{|S|} \mathbb{P}(S \subseteq X)\, t^{n - |S|} = \sum_{A \subseteq [n]} p_A (t - 1)^{|A|} t^{n - |A|}.$$

**Theorem (Level-Wise & Global Product-Bernoulli Majorization — Alishahi–Barzegar Conjecture 4.15):**
1. (`alishahi_2006_sr_exists_roots`) There exist real roots $\lambda = (\lambda_1, \dots, \lambda_n) \in [0, 1]^n$ such that $\overline{g}_X(t) = \prod_{j=1}^n (t - \lambda_j)$.
2. (`alishahi_2006_sr_levelwise_majorization`) Writing $q_\lambda(A) := \prod_{i \in A} \lambda_i \prod_{j \notin A} (1 - \lambda_j)$, for every cardinality $k \in \{0, 1, \dots, n\}$, the level-$k$ restriction $q_\lambda^{(k)} = (q_\lambda(A))_{|A| = k}$ majorizes $p_X^{(k)} = (p_A)_{|A| = k}$ ($q_\lambda^{(k)} \succ p_X^{(k)}$).
3. (`alishahi_2006_sr_majorization`) Consequently, $q_\lambda \succ p_X$ on all of $2^{[n]}$.

---

## 2. Proof Architecture (Induction via Arrowhead Realization & Compound Pinching)

Part 3 follows immediately from Part 2 because majorization is preserved under direct sums (concatenating across $k = 0, \dots, n$). We prove Part 2 by induction on $n$.

### Step 1: Real Stability, Roots in $[0, 1]$, and Conditioning (`Stability.lean`)
Because $z \mapsto (z - 1)/z = 1 - 1/z$ maps $\mathcal{H}_+$ into $\mathcal{H}_+$, the multivariate kernel polynomial
$$g_X(z_1, \dots, z_n) = \left(\prod_{i=1}^n z_i\right) f_X\!\left(\frac{z_1 - 1}{z_1}, \dots, \frac{z_n - 1}{z_n}\right)$$
has no zeros in $\mathcal{H}_+^n$. Setting $z_1 = \dots = z_n = t$ shows $\overline{g}_X(t)$ is monic of degree $n$ with all real roots; positivity for $t > 1$ and sign $(-1)^n$ for $t < 0$ localize all roots $\lambda_j$ in $[0, 1]$.

When $n \ge 2$ and $0 < m_n := \mathbb{P}(n \in X) < 1$, conditioning on $\{n \notin X\}$ and $\{n \in X\}$ yields distributions $X^{(0)}$ and $X^{(1)}$ on $[n - 1]$ with generating polynomials $\frac{1}{1 - m_n} f_X(w, 0)$ and $\frac{1}{m_n}\partial_n f_X(w)$. By Hurwitz/Rouché limits of $f_X(w + s\mathbf{1}, i\varepsilon)$ and $\varepsilon f_X(w + s\mathbf{1}, i/\varepsilon)$, both $X^{(0)}$ and $X^{(1)}$ are Strongly Rayleigh, with diagonal kernel roots $\alpha, \beta \in [0, 1]^{n-1}$.

### Step 2: Symmetric Arrowhead Matrix Realization (`Arrowhead.lean`)
Splitting $g_X(z_1, \dots, z_n)$ according to $n \notin A$ vs. $n \in A$ and specializing to $z_1 = \dots = z_{n-1} = t$, $z_n = z$ gives the real-stable bivariate polynomial
$$H(t, z) := g_X(t, \dots, t, z) = z Q_0(t) + (z - 1) Q_1(t) = z M(t) - Q_1(t),$$
where $Q_0(t) = (1 - m_n)\overline{g}_{X^{(0)}}(t)$, $Q_1(t) = m_n \overline{g}_{X^{(1)}}(t)$, and $M(t) = Q_0(t) + Q_1(t)$ is monic of degree $n - 1$.

Real stability of $H(t, z)$ forces every root of $M$ to be real, and forces $R(t) := Q_1(t)/M(t)$ to satisfy $\operatorname{Im} R(t) \le 0$ for $t \in \mathcal{H}_+$. Factoring out $D = \gcd(Q_1, M)$ ($M = D\widetilde{M}$, $Q_1 = D\widetilde{Q}_1$), every pole $\mu_1, \dots, \mu_s \in \mathbb{R}$ of $\widetilde{Q}_1/\widetilde{M}$ must be simple with strictly positive residue $c_j > 0$, yielding the exact partial-fraction identity
$$Q_1(t) - m_n M(t) = D(t) \sum_{j=1}^s c_j \prod_{l \neq j}(t - \mu_l).$$
Listing the roots of $M$ as $\gamma = (\mu_1, \dots, \mu_s, \nu_1, \dots, \nu_{n-1-s}) \in \mathbb{R}^{n-1}$ (where $\nu_r$ are the roots of $D$) and setting $u := (\sqrt{c_1}, \dots, \sqrt{c_s}, 0, \dots, 0)^\top \in \mathbb{R}^{n-1}$, the real symmetric arrowhead matrix
$$K := \begin{pmatrix} \operatorname{diag}(\gamma) & u \\ u^\top & m_n \end{pmatrix} \in \mathbb{R}^{n \times n}$$
satisfies $\det(\operatorname{diag}(t, \dots, t, z) - K) = H(t, z)$ identically! Specializing $z = t, 1, 0$ shows:
- $\det(t I - K) = \overline{g}_X(t)$ (so $K$ has eigenvalues $\lambda \in [0, 1]^n$, hence $0 \preceq K \preceq I$),
- $\det(t I - K^{(0)}) = \overline{g}_{X^{(0)}}(t)$ for $K^{(0)} := K_{11} + \frac{1}{1 - m_n} u u^\top$,
- $\det(t I - K^{(1)}) = \overline{g}_{X^{(1)}}(t)$ for $K^{(1)} := K_{11} - \frac{1}{m_n} u u^\top$.

### Step 3: Compound-Matrix Block Majorization (`Compound.lean` & `Majorization.lean`)
For $k = 0$ and $k = n$, the Schur-complement determinant identities give equality directly. For $1 \le k \le n - 1$, assume first $I - K \succ 0$ and set
$$L := K(I - K)^{-1} = \begin{pmatrix} L_{11} & v \\ v^\top & d \end{pmatrix} \succeq 0.$$
Then $d > 0$, $L_{11} = K^{(0)}(I - K^{(0)})^{-1}$, the Schur complement $S := L_{11} - \frac{1}{d} v v^\top$ satisfies $S = K^{(1)}(I - K^{(1)})^{-1}$, $\det(I - K) = (1 - m_n)\det(I - K^{(0)})$, and $\det(I - K)\cdot d = m_n \det(I - K^{(1)})$.

Consider the symmetric scaled $k$-th compound matrix $M := \det(I - K)\cdot C_k(L)$ indexed by $\binom{[n]}{k}$. By Cauchy–Binet:
- The spectrum of $M$ is exactly $q_\lambda^{(k)}$.
- Partitioning $\binom{[n]}{k} = \mathcal{I}_0 \sqcup \mathcal{I}_1$ (subsets excluding vs. containing $n$), the $(\mathcal{I}_0, \mathcal{I}_0)$ principal block of $M$ is $(1 - m_n)\det(I - K^{(0)}) C_k(L_{11})$ with spectrum $(1 - m_n) q_\alpha^{(k)}$, and by the Schur complement on $d > 0$ the $(\mathcal{I}_1, \mathcal{I}_1)$ principal block is $m_n \det(I - K^{(1)}) C_{k-1}(S)$ with spectrum $m_n q_\beta^{(k-1)}$.

Applying Schur's block-diagonal pinching theorem yields
$$q_\lambda^{(k)} \succ \bigl((1 - m_n) q_\alpha^{(k)}\bigr) \oplus \bigl(m_n q_\beta^{(k-1)}\bigr).$$
For general $0 \preceq K \preceq I$ (possibly with eigenvalue $1$), passing to $K_\varepsilon := (1 - \varepsilon) K \prec I$ and taking $\varepsilon \to 0^+$ by continuity of the ordered eigenvalues (in Lean, via subsequences and characteristic polynomial roots) extends the inequality to all $0 \preceq K \preceq I$.

### Step 4: Closing the Induction (`Proof.lean`)
- Base cases $n = 0, 1$ and boundary cases $m_n \in \{0, 1\}$ hold directly (padding with zeros for $m_n \in \{0, 1\}$).
- For $0 < m_n < 1$, the induction hypothesis gives $q_\alpha^{(k)} \succ p_{X^{(0)}}^{(k)}$ and $q_\beta^{(k-1)} \succ p_{X^{(1)}}^{(k-1)}$. Taking the weighted direct sum and chaining with Step 3 via transitivity gives
  $$q_\lambda^{(k)} \succ \bigl((1 - m_n) q_\alpha^{(k)}\bigr) \oplus \bigl(m_n q_\beta^{(k-1)}\bigr) \succ \bigl((1 - m_n) p_{X^{(0)}}^{(k)}\bigr) \oplus \bigl(m_n p_{X^{(1)}}^{(k-1)}\bigr) = p_X^{(k)}. \qquad \blacksquare$$

---

## 3. Provenance & Related Work

- **Source problem:** K. Alishahi and M. Barzegar, *Bernoulli* 28(2), pp. 1198–1223 (2022), `arXiv:2006.13923`, §4.3, Conjecture 4.15 (proved for DPPs in Remark 4.14; entropy consequence proved in Theorem 4.10).
- **Foundations:** J. Borcea, P. Brändén, and T. M. Liggett, *J. Amer. Math. Soc.* 22, pp. 521–567 (2009), `arXiv:0707.2340`.
- **Formalization:** All three theorems in [`Challenge.lean`](Challenge.lean) (`49` lines) are proved across `6` library modules (`4,523` lines) plus [`Sanity.lean`](Alishahi2006SrMajorization/Sanity.lean) (`427` lines) and exported in [`Solution.lean`](Solution.lean) (`31` lines).
