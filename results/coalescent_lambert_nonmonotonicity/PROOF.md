# Exact Post-Gelation Monotonicity Phase Diagram for Multidimensional Lambert–Euler Inversion

The spectral threshold determines the minimal fixed point for every finite, nonnegative, nonzero, irreducible matrix $V$ with positive weights $\alpha$. For $M=V\operatorname{diag}(\alpha)$ and $t>0$, the limit of Picard iteration from zero is all ones when $t\rho(M)\le 1$ and lies in $(0,1)^k$ when $t\rho(M)>1$. The Lean comparison theorem uses a supplied interior fixed point at the earlier time. In [`LambertRegion.theorem1_supercritical`](CoalescentLambert/Region.lean), the spectral threshold supplies this fixed point throughout the supercritical interval. The comparison concerns extinction probabilities and the coordinates $\alpha_i s_i$. We reserve the non-gel mass interpretation for the symmetric coalescent.

For the Picard limit $s$, put $y_i=t\alpha_i s_i$. Lean proves membership and uniqueness in the closed spectral region. The vector $y$ solves the Lambert–Euler equations and is the only positive solution $z$ with $\rho(V\operatorname{diag}(z))\le 1$. [Lance Skarada’s earlier paper](https://github.com/lskarada/lambert-euler-monotonicity/blob/41fec4e85ecb1bec670cc7c1f267448ba20ce076/paper/main.tex#L85) and [Lemma 0 in the manuscript](https://github.com/lskarada/math-proofs/blob/b3d6efce0ddc09d79d05053c76ac756a2fc50308/results/coalescent_lambert_nonmonotonicity/PROOF.md#L25) already give this result for general irreducible $V$.

In the bipartite model, the critical ratio separates strict decrease from an interval of increase. At the critical time with the ratio held fixed, the first two time derivatives of $y_1$ vanish and the third derivative is strictly negative. Both the spectral statement and these higher derivatives extend the [earlier Lean package](https://github.com/lskarada/math-proofs/tree/b3d6efce0ddc09d79d05053c76ac756a2fc50308/results/coalescent_lambert_nonmonotonicity).

[The author’s standalone Lean development](https://github.com/lskarada/lambert-euler-monotonicity/blob/41fec4e85ecb1bec670cc7c1f267448ba20ce076/lean/Challenge.lean) includes the earlier fixed-point comparison and decay results. [Kovchegov, Otto and Yambartsev, Proposition 3.4 and Corollary 3.5](https://arxiv.org/pdf/1702.07764#page=15) describe the bipartite branch and product bound. [Kovchegov and Otto, Lemmas 2.7 and 4.2](https://arxiv.org/pdf/2107.13162) give related decay and monotonicity results. [Aravinda et al., §3](https://arxiv.org/pdf/2409.06910v4#page=7) discuss the critical ratio and an example with two turning points. The phase diagram here distinguishes three regimes.

Google DeepMind’s [formalization of Hoogendijk, Kryven and Schenone](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2401.12844/Papers/arxiv_2401_12844/GelationCorollaries.lean#L533-L589) proves the Poisson extinction threshold, including equality and strict subunit probabilities for every type above the threshold. It allows an irreducible matrix without assuming symmetry. [PaperLib](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Probability/BranchingProcess/MultitypeProgeny.lean#L1317-L1411) uses the Perron root and iterates the offspring generating function from zero. This package works directly with the Picard limit and complex eigenvalues. It uses a rescaling at each positive solution to prove uniqueness in the closed spectral region.

For symmetric kernels, [Kovchegov and Otto, Theorem 1.1, Corollary 2.6 and Lemma 2.7](https://arxiv.org/pdf/2107.13162) give uniqueness in the region, the transition for the minimal solution and decay of $y(t)/t$ at infinity. [Aravinda et al., Theorem 4.1](https://arxiv.org/pdf/2409.06910v4#page=9) assumes positive regularity. The bipartite mean matrix is irreducible but has period two, so no power is entrywise positive. The Lean proof identifies the minimal fixed point directly in this case.

The supercritical argument uses the comparison from [Bollobás, Janson and Riordan, Lemma 5.13 and Remark 5.14](https://arxiv.org/pdf/math/0504589#page=35). For $r=t\rho(M)>1$, scale the modulus of an eigenvector for an eigenvalue of modulus $\rho(M)$ by $(r-1)/r$ after normalizing its largest coordinate to one. This bounds survival from below, or equivalently extinction from above. Their setting uses a symmetric kernel. The finite matrix argument here only needs entrywise nonnegativity for the bound and irreducibility to propagate strictness.

At gelation the limit theorem concerns derivatives taken on the open post-gelation interval as $t$ approaches the endpoint from above. It does not assert differentiability of a total Lean function at the endpoint.

**Author:** Lance Skarada  
**Formalization.** [Statement](Challenge.lean) and [Lean proof](Solution.lean). See the [verification notes](README.md) for version details.


## Setup and Notation

Let $V \in \mathbb{R}_{\ge 0}^{k \times k}$ be a nonnegative irreducible matrix ($k \ge 1$, $V \ne 0$) and $\boldsymbol{\alpha} = (\alpha_1, \dots, \alpha_k) \in (0, \infty)^k$. Write $D[\mathbf{x}] := \operatorname{diag}(x_1, \dots, x_k)$, $M := V D[\boldsymbol{\alpha}]$, and let $\rho(M) > 0$ denote its Perron–Frobenius spectral radius, with gelation time $T_{\mathrm{gel}} := 1 / \rho(M)$.

For each $t > 0$, consider the multidimensional Lambert–Euler inversion problem. For the symmetric case see [Aravinda et al., Theorems 3.1 and 5.1](https://arxiv.org/pdf/2409.06910v4). For a general irreducible matrix we use the fixed-point argument in Lemma 0. We seek $\mathbf{y}(t) = (y_1(t), \dots, y_k(t)) \in \overline{R}_0 := \{\mathbf{y} \in (0, \infty)^k : \rho(V D[\mathbf{y}]) \le 1\}$ solving
$$y_i e^{-(V\mathbf{y})_i} = \alpha_i t\,e^{-t(V\boldsymbol{\alpha})_i}, \qquad i = 1, \dots, k. \tag{LE}$$
Setting $s_i(t) := y_i(t) / (\alpha_i t)$, system (LE) is equivalent to
$$s_i = \varphi_i(t, \mathbf{s}) := \exp\!\Big(-t \sum_{j=1}^k M_{ij}\big(1 - s_j\big)\Big), \qquad i = 1, \dots, k. \tag{BP}$$
By Lemma 0 below, for every $t > 0$ system (LE) has a unique solution $\mathbf{y}(t) \in \overline{R}_0$, and $\mathbf{s}(t) := (y_i(t)/(\alpha_i t))_{i=1}^k$ is precisely the minimal fixed point of $\varphi(t, \cdot)$ in $[0, 1]^k$. Moreover, $\mathbf{s}(t) = \mathbf{1}$ (i.e., $\mathbf{y}(t) = \boldsymbol{\alpha} t$) for $0 < t \le T_{\mathrm{gel}}$, whereas $\mathbf{s}(t) \in (0, 1)^k$ strictly for $t > T_{\mathrm{gel}}$. The component weighted extinction coordinate vector is $\mathbf{m}(t) := \mathbf{y}(t)/t = (\alpha_1 s_1(t), \dots, \alpha_k s_k(t))$, with total weighted extinction coordinate $M_{\mathrm{tot}}(t) := \sum_{i=1}^k y_i(t)/t$.

---

## Lemma 0 (Equivalence of (LE) in $\overline{R}_0$, Minimal Fixed Point of (BP), and Supercritical Dichotomy)

For every nonnegative irreducible nonzero $V \in \mathbb{R}_{\ge 0}^{k \times k}$, $\boldsymbol{\alpha} \in (0, \infty)^k$, and $t > 0$:
1. The minimal fixed point $\mathbf{s}(t)$ of $\varphi(t, \cdot)$ in $[0, 1]^k$ satisfies $\mathbf{s}(t) = \mathbf{1}$ for $t \le T_{\mathrm{gel}}$ and $\mathbf{s}(t) \in (0, 1)^k$ strictly for $t > T_{\mathrm{gel}}$.
2. $\mathbf{y}(t) := (t \alpha_i s_i(t))_{i=1}^k$ is the **unique** solution of (LE) in $\overline{R}_0$.

**Proof.** Since $M = V D[\boldsymbol{\alpha}]$ is nonnegative, irreducible, and nonzero, Perron–Frobenius gives strictly positive eigenvectors $\mathbf{v}, \mathbf{u} \in (0, \infty)^k$ with $M\mathbf{v} = \rho(M)\mathbf{v}$ and $\mathbf{u}^T M = \rho(M)\mathbf{u}^T$, and for any $\mathbf{s} \in (0, \infty)^k$ with $y_i = \alpha_i t s_i$, the matrices $V D[\mathbf{y}] = t M D[\mathbf{s}]$ and $t D[\mathbf{s}] M$ are positive-diagonally similar, hence share the same spectral radius $\rho(V D[\mathbf{y}]) = \rho(t D[\mathbf{s}] M)$.

*Existence and dichotomy for $\mathbf{s}(t)$:* Because $\varphi(t, \cdot)$ is continuous and coordinatewise nondecreasing on $[0, 1]^k$ with $\varphi(t, \mathbf{0}) > \mathbf{0}$ and $\varphi(t, \mathbf{1}) = \mathbf{1}$, the Picard iterates $\mathbf{x}^{(0)} := \mathbf{0}$, $\mathbf{x}^{(n+1)} := \varphi(t, \mathbf{x}^{(n)})$ converge monotonically upward to the minimal fixed point $\mathbf{s}(t) \in (0, 1]^k$ (indeed, $\mathbf{0} \le \mathbf{s}^*$ implies $\mathbf{x}^{(n)} \le \mathbf{s}^*$ for every fixed point $\mathbf{s}^* \in [0, 1]^k$).
- If $t \le T_{\mathrm{gel}}$ (so $t\rho(M) \le 1$) and $\mathbf{s} \in [0, 1]^k$ solves (BP) with $\mathbf{x} := \mathbf{1} - \mathbf{s} \ne \mathbf{0}$, then $x_i = 1 - e^{-t(M\mathbf{x})_i} \le t(M\mathbf{x})_i$ for all $i$, strictly whenever $(M\mathbf{x})_i > 0$ (which holds for at least one $i$ since $M$ is irreducible nonzero). Pairing with $\mathbf{u}^T > \mathbf{0}$ gives $\mathbf{u}^T \mathbf{x} < t \rho(M)\,\mathbf{u}^T \mathbf{x} \le \mathbf{u}^T \mathbf{x}$, contradiction; thus $\mathbf{s}(t) = \mathbf{1}$.
- If $t > T_{\mathrm{gel}}$ (so $t\rho(M) > 1$), choose $\delta > 0$ small enough that $\mathbf{z} := \mathbf{1} - \delta \mathbf{v} \in (0, 1)^k$ satisfies $\varphi_i(t, \mathbf{z}) = e^{-t\rho(M)\delta v_i} < 1 - \delta v_i = z_i$ for every $i$. By monotonicity $\mathbf{x}^{(n)} \le \mathbf{z}$, hence $\mathbf{0} < \varphi(t, \mathbf{0}) \le \mathbf{s}(t) \le \mathbf{z} < \mathbf{1}$.

*Membership in $\overline{R}_0$:* Let $\lambda := \rho(t D[\mathbf{s}(t)] M)$ and let $\mathbf{w} \in (0, \infty)^k$ satisfy $t D[\mathbf{s}(t)] M \mathbf{w} = \lambda \mathbf{w}$. If $\lambda > 1$, then for small $\epsilon > 0$, $\tilde{\mathbf{z}} := \mathbf{s}(t) - \epsilon \mathbf{w} \in (0, 1)^k$ satisfies $\varphi_i(t, \tilde{\mathbf{z}}) = s_i(t) e^{-\epsilon t(M\mathbf{w})_i} = s_i(t) - \epsilon \lambda w_i + O(\epsilon^2) < \tilde{z}_i$ for all $i$, forcing $\mathbf{s}(t) = \lim \mathbf{x}^{(n)} \le \tilde{\mathbf{z}} < \mathbf{s}(t)$, contradiction. Thus $\rho(V D[\mathbf{y}(t)]) = \lambda \le 1$, so $\mathbf{y}(t) \in \overline{R}_0$.

*Uniqueness in $\overline{R}_0$:* Suppose $\tilde{\mathbf{y}} \in \overline{R}_0$ solves (LE), with $\tilde{s}_i := \tilde{y}_i / (\alpha_i t) > 0$ and $\tilde{\rho} := \rho(t D[\tilde{\mathbf{s}}] M) \le 1$. Let $\mathbf{r}^T \in (0, \infty)^k$ be the Perron left eigenvector of $t D[\tilde{\mathbf{s}}] M$ (so $\mathbf{r}^T t D[\tilde{\mathbf{s}}] M = \tilde{\rho}\,\mathbf{r}^T$). First, set $z_i := (\tilde{s}_i - 1)_+ \ge 0$; using $x \ln x > x - 1$ for $x > 0, x \ne 1$, any $i$ with $z_i > 0$ satisfies $z_i = \tilde{s}_i - 1 < \tilde{s}_i \ln \tilde{s}_i = t \tilde{s}_i \sum_j M_{ij}(\tilde{s}_j - 1) \le (t D[\tilde{\mathbf{s}}] M \mathbf{z})_i$, while $z_i = 0 \le (t D[\tilde{\mathbf{s}}] M \mathbf{z})_i$ otherwise. If $\mathbf{z} \ne \mathbf{0}$, pairing with $\mathbf{r}^T > \mathbf{0}$ gives $\mathbf{r}^T \mathbf{z} < \tilde{\rho}\,\mathbf{r}^T \mathbf{z} \le \mathbf{r}^T \mathbf{z}$, contradiction. Thus $\tilde{\mathbf{s}} \in (0, 1]^k$, hence $\tilde{\mathbf{s}} \ge \mathbf{s}(t)$ by minimality of $\mathbf{s}(t)$. Finally, set $\mathbf{w} := \tilde{\mathbf{s}} - \mathbf{s}(t) \ge \mathbf{0}$. If $\mathbf{w} \ne \mathbf{0}$, then $w_i = \tilde{s}_i(1 - e^{-t(M\mathbf{w})_i}) \le (t D[\tilde{\mathbf{s}}] M \mathbf{w})_i$ for all $i$, strictly where $(M\mathbf{w})_i > 0$ (nonempty by irreducibility); pairing with $\mathbf{r}^T > \mathbf{0}$ yields $\mathbf{r}^T \mathbf{w} < \tilde{\rho}\,\mathbf{r}^T \mathbf{w} \le \mathbf{r}^T \mathbf{w}$, contradiction. Hence $\tilde{\mathbf{s}} = \mathbf{s}(t)$ and $\tilde{\mathbf{y}} = \mathbf{y}(t)$. $\square$

### Lean proof of the spectral threshold

[`lambert_spectral_dichotomy`](Solution.lean) formalizes the first assertion of Lemma 0. [`Radius.lean`](CoalescentLambert/Radius.lean) identifies the complex eigenvalue tests with the spectral radius.

Suppose $t\rho(M)\le 1$. For a fixed point $s\le\mathbf 1$, put $x=\mathbf 1-s$. If $x_i>0$, then $x_i=1-e^{-t(Mx)_i}<t(Mx)_i$. If $x\ne 0$, take $a$ as the largest value of $x_i/(Mx)_i$ over these indices. Then $0<a<t$ and $x\le aMx$.

For $0\le z\le a$ set $C(z)=I-zM$, $p(z)=\det C(z)$, and $b(z)=\operatorname{adj}(C(z))\mathbf 1$. A singularity at positive $z$ would give an eigenvalue $1/z>1/t$. Since $p(0)=1$, continuity gives $p(z)>0$. The identity $b(z)=p(z)\mathbf 1+zMb(z)$ shows that $b(z)$ is positive throughout. Otherwise its minimum coordinate would reach zero with all coordinates nonnegative, contradicting the identity. Thus $y=b(a)>aMy$. Taking $c=\max_i x_i/y_i>0$ gives $x\le aMx\le caMy<cy$, a contradiction at a maximizing index. This proves $s=\mathbf 1$ even at equality.

If $t\rho(M)>1$, take a complex eigenvector $v$ for an eigenvalue $\lambda$ with $r=t|\lambda|>1$. Put $w_i=|v_i|$ and $q=(r-1)w/(r\max_i w_i)$. The triangle inequality gives $tMq\ge rq$. Since $0\le q_i\le (r-1)/r$, we have $(1-q_i)(1+rq_i)\ge 1$ and hence $e^{-rq_i}\le 1-q_i$. Thus $\mathbf 1-q$ is a supersolution. The Picard limit lies below it, so at least one coordinate is strictly below one. The fixed-point equation propagates this inequality backwards along positive support edges. Irreducibility reaches every coordinate, and the first Picard iterate guarantees positivity.

### Lean proof of membership and uniqueness

[`lambert_region_unique`](Solution.lean) formalizes the second assertion of Lemma 0. For any positive solution $z$ of (LE), set $v_i=z_i/(t\alpha_i)$. Then $v$ solves (BP). Let $F_{A,r}$ denote the branching map with matrix $A$ at time $r$, and let $\odot$ denote coordinatewise multiplication. Factoring out $F_{M,t}(v)=v$ gives
$$F_{M,t}(v\odot u)=v\odot F_{V D[z],1}(u).$$
Both recursions start at zero. By induction the same scaling relates every pair of iterates. Passing to their limits gives $s(t)=v\odot q(z)$, where $q(z)$ is the Picard limit for $V D[z]$ at time one. The spectral threshold gives $q(z)=\mathbf 1$ exactly when $\rho(V D[z])\le 1$.

Take $z=y(t)$ first. Then $v=s(t)>0$, so cancellation gives $q(y(t))=\mathbf 1$ and hence membership in $\overline R_0$. Conversely, any positive solution $z$ in $\overline R_0$ has $q(z)=\mathbf 1$, so $v=s(t)$ and $z=y(t)$. [`Region.lean`](CoalescentLambert/Region.lean) uses only positivity of the competing solution, its equation and the closed radius bound.

Related changes of offspring law appear in [Jagers and Lagerås, Theorem 1 and equation (3)](https://arxiv.org/pdf/0712.1872v1) for conditioning on extinction and [Gwynne and Liu, Propositions 2.1–2.2](https://arxiv.org/pdf/2411.06301v3) for rescaling a generating function at a fixed point. In the Poisson case this rescaling multiplies the columns of $tM$ by the corresponding coordinates of $v$.

---

## Theorem 1 (Strict Post-Gelation Monotonicity of Extinction Probabilities and Weighted Extinction Coordinates for General $V$)

Let $V \in \mathbb{R}_{\ge 0}^{k \times k}$ be any nonnegative irreducible nonzero matrix (not necessarily symmetric) and let $\boldsymbol{\alpha} \in (0, \infty)^k$. Then on $(T_{\mathrm{gel}}, \infty)$:
1. Every coordinate extinction probability $s_i(t) = y_i(t) / (\alpha_i t)$ ($i = 1, \dots, k$) is strictly decreasing, with $\lim_{t \to \infty} s_i(t) = 0$.
2. Consequently, every component weighted extinction coordinate $m_i(t) = y_i(t)/t$ and the total weighted extinction coordinate $M_{\mathrm{tot}}(t) = \sum_{i=1}^k y_i(t)/t$ are strictly decreasing on $(T_{\mathrm{gel}}, \infty)$.

---

## Theorem 2 (Complete Three-Regime Post-Gelation Phase Diagram for Bipartite Lambert–Euler Inversion)

Specialize to the bipartite kernel $V = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $\boldsymbol{\alpha} = (\gamma, 1)$ with $\gamma \ge 1$ (so $T_{\mathrm{gel}} = 1/\sqrt{\gamma}$, and by coordinate symmetry any $\boldsymbol{\alpha} = (\alpha_1, \alpha_2) \in (0, \infty)^2$ with $\alpha_1 \ge \alpha_2$ reduces to $\gamma = \alpha_1/\alpha_2$ with normalized time $\tau=\alpha_2 t$). Then on $(T_{\mathrm{gel}}, \infty)$:

1. **Strict smoothness and spectral strictness:** $\mathbf{y}(t) = (y_1(t), y_2(t))$ is $C^\infty$ on $(T_{\mathrm{gel}}, \infty)$, satisfies $y_1(t) y_2(t) < 1$ strictly everywhere on $(T_{\mathrm{gel}}, \infty)$, and $y_2(t)$ is strictly decreasing on $(T_{\mathrm{gel}}, \infty)$ for every $\gamma \ge 1$.

2. **Exact right limits of the derivatives at gelation:** For every $\gamma \ge 1$,
   $$\lim_{t \downarrow T_{\mathrm{gel}}} y_1'(t) = \frac{\gamma(\sqrt{\gamma} - 3)}{\sqrt{\gamma} + 1}, \qquad \lim_{t \downarrow T_{\mathrm{gel}}} y_2'(t) = -\frac{3\sqrt{\gamma} - 1}{\sqrt{\gamma} + 1} < 0.$$
   In particular, the displayed limit for $y_1'$ is negative for $1 \le \gamma < 9$, zero at $\gamma = 9$, and strictly positive for $\gamma > 9$.

3. **Explicit 1-variable characterization of the critical threshold $\gamma_c$:** The function
   $$\mathcal{H}(u) := u\big(1 - e^{-\frac{u - 3}{u - 2}}\big) - \ln(u^2 - 3u + 1)$$
   is strictly increasing on $[4, \infty)$ with $\mathcal{H}(4) = 4(1 - e^{-1/2}) - \ln 5 < 0$ and $\mathcal{H}(5) = 5(1 - e^{-2/3}) - \ln 11 > 0$, hence has a unique zero $u_c \in (4, 5)$, namely
   $$u_c \approx 4.70223935407940980406.$$
   Setting
   $$\gamma_c := \frac{u_c^2(u_c - 2)}{u_c^2 - 3u_c + 1} \approx 6.63562054798673866944, \qquad t_c := \frac{u_c^2 - 3u_c + 1}{u_c(u_c - 2)} \approx 0.70863596254099839764,$$
   the post-gelation behavior of $y_1(t)$ on $(T_{\mathrm{gel}}, \infty)$ obeys the following three regimes:
   - **Regime I ($1 \le \gamma \le \gamma_c$):** $y_1(t)$ is **strictly decreasing** on $(T_{\mathrm{gel}}, \infty)$. For $1 \le \gamma < \gamma_c$, $y_1'(t) < 0$ everywhere on $(T_{\mathrm{gel}}, \infty)$; at $\gamma = \gamma_c$, $y_1'(t) \le 0$ with a unique zero at the horizontal inflection point $t = t_c$ (where $y_1'(t_c) = y_1''(t_c) = 0$ and $y_1'''(t_c) < 0$).
   - **Regime II ($\gamma_c < \gamma < 9$):** $y_1(t)$ is **strictly decreasing–increasing–decreasing** on $(T_{\mathrm{gel}}, \infty)$, with exactly two critical points $T_{\mathrm{gel}} < t_{\min}(\gamma) < t_{\max}(\gamma) < 1$ (a strict local minimum followed by a strict local maximum; e.g., at $\boldsymbol{\alpha} = (15, 2)$ where $\gamma = 7.5$).
   - **Regime III ($\gamma \ge 9$):** $y_1(t)$ is **strictly increasing–decreasing** on $(T_{\mathrm{gel}}, \infty)$, with a unique critical point $t_{\max}(\gamma) \in (T_{\mathrm{gel}}, 1)$ (a strict global maximum on $(T_{\mathrm{gel}}, \infty)$).

---

## Proof of Theorem 1

Fix $T_{\mathrm{gel}} < t_1 < t_2$. By Lemma 0 above, since $\rho(t_1 M) = t_1 / T_{\mathrm{gel}} > 1$ and $M$ is nonnegative irreducible, the minimal fixed point $\mathbf{s}(t_1)$ of $\varphi(t_1, \cdot)$ in $[0, 1]^k$ lies in $(0, 1)^k$ strictly (in particular $1 - s_j(t_1) > 0$ for every $j$). Because $M$ is irreducible and nonzero, every row of $M$ contains at least one strictly positive entry, so for every $i \in \{1, \dots, k\}$,
$$\sum_{j=1}^k M_{ij}\big(1 - s_j(t_1)\big) > 0.$$
Since $t_2 > t_1$, it follows strictly in every coordinate $i \in \{1, \dots, k\}$ that
$$\varphi_i\big(t_2, \mathbf{s}(t_1)\big) = \exp\!\Big(-t_2 \sum_{j=1}^k M_{ij}\big(1 - s_j(t_1)\big)\Big) < \exp\!\Big(-t_1 \sum_{j=1}^k M_{ij}\big(1 - s_j(t_1)\big)\Big) = s_i(t_1). \tag{1}$$
For fixed $t_2 > 0$, the map $T(\mathbf{x}) := \varphi(t_2, \mathbf{x})$ is continuous and coordinatewise nondecreasing on $[0, 1]^k$ (as $t_2 M_{ij} \ge 0$). Define the Picard iterates $\mathbf{x}^{(0)} := \mathbf{0}$ and $\mathbf{x}^{(n+1)} := T(\mathbf{x}^{(n)})$. Then $\mathbf{x}^{(0)} \le \mathbf{x}^{(1)}$ implies by induction that $\mathbf{x}^{(n)}$ is coordinatewise nondecreasing, and $\mathbf{x}^{(0)} \le \mathbf{s}(t_1)$ together with $T(\mathbf{s}(t_1)) < \mathbf{s}(t_1)$ implies by induction that for every $n \ge 1$,
$$\mathbf{x}^{(n)} = T^n(\mathbf{0}) \le T^n(\mathbf{s}(t_1)) \le T(\mathbf{s}(t_1)) < \mathbf{s}(t_1).$$
On the other hand, for any fixed point $\mathbf{s}^* \in [0, 1]^k$ of $T$, $\mathbf{0} \le \mathbf{s}^*$ implies $\mathbf{x}^{(n)} \le \mathbf{s}^*$ for all $n$. By continuity of $T$, $\mathbf{x}^{(\infty)} := \lim_{n \to \infty} \mathbf{x}^{(n)}$ is the minimal fixed point $\mathbf{s}(t_2)$ of $T$ in $[0, 1]^k$. Passing to the limit yields
$$s_i(t_2) \le \varphi_i\big(t_2, \mathbf{s}(t_1)\big) < s_i(t_1) \qquad \forall i \in \{1, \dots, k\}.$$
For $\lim_{t \to \infty} s_i(t) = 0$: since $s_i(t)$ is decreasing and bounded below by $0$, let $s_i^* := \lim_{t \to \infty} s_i(t) \in [0, 1)$. For any fixed $t_0 > T_{\mathrm{gel}}$, every $j$ satisfies $1 - s_j(t) \ge 1 - s_j(t_0) > 0$ for all $t \ge t_0$, so $s_i(t) \le \exp\big(-t \sum_j M_{ij}(1 - s_j(t_0))\big) \to 0$ as $t \to \infty$. Part 2 follows immediately since $\alpha_i > 0$. $\square$

---

## Proof of Theorem 2

Assume $\gamma \ge 1$ and $t > T_{\mathrm{gel}} = 1/\sqrt{\gamma}$. For $V = \begin{pmatrix}0&1\\1&0\end{pmatrix}$ and $\boldsymbol{\alpha} = (\gamma, 1)$, system (LE) reads
$$y_1 e^{-y_2} = \gamma t e^{-t}, \qquad y_2 e^{-y_1} = t e^{-\gamma t}. \tag{2}$$

### Step 1: Convexity, uniqueness, strictness $y_1 y_2 < 1$, and $y_2' < 0$
Substituting $y_1 = \gamma t e^{y_2 - t}$ from the first equation of (2) into the second shows that $(y_1, y_2) \in (0, \gamma t) \times (0, t)$ solves (2) if and only if $y_1 = \gamma t e^{y_2 - t}$ and $y_2 \in (0, t)$ is a root of $g_t(y) := \psi_t(y) - y = 0$, where
$$\psi_t(y) := t \exp\!\big(\gamma t (e^{y - t} - 1)\big), \qquad y \in \mathbb{R}.$$
Direct differentiation yields
$$\psi_t'(y) = \gamma t e^{y - t}\,\psi_t(y) > 0, \qquad \psi_t''(y) = \gamma t e^{y - t}\big(1 + \gamma t e^{y - t}\big)\,\psi_t(y) > 0,$$
so $g_t$ is strictly convex on $\mathbb{R}$. Since $g_t(0) = t e^{-\gamma t(1 - e^{-t})} > 0$, $g_t(t) = 0$, and $g_t'(t) = \gamma t^2 - 1 > 0$ (as $t > 1/\sqrt{\gamma}$), $g_t$ has a unique zero $y_2(t)$ in $(0, t)$, and necessarily $g_t'(y_2(t)) < 0$, while
$$g_t(y) > 0 \text{ on } [0, y_2(t)), \qquad g_t(y) < 0 \text{ on } (y_2(t), t). \tag{3}$$
At $y = y_2(t)$, $\psi_t(y_2(t)) = y_2(t)$ and $\gamma t e^{y_2(t) - t} = y_1(t)$, so $g_t'(y_2(t)) = y_1(t) y_2(t) - 1 < 0$, i.e., $y_1(t) y_2(t) < 1$ strictly on $(T_{\mathrm{gel}}, \infty)$. Because $\frac{\partial}{\partial y} g_t(y_2(t)) = y_1(t) y_2(t) - 1 \ne 0$, for any $t_0 > T_{\mathrm{gel}}$ the Implicit Function Theorem yields a local $C^\infty$ root $\tilde{y}(t)$ of $g_t(\tilde{y}(t)) = 0$ near $t_0$ with $\tilde{y}(t_0) = y_2(t_0) \in (0, t_0)$; by continuity $\tilde{y}(t) \in (0, t)$ near $t_0$, so uniqueness of the root of $g_t$ in $(0, t)$ forces $\tilde{y}(t) = y_2(t)$. Hence $y_2(t)$ and $y_1(t) = \gamma t e^{y_2(t) - t}$ are $C^\infty$ on $(T_{\mathrm{gel}}, \infty)$.

Taking logarithms in (2) and differentiating with respect to $t$ gives
$$\frac{y_1'}{y_1} - y_2' = \frac{1 - t}{t}, \qquad \frac{y_2'}{y_2} - y_1' = \frac{1 - \gamma t}{t}.$$
Solving this $2 \times 2$ linear system (using $1 - y_1 y_2 > 0$) yields
$$y_1'(t) = \frac{y_1(t)}{t\big(1 - y_1(t) y_2(t)\big)}\Big[(1 - t) + y_2(t)(1 - \gamma t)\Big], \tag{4}$$
$$y_2'(t) = \frac{y_2(t)}{t\big(1 - y_1(t) y_2(t)\big)}\Big[(1 - \gamma t) + y_1(t)(1 - t)\Big]. \tag{5}$$
To see $y_2'(t) < 0$ for all $t > T_{\mathrm{gel}}$: if $t \ge 1$, then $1 - t \le 0$ and $1 - \gamma t \le 1 - \gamma \le 0$ with at least one strict inequality (since $t > T_{\mathrm{gel}} = 1/\sqrt{\gamma}$ rules out $\gamma = t = 1$), so $(1 - \gamma t) + y_1(1 - t) < 0$; if $T_{\mathrm{gel}} < t < 1$, then $1 - t > 0$ and $y_1(t) < \gamma t$ give $(1 - \gamma t) + y_1(t)(1 - t) < (1 - \gamma t) + \gamma t(1 - t) = 1 - \gamma t^2 < 0$. Thus $y_2'(t) < 0$ on $(T_{\mathrm{gel}}, \infty)$ for all $\gamma \ge 1$.

### Step 2: Limits of the derivatives at gelation from above $t \downarrow T_{\mathrm{gel}}$
Set $s := \sqrt{\gamma} \ge 1$, so $T_{\mathrm{gel}} = 1/s$. As $t \downarrow 1/s$, we have $s_1(t), s_2(t) \uparrow 1$ strictly (by Theorem 1 and uniqueness of the fixed point $\mathbf{1}$ at $t = T_{\mathrm{gel}}$ in Lemma 0). Write $\varepsilon := t - 1/s > 0$, $p := 1 - s_1(t) > 0$, $q := 1 - s_2(t) > 0$, so $p, q \to 0^+$ as $\varepsilon \downarrow 0$. Taking $-\ln$ of (BP) gives
$$-\ln(1 - p) = \Big(\frac{1}{s} + \varepsilon\Big) q, \qquad -\ln(1 - q) = s^2\Big(\frac{1}{s} + \varepsilon\Big) p.$$
Using $-\ln(1 - z) = z + \frac{1}{2} z^2 + O(z^3)$ as $z \to 0^+$,
$$p + \frac{1}{2} p^2 + O(p^3) = \frac{1 + s\varepsilon}{s}\,q, \qquad q + \frac{1}{2} q^2 + O(q^3) = s p + s^2 \varepsilon p.$$
Multiplying the first relation by $\frac{s}{1 + s\varepsilon} = s - s^2\varepsilon + O(\varepsilon^2)$ yields
$$q = s p + \frac{s}{2} p^2 - s^2 \varepsilon p + O(p^3 + \varepsilon p^2 + \varepsilon^2 p).$$
Substituting into the second relation and dividing by $p > 0$ (since $p > 0$ for all $\varepsilon > 0$) gives
$$\frac{s(s + 1)}{2}\,p = 2 s^2 \varepsilon + O(p^2 + \varepsilon p + \varepsilon^2).$$
Moving $O(p^2 + \varepsilon p) = o(p)$ to the left-hand side and writing $O(\varepsilon^2) = o(\varepsilon)$ yields $\big(\frac{s(s+1)}{2} + o(1)\big)p = \big(2s^2 + o(1)\big)\varepsilon$, whence $\lim_{\varepsilon \downarrow 0} \frac{p}{\varepsilon} = \frac{4 s}{s + 1}$ and $\lim_{\varepsilon \downarrow 0} \frac{q}{\varepsilon} = \frac{4 s^2}{s + 1}$. Now $y_1(t) = s^2(1/s + \varepsilon)(1 - p)$ and $y_2(t) = (1/s + \varepsilon)(1 - q)$ yield:
- $\frac{y_1(1/s + \varepsilon) - s}{\varepsilon} = s^2 - s \frac{p}{\varepsilon} - s^2 p \to s^2 - \frac{4 s^2}{s + 1} = \frac{s^2(s - 3)}{s + 1} = \frac{\gamma(\sqrt{\gamma} - 3)}{\sqrt{\gamma} + 1}$,
- $\frac{y_2(1/s + \varepsilon) - 1/s}{\varepsilon} = 1 - \frac{1}{s}\frac{q}{\varepsilon} - q \to 1 - \frac{4 s}{s + 1} = -\frac{3s - 1}{s + 1}$.
To verify the derivative limits in (4) and (5), expand as $\varepsilon \downarrow 0$.
$$1 - y_1(t) y_2(t) = 1 - (1 + s\varepsilon)^2(1 - p)(1 - q) = p + q - 2s\varepsilon + o(\varepsilon) = \Big(\frac{4s + 4s^2}{s + 1} - 2s\Big)\varepsilon + o(\varepsilon) = 2s\varepsilon + o(\varepsilon),$$
while
$$(1 - t) + y_2(t)(1 - \gamma t) = (1 - 1/s - \varepsilon) + (1/s + \varepsilon - \tfrac{4s}{s+1}\varepsilon + o(\varepsilon))(1 - s - s^2\varepsilon) = \frac{2s(s-3)}{s+1}\varepsilon + o(\varepsilon)$$
Checking the exact coefficient of $\varepsilon$ in $(1 - t) + y_2(t)(1 - \gamma t)$:
$$-\varepsilon + (1 - s)\Big(1 - \frac{4s}{s+1}\Big)\varepsilon + \frac{1}{s}(-s^2\varepsilon) = \Big[-1 - s + (1 - s)\frac{1 - 3s}{s + 1}\Big]\varepsilon = \frac{-(s+1)^2 + (1-s)(1-3s)}{s+1}\varepsilon = \frac{2 s (s - 3)}{s + 1}\varepsilon.$$
Substituting into (4) gives
$$\lim_{t \downarrow 1/s} y_1'(t) = \frac{s}{(1/s)(2s\varepsilon)} \cdot \frac{2s(s - 3)}{s + 1}\varepsilon = \frac{s^2(s - 3)}{s + 1} = \frac{\gamma(\sqrt{\gamma} - 3)}{\sqrt{\gamma} + 1},$$
and similarly for (5): the $\varepsilon$-coefficient of $(1 - \gamma t) + y_1(t)(1 - t)$ is
$$-s^2 + (1 - 1/s)\frac{s^2(s - 3)}{s + 1} - s = \frac{-s(s+1)^2 + s(s-1)(s-3)}{s+1} = \frac{-2s(3s - 1)}{s + 1},$$
so $\lim_{t \downarrow 1/s} y_2'(t) = \frac{1/s}{(1/s)(2s\varepsilon)} \cdot \frac{-2s(3s - 1)}{s + 1}\varepsilon = -\frac{3\sqrt{\gamma} - 1}{\sqrt{\gamma} + 1} < 0$.

### Step 3: Exact Elimination of $y_2(t)$ and Cubic Factorization of $H_\gamma'(t)$
From (4), if $t \ge 1$ then $1 - t \le 0$ and $1 - \gamma t \le 1 - \gamma \le 0$ (not both zero since $t > T_{\mathrm{gel}}$), so $y_1'(t) < 0$ for all $t \ge 1$. In particular, when $\gamma = 1$, $T_{\mathrm{gel}} = 1$ and $y_1'(t) < 0$ on $(1, \infty)$.

Assume henceforth $\gamma > 1$ and restrict to $t \in (T_{\mathrm{gel}}, 1) = (1/\sqrt{\gamma}, 1)$. Here $1 - t > 0$ and $\gamma t > \sqrt{\gamma} > 1$, so $\gamma t - 1 > 0$. Define
$$\eta_\gamma(t) := \frac{1 - t}{\gamma t - 1}.$$
Notice $\eta_\gamma(t) > 0$, and $\eta_\gamma(t) < t \iff 1 - t < \gamma t^2 - t \iff \gamma t^2 > 1$, which holds throughout $(T_{\mathrm{gel}}, 1)$. Thus $\eta_\gamma(t) \in (0, t)$, and by (4) together with the strict convexity sign property (3) of $g_t = \psi_t - \mathrm{id}$,
$$\operatorname{sign}\big(y_1'(t)\big) = \operatorname{sign}\big(\eta_\gamma(t) - y_2(t)\big) = \operatorname{sign}\big(-g_t(\eta_\gamma(t))\big) = \operatorname{sign}\!\left(\ln\frac{\eta_\gamma(t)}{\psi_t(\eta_\gamma(t))}\right).$$
Define the explicit elementary function $H_\gamma : (T_{\mathrm{gel}}, 1) \to \mathbb{R}$ by
$$H_\gamma(t) := \ln\frac{\eta_\gamma(t)}{\psi_t(\eta_\gamma(t))} = \ln\!\left(\frac{1 - t}{t(\gamma t - 1)}\right) + \gamma t\big(1 - e^{-x_\gamma(t)}\big),$$
where $x_\gamma(t) := t - \eta_\gamma(t) = \frac{\gamma t^2 - 1}{\gamma t - 1} > 0$. Then for every $t \in (T_{\mathrm{gel}}, 1)$,
$$\operatorname{sign}\big(y_1'(t)\big) = \operatorname{sign}\big(H_\gamma(t)\big), \tag{6}$$
with boundary limits $\lim_{t \downarrow T_{\mathrm{gel}}} H_\gamma(t) = 0$ and $\lim_{t \uparrow 1} H_\gamma(t) = -\infty$.

Now differentiate $H_\gamma(t)$ with respect to $t$. Note the algebraic identity
$$1 - x_\gamma(t) = 1 - t + \frac{1 - t}{\gamma t - 1} = \frac{\gamma t(1 - t)}{\gamma t - 1} = \gamma t\,\eta_\gamma(t).$$
Using $\eta_\gamma'(t) = -\frac{\gamma - 1}{(\gamma t - 1)^2}$, direct differentiation yields the exact factorization
$$H_\gamma'(t) = \frac{1 - (1 - x_\gamma(t))\,e^{-x_\gamma(t)}}{t(1 - t)(\gamma t - 1)}\,P_\gamma(t), \tag{7}$$
where $P_\gamma(t)$ is the cubic polynomial
$$P_\gamma(t) := -\gamma^2 t^3 + (\gamma^2 + 2\gamma) t^2 - 3\gamma t + 1.$$
Since $x_\gamma(t) > 0$, we have $(1 - x)e^{-x} < 1$ for all $x > 0$ (obvious if $x \ge 1$, and from $e^x > 1 > 1 - x$ if $0 < x < 1$). Since $t(1 - t)(\gamma t - 1) > 0$ on $(T_{\mathrm{gel}}, 1)$, equation (7) gives
$$\operatorname{sign}\big(H_\gamma'(t)\big) = \operatorname{sign}\big(P_\gamma(t)\big) \qquad \forall t \in (T_{\mathrm{gel}}, 1). \tag{8}$$

### Step 4: Exact Root Structure of $P_\gamma(t)$ and 1-Variable Reduction to $\mathcal{H}(u)$
Observe that for $t \in (T_{\mathrm{gel}}, 1)$, setting $u := \gamma t$ gives $u \in (\sqrt{\gamma}, \gamma)$, and $P_\gamma(t)$ is **linear in $t$** when written in terms of $(u, t)$:
$$P_\gamma(t) = t(-u^2 + 2u) + (u^2 - 3u + 1). \tag{9}$$
Check the values and endpoints of $P_\gamma$:
- $P_\gamma(0) = 1 > 0$;
- $P_\gamma(1/\gamma) = -1/\gamma + (1 + 2/\gamma) - 3 + 1 = 1/\gamma - 1 < 0$ (since $\gamma > 1$);
- $P_\gamma(1/\sqrt{\gamma}) = (\sqrt{\gamma} - 3)(\sqrt{\gamma} - 1)$;
- $P_\gamma(1) = -(\gamma - 1) < 0$;
- $\lim_{t \to +\infty} P_\gamma(t) = -\infty$.
Since $P_\gamma(0) > 0 > P_\gamma(1/\gamma)$, $P_\gamma$ has at least one root $r_0 \in (0, 1/\gamma) \subset (0, T_{\mathrm{gel}})$ (in fact unique in $[0, 1/\gamma]$, since $P_\gamma'(t) = \gamma(-3\gamma t^2 + 2(\gamma+2)t - 3) < 0$ on $[0, 1/\gamma]$). Since $P_\gamma$ has degree $3$, it can have **at most two** roots in $[T_{\mathrm{gel}}, \infty)$ (and in particular at most two roots in $(T_{\mathrm{gel}}, 1)$).

Moreover, the discriminant of $P_\gamma(t)$ with respect to $t$ is
$$\operatorname{Disc}_t(P_\gamma) = \gamma^3(\gamma - 1)^2(5\gamma - 32).$$
We analyze the three ranges of $\gamma > 1$:

- **Case A ($1 < \gamma \le 32/5$):** For $1 < \gamma < 32/5$, $\operatorname{Disc}_t(P_\gamma) < 0$, so $P_\gamma$ has only one real root (namely $r_0 < 1/\gamma < T_{\mathrm{gel}}$). Since $P_\gamma(1) < 0$, $P_\gamma(t) < 0$ on $(T_{\mathrm{gel}}, 1)$. At $\gamma = 32/5$, $P_{32/5}(t) = -\frac{1}{25}(8t - 5)^2(16t - 1) \le 0$ on $(T_{\mathrm{gel}}, 1)$ since $T_{\mathrm{gel}} = \sqrt{5/32} > 1/16$, vanishing only at the isolated double root $t = 5/8$. In both subcases, $H_\gamma$ is strictly decreasing on $(T_{\mathrm{gel}}, 1)$ from $H_\gamma(T_{\mathrm{gel}}^+) = 0$, so $H_\gamma(t) < 0$ (hence $y_1'(t) < 0$) everywhere on $(T_{\mathrm{gel}}, 1)$.

- **Parametrization of all critical points of $H_\gamma$ in $(T_{\mathrm{gel}}, 1)$ for $\gamma > 32/5$:**
  Suppose $P_\gamma(t) = 0$ with $t \in (T_{\mathrm{gel}}, 1)$ and set $u = \gamma t > \sqrt{\gamma} > 1$. Note $u \ne 2$, because evaluating (9) at $u = 2$ gives $P_\gamma = 4 - 6 + 1 = -1 \ne 0$. Hence solving (9) gives $t = t(u) := \frac{u^2 - 3u + 1}{u(u - 2)}$, and direct algebra yields
  $$1 - t(u) = \frac{u - 1}{u(u - 2)}, \qquad u\,t(u) - 1 = \frac{(u - 1)(u - 3)}{u - 2}.$$
  Since $u > 1$, the condition $t(u) < 1$ requires $u > 2$, and then the condition $t(u) > 1/\sqrt{\gamma} \iff \gamma t(u)^2 > 1 \iff u\,t(u) > 1$ holds **if and only if $u > 3$**.
  For every $u > 3$, solving (9) uniquely determines
  $$t(u) = \frac{u^2 - 3u + 1}{u(u - 2)} \in (0, 1), \qquad \gamma(u) = \frac{u}{t(u)} = \frac{u^2(u - 2)}{u^2 - 3u + 1},$$
  $$\eta(u) = \frac{1 - t(u)}{u - 1} = \frac{1}{u(u - 2)}, \qquad x(u) = t(u) - \eta(u) = \frac{u - 3}{u - 2} \in (0, 1).$$
  Differentiating $\gamma(u)$ gives
  $$\gamma'(u) = \frac{u(u - 4)(u - 1)^2}{(u^2 - 3u + 1)^2}.$$
  Hence on $(3, 4)$, $\gamma(u)$ decreases strictly from $\gamma(3) = 9$ to $\gamma(4) = 32/5$; on $(4, \infty)$, $\gamma(u)$ increases strictly from $\gamma(4) = 32/5$ to $+\infty$.

  Substituting $(t(u), \gamma(u))$ into $H_\gamma(t)$ yields the explicit 1-variable function
  $$\mathcal{H}(u) := H_{\gamma(u)}(t(u)) = u\big(1 - e^{-\frac{u - 3}{u - 2}}\big) - \ln(u^2 - 3u + 1), \qquad u \ge 3.$$
  Differentiating $\mathcal{H}(u)$ gives
  $$\mathcal{H}'(u) = \frac{(u - 4)(u - 1)}{(u - 2)^2(u^2 - 3u + 1)}\,\Big[(u - 2)^2 - (u^2 - 3u + 1)\,e^{-\frac{u - 3}{u - 2}}\Big].$$
  Putting $w := \frac{u - 3}{u - 2} \in (0, 1)$ (so $u - 2 = \frac{1}{1 - w}$ and $u^2 - 3u + 1 = (u - 2)^2 + (u - 2) - 1 = \frac{1 + w - w^2}{(1 - w)^2}$), the bracket equals
  $$\frac{1 - (1 + w - w^2)\,e^{-w}}{(1 - w)^2} > 0 \qquad \forall w \in (0, 1),$$
  because $e^w > 1 + w > 1 + w - w^2$ for all $w > 0$. Consequently, $\operatorname{sign}(\mathcal{H}'(u)) = \operatorname{sign}(u - 4)$ for all $u > 3$!
  - Since $\mathcal{H}(3) = 0$ and $\mathcal{H}'(u) < 0$ on $(3, 4)$, we have **$\mathcal{H}(u) < 0$ for all $u \in (3, 4]$**, with $\mathcal{H}(4) = 4(1 - e^{-1/2}) - \ln 5 \approx -0.03556 < 0$.
  - On $(4, \infty)$, $\mathcal{H}'(u) > 0$, and at $u = 5$ we have $\mathcal{H}(5) = 5(1 - e^{-2/3}) - \ln 11 > 0$: indeed, $e^{2/3} > 1 + \frac{2}{3} + \frac{2}{9} + \frac{4}{81} + \frac{2}{243} = \frac{473}{243}$ implies $5(1 - e^{-2/3}) > \frac{1150}{473} > 2.431$, whereas $e^{2.4} = e^2 e^{0.4} > 2.718^2 \cdot (1 + 0.4 + 0.08 + 0.01) = 11.0074\dots > 11$ implies $\ln 11 < 2.4$. Thus $\mathcal{H}$ has a **unique zero $u_c \in (4, 5)$**, and since $\gamma(5) = \frac{25 \cdot 3}{25 - 15 + 1} = \frac{75}{11} < 9$, we obtain $\gamma_c := \gamma(u_c) \in (32/5, 75/11) \subset (6.4, 9)$.

- **Case B ($32/5 < \gamma < 9$):** By the monotonicity of $\gamma(u)$ on $(3, 4)$ and $(4, \infty)$, there exist unique $u_-(\gamma) \in (3, 4)$ and $u_+(\gamma) \in (4, \infty)$ with $\gamma(u_\pm(\gamma)) = \gamma$, yielding the exact two roots $T_{\mathrm{gel}} < t_-(\gamma) < t_+(\gamma) < 1$ of $P_\gamma$ in $(T_{\mathrm{gel}}, 1)$ (since $t'(u) = \frac{u^2 - 2u + 2}{u^2(u-2)^2} > 0$, $t(u)$ is strictly increasing on $(3, \infty)$!). Thus $H_\gamma$ is strictly decreasing on $(T_{\mathrm{gel}}, t_-)$ from $0$ to $H_\gamma(t_-) = \mathcal{H}(u_-) < 0$, strictly increasing on $(t_-, t_+)$ to $H_\gamma(t_+) = \mathcal{H}(u_+)$, and strictly decreasing on $(t_+, 1)$ to $-\infty$.
  - If $32/5 < \gamma < \gamma_c$: $u_+(\gamma) < u_c$, so $H_\gamma(t_+) = \mathcal{H}(u_+) < 0$, hence $H_\gamma(t) < 0$ and $y_1'(t) < 0$ throughout $(T_{\mathrm{gel}}, 1)$.
  - If $\gamma = \gamma_c$: $u_+(\gamma_c) = u_c$, so $H_{\gamma_c}(t) < 0$ on $(T_{\mathrm{gel}}, 1) \setminus \{t_c\}$ and $H_{\gamma_c}(t_c) = 0$; hence $y_1$ is strictly decreasing on $(T_{\mathrm{gel}}, \infty)$ with $y_1'(t_c) = 0$. To verify that $t_c$ is a genuine horizontal inflection point ($y_1''$ changes sign from $+$ to $-$ at $t_c$): since $\gamma_c > 32/5$, $t_c = t_+(\gamma_c)$ is a simple root of $P_{\gamma_c}$ crossing from $+$ to $-$, so $P_{\gamma_c}'(t_c) < 0$ and differentiating (7) at $t_c$ gives $H_{\gamma_c}''(t_c) < 0$. Setting $\delta(t) := \eta_{\gamma_c}(t) - y_2(t)$, we have $y_1'(t) = C(t)\delta(t)$ with $C(t) := \frac{y_1(t)(\gamma_c t - 1)}{t(1 - y_1(t)y_2(t))} > 0$, while $H_{\gamma_c}(t) = F(t, \delta(t))$ where $F(t, \delta) := -\ln\!\big(1 + g_t(y_2(t) + \delta)/\eta_{\gamma_c}(t)\big)$ satisfies $F(t, 0) \equiv 0$ and $\partial_\delta F(t, 0) = \frac{1 - y_1(t)y_2(t)}{\eta_{\gamma_c}(t)} > 0$. From $H_{\gamma_c}(t_c) = H_{\gamma_c}'(t_c) = 0 > H_{\gamma_c}''(t_c)$, the chain rule yields $\delta(t_c) = \delta'(t_c) = 0$ and $\partial_\delta F(t_c, 0)\delta''(t_c) = H_{\gamma_c}''(t_c) < 0$, hence $\delta''(t_c) < 0$. Therefore $y_1'(t_c) = y_1''(t_c) = 0$ and $y_1'''(t_c) = C(t_c)\delta''(t_c) < 0$.
  - If $\gamma_c < \gamma < 9$: $u_+(\gamma) > u_c$, so $H_\gamma(t_-) < 0 < H_\gamma(t_+)$ and $H_\gamma(1^-) = -\infty$. By the Intermediate Value Theorem and strict monotonicity on each subinterval, $H_\gamma$ (and hence $y_1'$) has **exactly two zeros** $t_{\min}(\gamma) \in (t_-, t_+)$ and $t_{\max}(\gamma) \in (t_+, 1)$, with signs $-, +, -$.

- **Case C ($\gamma \ge 9$):** Here $\gamma(u) \in [32/5, 9)$ on $(3, 4]$, so $\gamma(u) = \gamma$ has no solution in $(3, 4]$ and a **unique** solution $u_+(\gamma) \in (4, \infty)$; since $\gamma(5) = 75/11 < 9 \le \gamma$ and $\gamma(u)$ is strictly increasing on $(4, \infty)$, we have $u_+(\gamma) \ge u_+(9) > 5 > u_c$ (numerically $u_+(9) \approx 7.605$). Thus $P_\gamma$ has a unique root $t_+(\gamma) = t(u_+(\gamma)) \in (T_{\mathrm{gel}}, 1)$. Since $P_\gamma(1) = -(\gamma - 1) < 0$, we have $P_\gamma > 0$ on $(T_{\mathrm{gel}}, t_+)$ and $P_\gamma < 0$ on $(t_+, 1)$ (check: at $\gamma = 9$, $P_9(1/3) = 0$ and $P_9'(1/3) = -243(1/9) + 198(1/3) - 27 = 12 > 0$; for $\gamma > 9$, $P_\gamma(T_{\mathrm{gel}}) > 0$). Therefore $H_\gamma$ increases strictly from $H_\gamma(T_{\mathrm{gel}}^+) = 0$ to $H_\gamma(t_+) = \mathcal{H}(u_+) > 0$ on $(T_{\mathrm{gel}}, t_+)$, then decreases strictly from $H_\gamma(t_+) > 0$ to $-\infty$ on $(t_+, 1)$. Hence $H_\gamma$ (and $y_1'$) has a **unique zero** $t_{\max}(\gamma) \in (t_+, 1)$, with $y_1' > 0$ on $(T_{\mathrm{gel}}, t_{\max}(\gamma))$ and $y_1' < 0$ on $(t_{\max}(\gamma), \infty)$. $\square$

### Critical derivatives in Lean

[`Critical.lean`](CoalescentLambert/Critical.lean) holds $\gamma=\gamma_c$ fixed. Put $u=u_c$, $T=t_c$, $a(t)=y_1(\gamma,t)$ and $b(t)=y_2(\gamma,t)$. On $t>1/\sqrt{\gamma}$ we have $ab<1$. Write
$$R(t)=\frac{a}{t(1-ab)},\qquad F(t)=1-t+(1-\gamma t)b.$$
The branch equations imply $a'=RF$ and $b'=b(1/t-\gamma+a')$. Substituting $a'=RF$ makes both right sides smooth functions of $(t,a,b)$ where the denominators are nonzero. Iterating these identities justifies differentiation near $T$.

Evaluate the differentiated identities at $T$, where $\gamma T=u$ and $a'=0$. Since $R>0$, we have $F=0$, so $b=(1-T)/(u-1)=1/[u(u-2)]$. Hence $b'=b(1-u)/T$ and
$$F'=-1-\gamma b+(1-u)b'=0,\qquad a''=R'F+RF'=0.$$
From $b''=b'(1/T-\gamma)+b(-1/T^2+a'')=1/T^2$ we get
$$F''=(1-u)b''-2\gamma b'=-\frac{(u-1)(u-4)}{(u-2)T^2}.$$
Thus $a'''=R F''$, giving
$$(1-ab)a'''=-\frac{a(u-1)(u-4)}{T^3(u-2)}<0.$$
The sign follows from $u>4$, $a>0$ and $ab<1$. This proves the strict third derivative inequality in `lambert_critical_derivatives`.
