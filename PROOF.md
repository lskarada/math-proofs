# All-$n$ Pairwise Negative Correlation for the Random Minimum Spanning Tree of $K_{n,n}$ and Exact Bipartite Coalescent Identities

**Author:** Lance Skarada  
[Lean specification](Challenge.lean) · [Solution](Solution.lean) · Lean 4.36.0

Give the edges of $K_{n,n}$ independent real weights with a common atomless law. For all $n\ge 2$, Lean proves that the minimum spanning tree $T$ is almost surely unique and that any two distinct edges $e,f$ satisfy
$$
\mathbb P(e,f\in T)<\mathbb P(e\in T)\mathbb P(f\in T)
=\left(\frac{2n-1}{n^2}\right)^2.
$$
Each marginal is $(2n-1)/n^2$. The weights induce a uniform random order. A cut exchange shows that Kruskal’s algorithm selects the minimizing tree. The proof computes the adjacent and disjoint joint probabilities from the finite coalescent.

The disjoint proof combines direct evaluation at $n=2$, an exact triangular table for $3\le n\le 16$ and a rational potential for $n\ge 17$. The C++ appendix checks the small cases independently of Lean.

Lean also proves the two-row sampling law for $K_{2,n}$ and the percolation identity (4) with its lower bound at each $0<p<1$. For rectangular graphs, Lean proves the degree identity (2) using integrals of independent percolation expectations. For rate-one exponential weights, these integrals give the expected tree length and expected integrated skewed imbalance. In the balanced case Lean proves the integrated imbalance bound $4-2/n-n/(2n-1)$ and equality $7/3$ at $n=2$.

[Gupta, Problem 7.4](https://arxiv.org/pdf/2608.06816v1#page=18) asks several questions. This project addresses the balanced complete bipartite case of its opening question. [Tang and Zhang, Remark 1.2](https://arxiv.org/pdf/2605.01444v2#page=2) give the large-$n$ result for disjoint edges. [Scott Schubr, edition 4, §§9–10](https://research.luminaryoddities.org/LO-2026-0136/v/4) already states the all-$n$ balanced result in Theorem 9.1. Proposition 9.2 gives the balanced degree identity, the proof of Lemma 9.4 gives the conditional product formula used in (4) and Theorem 10.1(1) gives the $K_{2,n}$ covariances. Schubr credits the conditioning method of [van Hintum and Lammers](https://doi.org/10.1016/j.ejc.2018.10.002) in §9.3. In Proposition 10.4 of [edition 5](https://research.luminaryoddities.org/LO-2026-0136/v/5) and [edition 6](https://research.luminaryoddities.org/LO-2026-0136/v/6), Schubr gives the row and column degree moments for $K_{m,n}$. Multiplying those formulas by $m^2$ and $n^2$, respectively, and adding them gives the rectangular skewed-imbalance identity used here. No priority claim is made.

[Babson et al., Appendix C.1](https://arxiv.org/pdf/2407.20226v1#page=35) give the uniform spanning tree law for generalized theta graphs with equal path lengths. Taking $n\ge 3$ paths of length two gives the uniform tree distribution on $K_{2,n}$. For $n=2$ the graph is a four-cycle and the same conclusion follows by symmetry. The sampling law here also records which edge is cheaper in the column where both are kept. The tree alone does not determine that bit.

The [earlier Lean development by Lance Skarada](https://github.com/lskarada/math-proofs/tree/b3d6efce0ddc09d79d05053c76ac756a2fc50308/results/mst_bipartite_knn_pnc) gives the adjacent result and the two outer ranges for disjoint pairs. See also the [earlier standalone project](https://github.com/lskarada/bipartite-mst-pnc/tree/63238df4c2eb1aca33c3d9c502ce049c3cd8a08b). The weighted merges and degree increment also appear in Schubr’s §9.1. This revision proves the fourteen intervening cases and connects the coalescent calculation to the minimum spanning tree under the product law.


## Setup and Notation

Let $K_{m,n} = (L \sqcup R, E)$ be the complete bipartite graph with parts $|L| = m \ge 2$ and $|R| = n \ge 2$, and assign i.i.d. real edge weights $(W_e)_{e \in E}$ with a common atomless law. The common rank ordering is uniform, so the spanning tree law is independent of the weight distribution. All process times and length identities below use rate-one exponential weights. Let $T_{\min}$ denote the almost surely unique minimum spanning tree (MST) of $K_{m,n}$, and let $p_0 := \mathbb{P}(e \in T_{\min}) = \frac{m + n - 1}{mn}$ be the common edge inclusion probability.

Because the part-preserving group $S_m\times S_n$ acts transitively on edges and has three edge-pair orbits — adjacent pairs meeting at an $L$-vertex (probability $p_L$), adjacent pairs meeting at an $R$-vertex (probability $p_R$), and vertex-disjoint pairs (probability $p_{\mathrm{disj}}$) — pairwise negative correlation (p-NC) for $T_{\min}$ is the statement that $p_L < p_0^2$, $p_R < p_0^2$, and $p_{\mathrm{disj}} < p_0^2$. When $m = n$, $p_L = p_R =: p_{\mathrm{adj}}$ by part symmetry.

Define the factorial second degree moments
$$\Phi_L := \sum_{u \in L} \deg_{T_{\min}}(u)\big(\deg_{T_{\min}}(u) - 1\big), \qquad \Phi_R := \sum_{v \in R} \deg_{T_{\min}}(v)\big(\deg_{T_{\min}}(v) - 1\big), \qquad \Phi := \Phi_L + \Phi_R.$$
Counting unordered edge pairs in $T_{\min}$ gives the exact algebraic relations
$$p_L = \frac{\mathbb{E}[\Phi_L]}{mn(n - 1)}, \qquad p_R = \frac{\mathbb{E}[\Phi_R]}{mn(m - 1)}, \qquad p_{\mathrm{disj}} = \frac{(m + n - 1)(m + n - 2) - \mathbb{E}[\Phi_L] - \mathbb{E}[\Phi_R]}{mn(m - 1)(n - 1)}. \tag{1}$$

Let $G_t$ ($t \ge 0$) be the Erdős–Rényi bipartite graph process $\{e \in E : W_e \le t\} \sim G(m, n; 1 - e^{-t})$, and let $\mathcal{C}(G_t) = \{C_1(t), \dots, C_{\kappa(t)}(t)\}$ be its connected components, where $C_i(t)$ has $(a_i(t), b_i(t))$ vertices in $(L, R)$, total size $s_i(t) := a_i(t) + b_i(t)$, and imbalance $d_i(t) := a_i(t) - b_i(t)$. The discrete jump chain of Kruskal's algorithm is the **cross-multiplicative coalescent** (`arXiv:1702.07764`): from a partition $S = \{(a_1, b_1), \dots, (a_k, b_k)\}$ of $(m, n)$ with $k \ge 2$ components, each unordered pair $(C_i, C_j)$ merges at rate $w_{ij} := a_i b_j + b_i a_j$, with total cross-edge count $Z(S) := \sum_{1 \le i < j \le k} w_{ij} = mn - \sum_{i=1}^k a_i b_i > 0$. Every state $S$ reachable from the initial singleton state $S_{\mathrm{init}} = \{(1, 0)^m, (0, 1)^n\}$ is **bipartite-valid**: every component $C_i$ with $s_i \ge 2$ satisfies $a_i \ge 1$ and $b_i \ge 1$ (equivalently $|d_i| \le s_i - 2$ and $s_i \equiv d_i \pmod 2$). Let $L_{m,n} := \sum_{e \in T_{\min}} W_e = \int_0^\infty (\kappa(t) - 1)\,dt$ be the $\mathrm{Exp}(1)$ MST length.

---

## Main Theorems

### Theorem 1 (Exact Finite-$(m, n)$ Skewed-Imbalance Master Identity for $K_{m,n}$)
For all integers $m, n \ge 2$, define the skewed component imbalances $D_i(t) := n a_i(t) - m b_i(t)$ (which satisfy $\sum_{i=1}^{\kappa(t)} D_i(t) = 0$ identically) and the total skewed-imbalance integral
$$\mathrm{Imb}_{m,n} := \int_0^\infty \sum_{i=1}^{\kappa(t)} \big(n a_i(t) - m b_i(t)\big)^2\,dt.$$
Then
$$m^2\,\mathbb{E}[\Phi_L] + n^2\,\mathbb{E}[\Phi_R] = 2(m + n)^2(m + n - 1) - 2mn(m + n)\,\mathbb{E}[L_{m,n}] - 2\,\mathbb{E}[\mathrm{Imb}_{m,n}]. \tag{2}$$
In particular, when $m = n$, setting $\mathrm{Imb}_{n,n}^{\mathrm{bal}} := n^{-2}\mathrm{Imb}_{n,n} = \int_0^\infty \sum_{i=1}^{\kappa(t)} (a_i(t) - b_i(t))^2\,dt$,
$$\mathbb{E}[\Phi] = 8(2n - 1) - 4n\,\mathbb{E}[L_{n,n}] - 2\,\mathbb{E}[\mathrm{Imb}_{n,n}^{\mathrm{bal}}], \qquad \mathbb{E}\big[\deg_{T_{\min}}(x)^2\big] = \frac{10(2n - 1)}{2n} - 2\,\mathbb{E}[L_{n,n}] - \frac{1}{n}\,\mathbb{E}[\mathrm{Imb}_{n,n}^{\mathrm{bal}}]. \tag{3}$$

### Theorem 2 (Exact Closed-Form Strict p-NC for $K_{2,n}$)
For every integer $n \ge 2$, the random MST of $K_{2,n}$ satisfies exact closed-form strict pairwise negative correlation for all three edge-pair types:
$$p_0 = \frac{n + 1}{2n}, \qquad p_L = p_{\mathrm{disj}} = p_0^2 - \frac{1}{4n^2} < p_0^2, \qquad p_R = p_0^2 - \frac{(n - 1)^2}{4n^2} < p_0^2.$$

### Theorem 3 (Exact Positive-Sum Percolation Inequality $P_{LR}(p) > P_{LL}(p)$ and Imbalance Bound)
Let $n \ge 2$, $p \in (0, 1)$, and $q := 1 - p$. In the bipartite Erdős–Rényi graph $G(n, n; p)$, let $P_{LR}(p) := \mathbb{P}(u_1 \leftrightarrow v_1)$ and $P_{LL}(p) := \mathbb{P}(u_1 \leftrightarrow u_2)$ for distinct $u_1, u_2 \in L$ and $v_1 \in R$. Set $\pi(a, b) := q^a + q^b - q^{a+b}$. Then
$$P_{LR}(p) - P_{LL}(p) = \frac{q}{2(n - 1)}\,\mathbb{E}_{H \sim G(n-1,n-1;p)}\!\left[\sum_{C \in \mathcal{C}(H)} (a_C - b_C)(q^{b_C} - q^{a_C}) \prod_{C' \in \mathcal{C}(H) \setminus \{C\}} \pi(a_{C'}, b_{C'})\right] > 0. \tag{4}$$
Consequently, $P_{LR}(p) - P_{LL}(p) \ge p\,q^{2n - 2}$ for all $p \in (0, 1)$, and
$$\mathbb{E}[\mathrm{Imb}_{n,n}^{\mathrm{bal}}] \le 4 - \frac{2}{n} - \frac{n}{2n - 1} \qquad \forall n \ge 2$$
(with equality at $n = 2$: $\mathbb{E}[\mathrm{Imb}_{2,2}^{\mathrm{bal}}] = \frac{7}{3}$).

### Theorem 4 (All-$n$ Strict Pairwise Negative Correlation for the Random MST of $K_{n,n}$)
For every integer $n \ge 2$, the random minimum spanning tree of $K_{n,n}$ satisfies strict pairwise negative correlation:
$$p_{\mathrm{adj}} < p_0^2 \qquad \text{and} \qquad p_{\mathrm{disj}} < p_0^2.$$
The isolated-vertex estimate in Theorem 3 retains the additional subtraction $n/(2n-1)$ in the integrated imbalance bound. Lean proves the fixed-parameter probability estimate and integrates it against the graph law in `theorem1_iid_moments`. In Schubr’s notation $\Sigma_n=2\mathbb{E}[L_{n,n}]+\mathbb{E}[\mathrm{Imb}_{n,n}^{\mathrm{bal}}]/n$, giving the second identity in (3).

---

## Proof of Theorem 1

In Lean, `theorem1` and `theorem1_balanced` are identities of finite coalescent expectations. At each nonterminal state $S$ the rewards for length and integrated skewed imbalance are $(k-1)/Z$ and $\sum_i D_i^2/Z$. The exponential holding times below explain why these rewards represent the time integrals in (2).

Condition on the current Kruskal forest $F$ with component partition $S = \{(a_1, b_1), \dots, (a_k, b_k)\}$ of $(m, n)$ ($k \ge 2$). Each component $C_i$ is a bipartite tree with $a_i + b_i - 1$ edges, and every edge has one endpoint in $L$ and one in $R$, so deterministically
$$\sum_{u \in C_i \cap L} \deg_F(u) = \sum_{v \in C_i \cap R} \deg_F(v) = a_i + b_i - 1.$$
By the memoryless property of i.i.d. $\mathrm{Exp}(1)$ edge weights, the next accepted edge $e = (u, v)$ is uniform among all $Z = mn - \sum_{i=1}^k a_i b_i$ cross-edges between distinct components, independently of the internal structure of $F$. Adding $e = (u, v)$ increases $\Phi_L$ by $2\deg_F(u)$ and $\Phi_R$ by $2\deg_F(v)$. Summing $2\deg_F(u)$ over all $Z$ cross-edges (each $u \in C_i \cap L$ has $n - b_i$ cross-edges to $R \setminus C_i$; note that if $a_i = 0$, bipartite validity forces $b_i = 1$ and $a_i + b_i - 1 = 0$) gives
$$\mathbb{E}[\Delta \Phi_L \mid S] = \frac{2}{Z}\sum_{i=1}^k (n - b_i)(a_i + b_i - 1).$$
Expanding $\sum_{i=1}^k (n - b_i)(a_i + b_i - 1) = n(m + n - k) - \sum_i a_i b_i - \sum_i b_i^2 + n$ and substituting $\sum_i a_i b_i = mn - Z$ yields
$$\mathbb{E}[\Delta \Phi_L \mid S] = 2 + \frac{2}{Z}\Big(n(n - k + 1) - \sum_{i=1}^k b_i^2\Big), \qquad \mathbb{E}[\Delta \Phi_R \mid S] = 2 + \frac{2}{Z}\Big(m(m - k + 1) - \sum_{i=1}^k a_i^2\Big).$$
Now use the identity $m^2 \sum_i b_i^2 + n^2 \sum_i a_i^2 = \sum_i (n a_i - m b_i)^2 + 2mn\sum_i a_i b_i = \sum_i D_i^2 + 2m^2 n^2 - 2mn Z$:
$$\begin{aligned}
m^2\,\mathbb{E}[\Delta \Phi_L \mid S] + n^2\,\mathbb{E}[\Delta \Phi_R \mid S]
&= 2(m^2 + n^2) + \frac{2}{Z}\Big[2m^2 n^2 - mn(m + n)(k - 1) - \big(\sum_i D_i^2 + 2m^2 n^2 - 2mn Z\big)\Big] \\
&= 2(m + n)^2 - \frac{2mn(m + n)(k - 1)}{Z} - \frac{2}{Z}\sum_{i=1}^k D_i^2.
\end{aligned}$$
Because the holding time in state $S$ is $\mathrm{Exp}(Z)$ with mean $1/Z$, summing over all $m + n - 1$ accepted mergers yields (2) directly. Specializing $m = n$ and dividing (2) by $n^2$ yields the first identity of (3); adding $2(2n - 1)$ (since $\sum_v \deg(v)^2 = \Phi + 2(2n - 1)$) and dividing by $2n$ via vertex transitivity of $K_{n,n}$ yields the second identity of (3). $\square$

---

### A direct integral argument in Lean

The formal proof of (2) uses the entire edge order. Let $S$ be the set of revealed edges, $K(S)$ its number of components minus one, $Z(S)$ the number of edges between components and $W(S)$ the sum of squared skewed imbalances. For any statistic $A$ vanishing at the full graph, define $v$ by backward recursion with $v(E)=0$ and

$$\sum_{e\notin S}\big(v(S)-v(S\cup\{e\})\big)=A(S).$$

For independent retention with probability $1-e^{-t}$, differentiate the finite product formula for $\mathbb E[v(G_t)]$. For each edge, pair every configuration omitting that edge with the one including it. Their differentiated edge factors have opposite signs. The missing-edge probability $e^{-t}$ is exactly the derivative of the retention probability. Thus the derivative of the expectation is $-\mathbb E[A(G_t)]$. Each nonzero summand in the expectation of $A$ contains a factor $e^{-t}$, so integration gives $v(\varnothing)=\int_0^\infty\mathbb E[A(G_t)]\,dt$. For $A=Z$ take $v=K$ to obtain $m+n-1$.

Take $A=2(m+n)^2 Z-2mn(m+n) K-2W$. By the degree calculation above this equals the sum of the increments of the weighted factorial moment over all remaining choices. Each rejected edge has increment zero. The moment plus $v(S)$ therefore averages to its current value after the next draw. The formal induction in [RectDraw](BipartiteMstPnc/RectDraw.lean) multiplies by the probability of each order prefix, so even zero-probability prefixes cause no division problem.

For exponential weights the number of final tree edges heavier than $t$ equals $K(G_t)$. Integrating these counts recovers total length. [RectLength](BipartiteMstPnc/RectLength.lean) applies Tonelli to this identity and to $W$ under the product law. [RectVertex](BipartiteMstPnc/RectVertex.lean) verifies vertex transitivity at the level of the minimizing-tree probabilities and derives the fixed-vertex identity in (3).

---

## Proof of Theorem 2

Write $W_{ij}$ for the edge weight from row $u_i$ to column $v_j$. On the probability-one event of distinct weights, let $X_j\in\{1,2\}$ be the row of the cheaper edge in column $j$. Put $M_j=\max(W_{1j},W_{2j})$ and $J=\arg\min_j M_j$.

The cut isolating $v_j$ forces $(u_{X_j},v_j)$ into every minimum spanning tree. These $n$ edges form two stars, allowing an isolated row. Any one of the remaining edges joins the stars and completes a spanning tree. Its extra cost is the maximum in its column, so the unique minimizer uses both edges of column $J$ and just the cheaper edge in each other column.

The strict inequalities defining a label $(J,X)$ give a measurable cell. The $n2^n$ cells partition the event of distinct weights. Permutations of the columns can move $J$ to any column, and swapping the weights within any chosen columns changes exactly the corresponding bits of $X$ while preserving every maximum. All these permutations preserve the product law. Thus each cell has probability $1/(n2^n)$, as proved by `theorem2_iid_sampling`. The bit $X_J$ is still fair even though the tree includes both edges of that column.

The [transfer lemma](BipartiteMstPnc/TwoRowLaw.lean) converts a tree event into a count of labels. In the finite model, `theorem2` computes the probabilities for one edge and representatives of the three pair types. For a given edge, its column is doubled with probability $1/n$ and otherwise its row is selected with probability $1/2$. Two edges in the same column are both kept exactly when that column is doubled. Hence
$$p_0=\frac{1}{n}+\frac{n-1}{2n}=\frac{n+1}{2n},\qquad
p_R=\frac{1}{n}=p_0^2-\frac{(n-1)^2}{4n^2}.$$
For two specified edges in different columns, the probability of keeping both is $1/2$ if one of them is doubled and $1/4$ otherwise, regardless of the specified rows. Thus
$$p_L=p_{\mathrm{disj}}=\frac{2}{n}\cdot\frac12+\frac{n-2}{n}\cdot\frac14
=\frac{n+2}{4n}=p_0^2-\frac{1}{4n^2}.$$
Both subtractions are strictly positive for $n\ge 2$. $\square$

---

## Proof of Theorem 3

### Conditioning at fixed $p$

Mark $u\in L$ and $v\in R$ in $G(n,n;p)$ and write $m=n-1$. For a fixed $x\in L\setminus\{u\}$, set $D=P_{LR}(p)-P_{LL}(p)$. Write $I_{ab}$ for the indicator that $a$ and $b$ are connected. Then
$$
D=\mathbb E[I_{uv}(1-I_{ux})-(1-I_{uv})I_{xu}]
=\mathbb E[(1-I_{uv})(I_{xv}-I_{xu})].
$$
For the second equality, exchange $u$ and $x$ in the first term. On $\{x\leftrightarrow v\}$, the events $u\leftrightarrow x$ and $u\leftrightarrow v$ agree. This [exchange](BipartiteMstPnc/PercExchange.lean) takes place under the full graph law, before fixing the graph left after deletion. Summing over the $m$ choices of $x$ and adding the transposed expression gives
$$
2mD=\mathbb E\!\left[(1-I_{uv})\left(
\sum_{x\in L\setminus\{u\}}(I_{xv}-I_{xu})
+\sum_{y\in R\setminus\{v\}}(I_{yu}-I_{yv})\right)\right].
$$

Now fix $H=G\setminus\{u,v\}$. In a component $C$ of $H$ with $a_C$ left and $b_C$ right vertices, let $U_C,V_C$ be the indicators of direct contact with $u,v$, respectively. The marks are disconnected exactly when the edge $uv$ is closed and no component has both contacts. Indeed any simple path between the marks other than the direct edge has its interior in a single component of $H$. On disconnection all vertices of $C$ have the same connectivity indicators $U_C,V_C$ to the marks. Their combined contribution to the two sums is $(a_C-b_C)(V_C-U_C)$.

The marked edge is closed with probability $q$. The two sets of incident edges for each $C$ are disjoint, and different components involve disjoint edges. The probability that a component $F$ misses at least one mark is
$$
\mathbb P(U_F V_F=0\mid H)=q^{a_F}+q^{b_F}-q^{a_F+b_F}=\pi(a_F,b_F).
$$
For the distinguished component $C$, the difference $V_C-U_C$ vanishes when both contacts occur, so
$$
\mathbb E[(V_C-U_C)(1-U_C V_C)\mid H]
=\mathbb E[V_C-U_C\mid H]=q^{b_C}-q^{a_C}.
$$
Multiplying by $q$ and the factors for the other components, then averaging over $H$ and dividing by $2m$, gives (4). The [Lean calculation](BipartiteMstPnc/PercValue.lean) uses finite sums with independent Bernoulli edge masses.

Each summand is nonnegative because $a\mapsto q^a$ is decreasing. An isolated left vertex contributes $p$ times the product over the other components. Each factor satisfies $\pi(a,b)\ge q^a$, and the other components together have $m-1$ left vertices. Thus this product is at least $q^{m-1}$. The same argument uses $\pi(a,b)\ge q^b$ for an isolated right vertex. Each of the $2m$ vertices of $H$ is isolated with probability $q^m$. Keeping just those terms yields
$$D\ge\frac{q}{2m}\cdot 2m q^m\cdot p q^{m-1}=p q^{2m}>0.$$
This proves the percolation identity and lower bound in `theorem3_conditioning`.

### From the connection probabilities to the integrated imbalance

Writing $W(t) := \sum_{i=1}^{\kappa(t)} (a_i(t) - b_i(t))^2 = \sum_{x, y \in L} \mathbf{1}\{x \leftrightarrow_t y\} + \sum_{x, y \in R} \mathbf{1}\{x \leftrightarrow_t y\} - 2\sum_{x \in L, y \in R} \mathbf{1}\{x \leftrightarrow_t y\}$, taking expectations gives
$$\mathbb{E}[W(t)] = 2n + 2n(n - 1) P_{LL}(1 - e^{-t}) - 2n^2 P_{LR}(1 - e^{-t}) = 2n\big(1 - P_{LR}(1 - e^{-t})\big) - 2n(n - 1)\big(P_{LR}(1 - e^{-t}) - P_{LL}(1 - e^{-t})\big).$$
For a fixed edge $e=(u_1,v_1)$, its endpoints fail to connect at time $t$ exactly when $W_e>t$ and they fail to connect using the other edges. The first event has probability $e^{-t}$, which also equals the density of $W_e$ at $t$. Conditioning on the arrival time of $e$ therefore gives $\int_0^\infty (1 - P_{LR}(1 - e^{-t}))\,dt = \int_0^\infty e^{-t}\mathbb{P}(u_1 \not\leftrightarrow v_1 \text{ in } G_t \setminus \{(u_1, v_1)\})\,dt = \mathbb{P}((u_1, v_1) \in T_{\min}) = p_0 = \frac{2n - 1}{n^2}$. Integrating the expectation of the nonnegative $W(t)$ and using the scalar evaluation in `theorem3_integral_and_bound` gives
$$\mathbb{E}[\mathrm{Imb}_{n,n}^{\mathrm{bal}}] = 2n p_0 - 2n(n - 1)\int_0^\infty \big(P_{LR}(1 - e^{-t}) - P_{LL}(1 - e^{-t})\big)\,dt \le 4 - \frac{2}{n} - 2n(n - 1)\int_0^\infty (1 - e^{-t}) e^{-(2n - 2)t}\,dt = 4 - \frac{2}{n} - \frac{n}{2n - 1}.$$
At $n = 2$, $H \sim G(1, 1; p)$ has no unbalanced non-singletons and $\pi(1, 0) = \pi(0, 1) = 1 = q^{n - 2}$, so the lower bound $P_{LR}(p) - P_{LL}(p) = p q^2$ and hence $\mathbb{E}[\mathrm{Imb}_{2,2}^{\mathrm{bal}}] = 4 - 1 - \frac{2}{3} = \frac{7}{3}$ hold with equality. $\square$

---

## Proof of Theorem 4 (All-$n$ Strict p-NC for $K_{n,n}$)

Throughout, specialize to $m = n \ge 2$ so $p_0 = \frac{2n - 1}{n^2}$. By (1) with $\mathbb{E}[\Phi_L] = \mathbb{E}[\Phi_R] = \frac{1}{2}\mathbb{E}[\Phi]$,
$$p_{\mathrm{adj}} < p_0^2 \iff \mathbb{E}[\Phi] < \frac{2(n - 1)(2n - 1)^2}{n^2}, \qquad p_{\mathrm{disj}} < p_0^2 \iff \mathbb{E}[\Phi] > \frac{(2n - 1)(n - 1)(3n - 1)}{n^2}. \tag{5}$$

### From atomless weights to a uniform random order

Let $E=[n]\times[n]$ and $N=n^2$. For independent edge weights with common atomless law $\mu$ on $\mathbb R$, the probability that two distinct edges tie is $\int\mu(\{t\})\,d\mu(t)=0$. There are only finitely many pairs. The events prescribing each of the $N!$ strict orders therefore partition a set of probability one. The product law is invariant under every permutation of the edge coordinates. These events consequently have common probability $1/N!$. The same law arises by drawing uniformly from the unseen edges without replacement.

For a fixed strict order, begin with singleton components. On reading an edge, discard it if its endpoints are already connected. Otherwise retain it and join the two classes. Every retained edge is the least-weight edge crossing the cut of either of its two current components. Indeed, an earlier edge across that cut would have connected two of the current classes when it was read, which is impossible. If a minimum spanning tree omitted the retained edge, its path between the endpoints would contain a heavier edge across this cut. Replacing that heavier edge would improve the tree.

The [Lean proof](BipartiteMstPnc/WeightHistory.lean) works with the event $H$ that a specified prefix occurs with all weights distinct. Exchanging two unseen coordinates preserves $H$ and the product measure. If the unseen pool $P$ is nonempty, the events that each of its edges comes next partition $H$ into pieces of mass $\mathbb P(H)/\lvert P\rvert$. This formula also applies to a null event.

Lean encodes connectivity by cuts. To [prove the exchange](BipartiteMstPnc/WeightCut.lean), take a tree omitting the lightest crossing edge $e$ and try replacing a crossing edge $f$ of the tree by $e$. If the exchange disconnects the graph, choose a cut separating the resulting components. The only original tree edge crossing that cut is $f$. Taking its symmetric difference with the original cut preserves separation of the endpoints of $e$ and removes $f$ from the set of tree crossings. Induction on that set gives a successful exchange. Thus all accepted edges belong to every minimizer. When the pool empties, the $2n-1$ accepted edges exhaust any minimizing tree. [`RankMST.iid_draw`](BipartiteMstPnc/WeightDraw.lean) combines this uniqueness argument with the prefix masses to evaluate tree events by uniform draws.

### The effect of skipped edges

Let $P$ be the unseen pool, $x_e$ the current incidence of edge $e$, and $S$ the partition with component counts $(a_i,b_i)$. Each component is a tree, so its total left degree and total right degree both equal $a_i+b_i-1$. Every edge between two current components still belongs to $P$. Write $Z$ for the number of such edges. A merge of classes $i<j$ has $a_i b_j+b_i a_j$ choices, counting both orientations. If $e=(u,v)$ is accepted, the increase in the ordered adjacent count $\Phi$ is $2(d_u+d_v)$. Summing over the $Z$ crossing edges gives
$$
2\sum_i\big[(n-b_i)+(n-a_i)\big](a_i+b_i-1).
$$
The factor $n-b_i$ counts eligible neighbors of every left vertex in class $i$, and $n-a_i$ does the same on the right.

Let $F(S)$ denote the remaining coalescent reward for this increment. Induct on $|P|$ to compute the conditional expected final adjacent count. Once the forest is connected all remaining edges are discarded and $F(S)=0$. Otherwise, summing the induction hypotheses over the internal edges gives $(|P|-Z)(\Phi+F(S))$. For the crossing edges, the current count contributes $Z\Phi$. The displayed sum of increases plus the sum of the continuation rewards is $ZF(S)$ by the coalescent recurrence. Dividing the total by $|P|$ gives $\Phi+F(S)$. This argument accounts for the rejected edges without making any independence assumption about the current component sizes.

Starting from the empty forest gives expected ordered adjacent count $F(S_0)$. The total count of ordered distinct tree-edge pairs is $(2n-1)(2n-2)$. Permutations within the two sides and exchange of the sides preserve the order law. They act transitively on edges, ordered adjacent pairs and ordered disjoint pairs separately. There are $n^2$, $2n^2(n-1)$ and $n^2(n-1)^2$ elements of these three types. Dividing the respective expected counts by these numbers identifies the marginal with $p_0$ and the two joint probabilities with $p_{\mathrm{adj}}$ and $p_{\mathrm{disj}}$. These are the identifications used in `theorem4_kruskal`.


### Step 1: Exact Telescoping Reduction to $Q = Q_J + Q_{\mathrm{imb}}$
For any bipartite-valid state $S = \{(a_1, b_1), \dots, (a_k, b_k)\}$ of $(n, n)$ ($k \ge 2$), recall $s_i = a_i + b_i$, $d_i = a_i - b_i$, $\sum_{i=1}^k s_i = 2n$, $\sum_{i=1}^k d_i = 0$, $W(S) := \sum_{i=1}^k d_i^2$, $S_{ds}(S) := \sum_{i=1}^k \frac{d_i^2}{s_i}$, and $w_{ij} = a_i b_j + b_i a_j = \frac{s_i s_j - d_i d_j}{2}$.

For each pair $(C_i, C_j)$, summing $2(\deg_F(u) + \deg_F(v))$ over all $w_{ij}$ cross-edges between $C_i$ and $C_j$ yields
$$2 b_j (s_i - 1) + 2 a_i (s_j - 1) + 2 a_j (s_i - 1) + 2 b_i (s_j - 1) = 4 s_i s_j - 2(s_i + s_j) = 2 s_i s_j\Big(2 - \frac{1}{s_i} - \frac{1}{s_j}\Big).$$
Substituting $s_i s_j = 2 w_{ij} + d_i d_j$ produces the exact identity
$$4 s_i s_j - 2(s_i + s_j) = w_{ij}\left[8 - 4\Big(\frac{1}{s_i} + \frac{1}{s_j} - \frac{1}{s_i + s_j}\Big) - \frac{4}{s_i + s_j}\right] + 2 d_i d_j\Big(2 - \frac{1}{s_i} - \frac{1}{s_j}\Big).$$
Summing over $1 \le i < j \le k$ and dividing by $Z = \sum_{i < j} w_{ij}$, note that since $\sum_{i=1}^k d_i = 0$:
$$2\sum_{i < j} d_i d_j = -W(S), \qquad 2\sum_{i < j} d_i d_j\Big(\frac{1}{s_i} + \frac{1}{s_j}\Big) = 2\Big(\sum_i d_i\Big)\Big(\sum_j \frac{d_j}{s_j}\Big) - 2\sum_i \frac{d_i^2}{s_i} = -2 S_{ds}(S).$$
Therefore,
$$\mathbb{E}[\Delta \Phi \mid S] = 8 - 4\,\mathbb{E}\!\left[\Delta\!\Big(-\sum_{r} \frac{1}{s_r}\Big) \;\middle|\; S\right] - Q(S), \qquad Q(S) := Q_J(S) + Q_{\mathrm{imb}}(S),$$
where
$$Q_J(S) := \frac{4}{Z}\sum_{1 \le i < j \le k} \frac{w_{ij}}{s_i + s_j}, \qquad Q_{\mathrm{imb}}(S) := \frac{2\big(W(S) - S_{ds}(S)\big)}{Z} = \frac{2}{Z}\sum_{i=1}^k \frac{d_i^2 (s_i - 1)}{s_i} \ge 0.$$
Because $\sum_{r} \frac{1}{s_r}$ telescopes from $2n$ at $S_{\mathrm{init}}$ to $\frac{1}{2n}$ at the final state $\{(n, n)\}$, summing over all $2n - 1$ accepted mergers yields the exact finite-$n$ identity
$$\mathbb{E}[\Phi] = 8(2n - 1) - 4\Big(2n - \frac{1}{2n}\Big) - \mathbb{E}\!\left[\sum_{t=0}^{2n-2} Q(S_t)\right] = 8n - 8 + \frac{2}{n} - \mathbb{E}[Q_{\mathrm{tot}}]. \tag{6}$$
Combining (5) and (6), adjacent and disjoint strict p-NC on $K_{n,n}$ are equivalent to
$$p_{\mathrm{adj}} < p_0^2 \iff \mathbb{E}[Q_{\mathrm{tot}}] > 8 - \frac{8}{n} + \frac{2}{n^2}, \tag{7a}$$
$$p_{\mathrm{disj}} < p_0^2 \iff \mathbb{E}[Q_{\mathrm{tot}}] < 2n + 3 - \frac{4}{n} + \frac{1}{n^2} \iff \mathbb{E}\!\left[\sum_{t=0}^{2n-2} \Big(Q(S_t) - \frac{k_t}{n}\Big)\right] < 2 - \frac{3}{n} + \frac{1}{n^2}, \tag{7b}$$
where the last equivalence uses the deterministic sum $\sum_{k=2}^{2n} \frac{k}{n} = 2n + 1 - \frac{1}{n}$.

---

### Step 2: Proof of Adjacent Strict p-NC ($p_{\mathrm{adj}} < p_0^2$) for All $n \ge 2$

For $n = 2$, $K_{2,2} = C_4$ has $p_0 = 3/4$ and $p_{\mathrm{adj}} = 1/2 < 9/16$ (also Theorem 2). Assume $n \ge 3$. Since $Q_{\mathrm{imb}}(S) \ge 0$ at every state and $Q_J(S_t) = 4\,\mathbb{E}\big[\frac{1}{s_{I_t} + s_{J_t}} \mid S_t\big]$, where $s_{I_t} + s_{J_t}$ is the size of the component formed by the $(t+1)$-st accepted edge (for $t = 0, \dots, 2n - 2$), observe that after $t + 1$ edges have been added to $2n$ isolated vertices, every connected component is a tree with at most $t + 1$ edges and hence at most $t + 2$ vertices. Deterministically along every Kruskal trajectory,
$$\sum_{t=0}^{2n-2} \frac{1}{s_{I_t} + s_{J_t}} \ge \sum_{t=0}^{2n-2} \frac{1}{t + 2} = H_{2n} - 1, \qquad H_m := \sum_{j=1}^m \frac{1}{j}.$$
Taking expectations gives $\mathbb{E}[Q_{\mathrm{tot}}] \ge 4(H_{2n} - 1)$. Direct rational checks verify $4(H_{2n} - 1) > 8 - \frac{8}{n} + \frac{2}{n^2}$ for $n \in \{3, 4, 5\}$:
- $n = 3$: $4(H_6 - 1) = \frac{29}{5} = 5.8 > \frac{50}{9} = 5.555\dots$;
- $n = 4$: $4(H_8 - 1) = \frac{481}{70} = 6.871\dots > \frac{49}{8} = 6.125$;
- $n = 5$: $4(H_{10} - 1) = \frac{4861}{630} = 7.715\dots > \frac{162}{25} = 6.48$.

For all $n \ge 6$, $4(H_{2n} - 1) \ge 4(H_{12} - 1) = \frac{58301}{6930} > 8 > 8 - \frac{8}{n} + \frac{2}{n^2}$. Thus (7a) holds for every $n \ge 2$.

---

### Step 3: Sharpened Hilbert–Gupta Inequality for $Q(S) - k/n$

**Lemma 1 (Sharpened Hilbert–Gupta Inequality).** For every bipartite-valid partition $S = \{(a_1, b_1), \dots, (a_k, b_k)\}$ of $(n, n)$ with $k \ge 2$, define the nonnegative size-variance surplus
$$\mathcal{G}(S) := \frac{1}{2}\sum_{1 \le i < j \le k} (s_i - s_j)^2\Big(\frac{1}{s_i + s_j} - \frac{1}{2n}\Big) \ge 0.$$
Then
$$Z\Big(Q(S) - \frac{k}{n}\Big) \le \Big(2 - \frac{k}{4n}\Big) W(S) - \frac{3}{2} S_{ds}(S) - \mathcal{G}(S). \tag{8}$$

**Proof.** Substitute $w_{ij} = \frac{s_i s_j - d_i d_j}{2}$ into $Z Q_J(S)$ and $Z = \sum_{i < j} w_{ij}$. First, since $\sum_i d_i = 0$ gives $2\sum_{i<j} d_i d_j = -W(S)$, we have $\sum_{i < j} s_i s_j = 2Z - \frac{1}{2}W(S)$, and using $\sum_i s_i = 2n$:
$$\frac{k}{2n}\sum_{i < j} s_i s_j = \frac{k}{4n}\Big(4n^2 - \sum_{i=1}^k s_i^2\Big) = n(k - 1) - \frac{1}{4n}\sum_{1 \le i < j \le k} (s_i - s_j)^2,$$
because $k\sum_i s_i^2 - (\sum_i s_i)^2 = \sum_{i < j} (s_i - s_j)^2$. On the other hand, using $\frac{2 s_i s_j}{s_i + s_j} = \frac{s_i + s_j}{2} - \frac{(s_i - s_j)^2}{2(s_i + s_j)}$ and $\sum_{i < j}(s_i + s_j) = (k - 1)\sum_i s_i = 2n(k - 1)$,
$$2\sum_{i < j} \frac{s_i s_j}{s_i + s_j} = n(k - 1) - \frac{1}{2}\sum_{i < j} \frac{(s_i - s_j)^2}{s_i + s_j}.$$
Subtracting the two identities yields
$$2\sum_{i < j} \frac{s_i s_j}{s_i + s_j} - \frac{k}{n} Z = -\frac{k}{4n} W(S) - \mathcal{G}(S).$$
Second, by the Laplace integral identity $\frac{1}{s_i + s_j} = \int_0^\infty e^{-(s_i + s_j)u}\,du$,
$$2\sum_{1 \le i < j \le k} \frac{d_i d_j}{s_i + s_j} = \int_0^\infty \Big(\sum_{i=1}^k d_i e^{-s_i u}\Big)^2 du - \sum_{i=1}^k \frac{d_i^2}{2 s_i} \ge -\frac{1}{2} S_{ds}(S).$$
Hence $Z Q_J(S) = 2\sum_{i < j}\frac{s_i s_j}{s_i + s_j} - 2\sum_{i < j}\frac{d_i d_j}{s_i + s_j} \le \frac{k}{n} Z - \frac{k}{4n} W(S) - \mathcal{G}(S) + \frac{1}{2} S_{ds}(S)$. Adding $Z Q_{\mathrm{imb}}(S) = 2 W(S) - 2 S_{ds}(S)$ gives (8). $\square$

---

### Step 4: Two-Term Lyapunov Proof of Disjoint Strict p-NC for All $n \ge 17$

For any bipartite-valid partition $S$ of $(n, n)$, let $N_1(S) := \#\{i : s_i = 1\}$ be the number of isolated vertices, $N_2(S) := \#\{i : s_i = 2\}$ the number of $(1, 1)$ components, and $S_3 := \{i : s_i \ge 3\}$. Define the two-term potential $V(S) := F(S) + \gamma_B B(S)$ with $\gamma_B := \frac{17}{20}$, where
$$F(S) := \sum_{i=1}^k f(a_i, b_i), \qquad f(a, b) := \begin{cases} 0 & \text{if } s = a + b \le 2, \\ \dfrac{16(s - 2)}{5 s(2s + 1)}\,d^2 & \text{if } s = a + b \ge 3, \end{cases}$$
$$B(S) := \frac{N_1(S)}{n} + \frac{2(k - 1)}{n} - \frac{(k - 1)^2}{n^2}.$$
At the absorbing state $S_{\mathrm{final}} = \{(n, n)\}$ ($k = 1, N_1 = 0, d = 0$), $V(S_{\mathrm{final}}) = 0$. At the initial state $S_{\mathrm{init}} = \{(1, 0)^n, (0, 1)^n\}$ ($k = N_1 = 2n$, $F(S_{\mathrm{init}}) = 0$),
$$V(S_{\mathrm{init}}) = \frac{17}{20}\Big(2 + \frac{2}{n} - \frac{1}{n^2}\Big).$$
For all $n \ge 16$ (writing $n = u + 16, u \ge 0$),
$$20 n^2\Big(2 - \frac{3}{n} + \frac{1}{n^2} - V(S_{\mathrm{init}})\Big) = 6n^2 - 94n + 37 = 6u^2 + 98u + 69 > 0,$$
so $V(S_{\mathrm{init}}) < 2 - \frac{3}{n} + \frac{1}{n^2}$ for all $n \ge 16$.

Throughout Step 4, for any state functional $X(S)$ we write $\Delta_{\downarrow} X := X(S_t) - X(S_{t+1})$ for the one-step **decrement** (opposite sign from the forward increment $\Delta \Phi$ in Theorem 1 and Step 1), so that telescoping over the $2n - 1$ mergers gives $\mathbb{E}[\sum_{t=0}^{2n-2} \mathbb{E}[\Delta_{\downarrow} X \mid S_t]] = X(S_{\mathrm{init}}) - X(S_{\mathrm{final}})$.

Compute the exact one-step expected decrement of $B(S)$: each isolated vertex $(1, 0)$ (resp. $(0, 1)$) has degree $n$ in $K_{n,n}$ to vertices outside itself, so summing $w_{ij}\Delta_{\downarrow, ij}(N_1/n)$ over all pairs yields $\sum_{i < j} w_{ij}\Delta_{\downarrow, ij}(N_1/n) = N_1$ (an isolated–isolated merger decreases $N_1/n$ by $2/n = 1/n + 1/n$ with weight $1$, and an isolated–non-isolated merger decreases $N_1/n$ by $1/n$). Since $k \to k - 1$ deterministically, $\Delta_{\downarrow}\big(\frac{2(k-1)}{n} - \frac{(k-1)^2}{n^2}\big) = \frac{2(n - k) + 3}{n^2}$. Hence
$$Z\,\mathbb{E}[\Delta_{\downarrow} B \mid S] = N_1 + \frac{Z}{n^2}\big(2(n - k) + 3\big).$$
Moreover, by the exact vertex-count identity $2n - 2k = \sum_{i=1}^k (s_i - 2) = -N_1 + \sum_{j \in S_3}(s_j - 2)$, we have $N_1 + 2(n - k) = \sum_{j \in S_3}(s_j - 2) \ge 0$ and therefore the exact positive-sum representation
$$Z\,\mathbb{E}[\Delta_{\downarrow} B \mid S] = \frac{\sum_{i=1}^k a_i b_i}{n^2}\,N_1 + \frac{Z}{n^2}\Big(3 + \sum_{j \in S_3} (s_j - 2)\Big) = \frac{N_1 N_2}{n^2} + \frac{N_1 \sum_{j \in S_3} a_j b_j}{n^2} + \frac{Z}{n^2}\Big(3 + \sum_{j \in S_3} (s_j - 2)\Big). \tag{9}$$

By Lemma 1 and telescoping $\mathbb{E}[\sum_{t=0}^{2n-2} \mathbb{E}[\Delta_{\downarrow} V \mid S_t]] = V(S_{\mathrm{init}}) - V(S_{\mathrm{final}}) = V(S_{\mathrm{init}})$, to establish (7b) for all $n \ge 17$ it suffices to prove the deterministic statewise inequality
$$\mathrm{GAP}(S) := Z\,\mathbb{E}[\Delta_{\downarrow} F \mid S] + \gamma_B Z\,\mathbb{E}[\Delta_{\downarrow} B \mid S] + \mathcal{G}(S) + \frac{3}{2} S_{ds}(S) - \Big(2 - \frac{k}{4n}\Big) W(S) \ge 0 \tag{10}$$
for every bipartite-valid partition $S$ of $(n, n)$ with $k \ge 2$ and $n \ge 17$.

#### Exact Algebraic Decomposition of $\mathrm{GAP}(S)$
Define the piecewise weight function $\theta : \mathbb{Z}_{\ge 1} \to \mathbb{Q}_{\ge 0}$ by
$$\theta(1) = \theta(2) = 0, \qquad \theta(3) = \frac{18}{25}, \qquad \theta(4) = \frac{6}{5}, \qquad \theta(5) = \frac{31}{20}, \qquad \theta(6) = \frac{8}{5}, \qquad \theta(s) = 2 - \frac{3}{2s} \;\;(s \ge 7).$$
Since $\sum_{i=1}^k d_i = 0$ and $\theta(1) = \theta(2) = 0$ (and $d_i = 0$ on $S_2$), we have the exact identity
$$0 = \Big(\sum_{i=1}^k d_i\Big)\Big(\sum_{j=1}^k \theta(s_j) d_j\Big) = \sum_{j \in S_3} \theta(s_j) d_j^2 + \sum_{\substack{i < j \\ i, j \in S_3}} \big(\theta(s_i) + \theta(s_j)\big) d_i d_j + D_1 \sum_{j \in S_3} \theta(s_j) d_j,$$
where $m_L := \#\{(1,0)\}$, $m_R := \#\{(0,1)\}$, $N_1 = m_L + m_R$, and $D_1 := m_L - m_R = \sum_{i \in S_1} d_i$.

Next, rewrite the singleton diagonal term $-\big(2 - \frac{k}{4n} - \frac{3}{2}\big) N_1 = -\frac{2n - k}{4n} N_1$ via the exact identity $2n - k = \sum_{i=1}^k (s_i - 1) = N_2 + \sum_{j \in S_3} (s_j - 1)$:
$$-\Big(\frac{1}{2} - \frac{k}{4n}\Big) N_1 = -\frac{N_1 N_2}{4n} - \sum_{j \in S_3} \frac{N_1 (s_j - 1)}{4n}.$$
Finally, note that for every $j = (a, b) \in S_3$, the $S_1 \times \{j\}$ interaction in $Z\,\mathbb{E}[\Delta_{\downarrow} F \mid S] + \mathcal{G}(S) + D_1\theta(s_j) d_j - \frac{N_1(s_j - 1)}{4n}$ splits symmetrically across $m_L$ and $m_R$ (since $N_1 = m_L + m_R$ and $D_1 = m_L - m_R$):
$$m_L\,\Psi(s_j, d_j, n) + m_R\,\Psi(s_j, -d_j, n),$$
where for every bipartite-valid $(s, d)$ ($s \ge 3, |d| \le s - 2, a = \frac{s+d}{2}, b = \frac{s-d}{2}$),
$$\Psi(s, d, n) := \Psi_\infty(s, d) - \frac{s(s - 1)}{4n}, \qquad \Psi_\infty(s, d) := b\big(f(a, b) - f(a + 1, b)\big) + \frac{(s - 1)^2}{2(s + 1)} + \theta(s)\,d.$$
Adding the zero identity above to $\mathrm{GAP}(S)$ and grouping pairs by $S_1, S_2, S_3$ yields the **exact identity**
$$\mathrm{GAP}(S) = \mathcal{A}(S) + \mathcal{B}(S) + \mathcal{C}^*(S) + \mathcal{D}^*(S) + \mathcal{G}(S_3 \times S_3), \tag{11}$$
where $\mathcal{G}(S_3 \times S_3) \ge 0$ and:
- $\mathcal{A}(S) := \sum_{i < j \in S_3} \Big[w_{ij}\big(f(a_i, b_i) + f(a_j, b_j) - f(a_i + a_j, b_i + b_j)\big) + \big(\theta(s_i) + \theta(s_j)\big) d_i d_j\Big]$,
- $\mathcal{B}(S) := N_2 \sum_{j \in S_3} \Big[s_j\big(f(a_j, b_j) - f(a_j + 1, b_j + 1)\big) + \frac{1}{2}(s_j - 2)^2\big(\frac{1}{s_j + 2} - \frac{1}{2n}\big)\Big]$,
- $\mathcal{C}^*(S) := N_1 N_2\big(\frac{1}{6} - f(2, 1) - \frac{1}{2n}\big) = N_1 N_2\big(\frac{1}{70} - \frac{1}{2n}\big)$ (since $f(2, 1) = \frac{16}{105}$ and $\mathcal{G}(S_1 \times S_2) = N_1 N_2(\frac{1}{6} - \frac{1}{4n})$),
- $\mathcal{D}^*(S) := \sum_{j \in S_3} \big[m_L \Psi(s_j, d_j, n) + m_R \Psi(s_j, -d_j, n)\big] + \gamma_B Z\,\mathbb{E}[\Delta_{\downarrow} B \mid S] + \frac{k}{4n}\sum_{j \in S_3} d_j^2 - C_{3456}(S)$,
with $C_{3456}(S) := \sum_{j \in S_3} c(s_j, d_j)$, where $c(s, d) := \big(2 - \frac{3}{2s} - \theta(s)\big) d^2$ vanishes identically for all $s \ge 7$ and on $\{s \le 6\}$ equals
$$c(3, \pm 1) = \frac{39}{50}, \qquad c(4, \pm 2) = \frac{17}{10}, \qquad c(5, \pm 1) = \frac{3}{20}, \qquad c(5, \pm 3) = \frac{27}{20}, \qquad c(6, \pm 2) = \frac{3}{5}, \qquad c(6, \pm 4) = \frac{12}{5},$$
and $0$ when $d = 0$.

We now prove $\mathcal{A}(S) \ge 0$, $\mathcal{B}(S) \ge 0$, and $\mathcal{C}^*(S) + \mathcal{D}^*(S) \ge 0$ for all $n \ge 17$. (Every polynomial inequality below is certified by expanding in shifted nonnegative variables so that the resulting coefficients are nonnegative. See the formal inequalities in [Proof.lean](BipartiteMstPnc/Proof.lean).)

#### Lemma 2 ($\mathcal{A}(S) \ge 0$ for all $S$)
Write $g(s) := \frac{16(s - 2)}{5s(2s + 1)}$ ($s \ge 3$), so $f(a, b) = g(s) d^2$. For every pair $(s_1, d_1), (s_2, d_2)$ of bipartite-valid components with $s_1, s_2 \ge 3$,
$$w_{12}\big(g(s_1) d_1^2 + g(s_2) d_2^2 - g(s_1 + s_2)(d_1 + d_2)^2\big) + \big(\theta(s_1) + \theta(s_2)\big) d_1 d_2 \ge 0.$$

**Proof.** Set $A_0 := \frac{s_1 s_2}{2}\big(g(s_1) - g(s_1 + s_2)\big)$, $C_0 := \frac{s_1 s_2}{2}\big(g(s_2) - g(s_1 + s_2)\big)$, and $B_0 := s_1 s_2\,g(s_1 + s_2) > 0$. By symmetry assume $s_1 \le s_2$.
- For $(s_1, s_2) = (3, 3)$ (only $|d_1| = |d_2| = 1$): direct evaluation gives $\frac{17}{182} - \frac{6}{100} = \frac{152}{4550} > 0$ for $d_1 d_2 = +1$ and $\frac{1}{42} + \frac{6}{100} = \frac{88}{1050} > 0$ for $d_1 d_2 = -1$.
- For $(s_1, s_2) = (3, 4)$ ($|d_1| = 1, |d_2| \in \{0, 2\}$): direct evaluation gives $0$ for $d_2 = 0$ (since $g(3) = g(7) = \frac{16}{105}$), $\frac{857}{630} - \frac{6}{100} > 0$ for $d_1 d_2 = +2$, and $\frac{97}{90} + \frac{6}{100} > 0$ for $d_1 d_2 = -2$.
- For all remaining pairs $3 \le s_1 \le s_2$ (i.e., $(s_1, s_2) \notin \{(3, 3), (3, 4)\}$):
  1. $A_0(s_1, s_2) = \frac{16 s_2^2(s_1^2 + s_1 s_2 - 4 s_1 - 2 s_2 - 1)}{5(s_1 + s_2)(2 s_1 + 1)(2 s_1 + 2 s_2 + 1)} > 0$: for $s_1 \ge 4, s_2 \ge 3$ all 11 numerator coefficients in $u_1 = s_1 - 4, u_2 = s_2 - 3$ are $\ge 16$, and for $s_1 = 3, s_2 \ge 5$ (since $(3, 3)$ and $(3, 4)$ are handled above) all 3 numerator coefficients in $u_2 = s_2 - 4$ are $\ge 16$ with positive value at $u_2 \ge 1$. Symmetrically, $C_0(s_1, s_2) = A_0(s_2, s_1) > 0$ since $s_2 \ge 4$ and $s_1 \ge 3$.
  2. Consequently, for all $d_1, d_2$ with $d_1 d_2 \le 0$ we have $\Delta f = \frac{2}{s_1 s_2}(A_0 d_1^2 + B_0 |d_1 d_2| + C_0 d_2^2) \ge 0$ and $w_{12} = \frac{s_1 s_2 - d_1 d_2}{2} \ge \frac{s_1 s_2}{2}$, hence $w_{12}\Delta f \ge \frac{s_1 s_2}{2}\Delta f$. For $d_1 d_2 > 0$: if $\Delta f \ge 0$ then both terms are trivially $\ge 0$, while if $\Delta f < 0$ then $w_{12} < \frac{s_1 s_2}{2}$ again implies $w_{12}\Delta f > \frac{s_1 s_2}{2}\Delta f$.
  3. Thus in all sign cases it suffices that the homogeneous quadratic form
     $$Q(d_1, d_2) := \frac{s_1 s_2}{2}\Delta f + (\theta(s_1) + \theta(s_2)) d_1 d_2 = A_0 d_1^2 - \big(B_0 - \theta(s_1) - \theta(s_2)\big) d_1 d_2 + C_0 d_2^2$$
     be positive semidefinite on $\mathbb{R}^2$, i.e., $4 A_0 C_0 - (B_0 - \theta(s_1) - \theta(s_2))^2 \ge 0$.
  4. This holds across every remaining regime with zero negative shifted coefficients:
     - $s_1, s_2 \ge 7$ (in $u_1 = s_1 - 7, u_2 = s_2 - 7$): degree-11 numerator, 58 terms, all coefficients $\ge 10240$.
     - $s_1 \in \{3, 4, 5, 6\},\; s_2 \ge 7$ (in $u_2 = s_2 - 7$): four degree-7 univariate numerators, all coefficients strictly positive ($\min \ge 57344$).
     - The 8 remaining finite pairs in $\{3, 4, 5, 6\}^2 \setminus \{(3, 3), (3, 4)\}$: direct exact rational values lie in $[0.0609, 3.8658]$. $\square$

#### Lemma 3 ($\mathcal{B}(S) \ge 0$ for all $n \ge 8$)
For every bipartite-valid $(a, b)$ with $s = a + b \ge 3$ (and $s \le 2n - 2$ whenever $N_2 \ge 1$),
$$s\big(f(a, b) - f(a + 1, b + 1)\big) = \frac{64 d^2 (s^2 - 2s - 5)}{5(s + 2)(2s + 1)(2s + 5)}.$$
For $s \ge 4$, $s^2 - 2s - 5 = (s - 4)^2 + 6(s - 4) + 3 > 0$, while $\frac{1}{s + 2} - \frac{1}{2n} \ge 0$ since $s + 2 \le 2n$. For $s = 3$ ($|d| = 1$) and $n \ge 8$, the pair sum equals $-\frac{128}{1925} + \frac{1}{2}(\frac{1}{5} - \frac{1}{2n}) \ge -\frac{128}{1925} + \frac{11}{160} = \frac{139}{61600} > 0$. Thus $\mathcal{B}(S) \ge 0$ for all $n \ge 8$. $\square$

#### Lemma 4 (Positivity of $\Psi_{++}$ on $3 \le s \le \frac{3}{2} n$ for All $n \ge 17$)
Define for every bipartite-valid $(a, b)$ with $s = a + b \ge 3$
$$\Psi_{++}(s, d, n) := \Psi_\infty(s, d) - \frac{s(s - 1) - d^2}{4n} + \gamma_B\frac{a b}{n^2}.$$
Then $\Psi_{++}(s, d, n) \ge 0$ for every $n \ge 17$ and every bipartite-valid $(a, b)$ with $3 \le s \le \frac{3}{2} n$.

**Proof.**
- For $s \in \{3, 4, 5, 6\}$ (14 valid pairs $(s, d)$): writing $n = u + 17$ ($u \ge 0$), every numerator of $\Psi_{++}(s, d, u + 17)$ is a quadratic in $u$ with strictly positive coefficients (tightest case: $s = 4, d = -2$, where $\Psi_\infty(4, -2) = \frac{181}{1650}$, giving $\Psi_{++}(4, -2, 17) = \frac{181}{1650} - \frac{2}{17} + \frac{51}{20 \cdot 289} \approx +0.000873 > 0$, min numerator coeff $362$).
- For $s \ge 7$ (where $\theta(s) = 2 - \frac{3}{2s}$): we prove the stronger linear lower bound $\Psi_\infty(s, d) \ge \frac{47}{100} s - \frac{13}{5}$ (not even using $+\frac{d^2}{4n} + \gamma_B \frac{ab}{n^2} \ge 0$!). Clearing the positive denominator $D(s) := 10s(s + 1)(2s + 1)(2s + 3) > 0$,
  $$D(s)\Big(\Psi_\infty(s, d) - \big(\tfrac{47}{100} s - \tfrac{13}{5}\big)\Big) = c_3(s) d^3 + c_2(s) d^2 + c_1(s) d + c_0(s),$$
  where $c_3(s) = -32(s^2 - 3s - 3) < 0$ for all $s \ge 7$:
  - If $d \ge 0$: using $d \le s - 2$ gives $c_3(s) d^3 + c_2(s) d^2 \ge \big(c_3(s)(s - 2) + c_2(s)\big) d^2$, and in $u = s - 7 \ge 0$ all three univariate polynomials $c_3(s)(s - 2) + c_2(s)$, $c_1(s)$, and $c_0(s)$ have strictly positive coefficients. The Lean calculation clears $10D(s)$ and writes $10c_0(s)$ as an integer polynomial whose leading coefficient in $u$ is $12$.
  - If $d < 0$: $c_3(s) d^3 > 0$ can be dropped, leaving the quadratic $c_2(s) d^2 + c_1(s) d + c_0(s)$. In $u = s - 7 \ge 0$, both $c_2(s)$ ($\min \ge 96$) and the negative discriminant $4 c_2(s) c_0(s) - c_1(s)^2$ (degree $8$) have strictly positive coefficients. Lean checks ten times this latter polynomial, with leading coefficient $2048$.
  Hence $\Psi_\infty(s, d) \ge \frac{47}{100} s - \frac{13}{5}$ for all $s \ge 7$ and $|d| \le s - 2$. Finally, $Q_{47}(s, n) := \frac{47}{100} s - \frac{13}{5} - \frac{s(s - 1)}{4n}$ is concave in $s$, and at both endpoints $s = 7$ and $s = \frac{3}{2} n$ we have $Q_{47}(7, n) = \frac{69}{100} - \frac{21}{2n} > 0$ and $Q_{47}(\frac{3}{2} n, n) = \frac{57}{400} n - \frac{89}{40} > 0$ for all $n \ge 17$. Thus $\Psi_{++}(s, d, n) \ge Q_{47}(s, n) > 0$ throughout $7 \le s \le \frac{3}{2} n$. $\square$

#### Lemma 5 ($\mathcal{C}^*(S) + \mathcal{D}^*(S) \ge 0$ for all $n \ge 17$)
We split into two exhaustive cases according to $\max_{i} s_i$:

**Case 1 (No Giant Component: $s_i \le \frac{3}{2} n$ for all $i$).**
Since $k \ge N_1 = m_L + m_R$, we have $\frac{k}{4n}\sum_{j \in S_3} d_j^2 \ge \sum_{j \in S_3}(m_L + m_R)\frac{d_j^2}{4n}$. Combining this with the term $\gamma_B \frac{N_1 \sum_{j \in S_3} a_j b_j}{n^2}$ from (9), the $S_1 \times S_3$ contribution becomes
$$\sum_{j \in S_3} \Big[m_L\,\Psi_{++}(s_j, d_j, n) + m_R\,\Psi_{++}(s_j, -d_j, n)\Big] \ge 0$$
by Lemma 4! It remains only to show that the remaining terms of $\mathcal{C}^*(S) + \mathcal{D}^*(S)$ are nonnegative:
$$\mathcal{R}_1(S) := N_1 N_2\Big(\frac{1}{70} - \frac{1}{2n} + \frac{17}{20 n^2}\Big) + \frac{17}{20}\frac{Z}{n^2}\Big(3 + M_{3456} + M_{\ge 7}\Big) - C_{3456}(S) \ge 0,$$
where $M_{3456} := \sum_{j \in S_{3456}}(s_j - 2)$ and $M_{\ge 7} := \sum_{r \in S_{\ge 7}}(s_r - 2)$ (with $S_{3456} := \{j : 3 \le s_j \le 6\}$, $S_{\ge 7} := \{r : s_r \ge 7\}$).

Verify directly on all 17 bipartite-valid types $(a, b)$ with $1 \le s \le 6$ (defining $c(s, d) := 0$ for $s \le 2$) that $\frac{ab}{s} \le \frac{3}{2}$, $c(s, d) \le \frac{17}{40} s$, $\frac{ab}{s} + \frac{2 c(s, d)}{s} \le \frac{49}{30}$, and on the 14 types with $3 \le s \le 6$ that $c(s, d) \le \frac{17}{20}(s - 2)$:
$$c(s, d) \le \frac{17}{20}(s - 2) \;\;(3 \le s \le 6), \qquad c(s, d) \le \frac{17}{40} s, \qquad \frac{a b}{s} \le \frac{3}{2}, \qquad \frac{a b}{s} + \frac{2 c(s, d)}{s} \le \frac{49}{30} \;\;(1 \le s \le 6). \tag{12}$$
From $C_{3456} \le \frac{17}{20} M_{3456}$ we get $\frac{17}{20}\frac{Z}{n^2} M_{3456} - C_{3456} \ge -(1 - \frac{Z}{n^2}) C_{3456} = -\frac{1}{n^2}(\sum_{s_i \le 6} a_i b_i + \sum_{r \in S_{\ge 7}} a_r b_r) C_{3456}$.

1. **Lower bound on $Z/n^2$:** Let $M := \max_i s_i \le \frac{3}{2} n$. If $M \le n$ then $\sum_i s_i^2 \le 2n^2 < \frac{5}{2} n^2$; if $n < M \le \frac{3}{2} n$ then $\sum_i s_i^2 \le M^2 + (2n - M)^2 \le (\frac{3}{2} n)^2 + (\frac{1}{2} n)^2 = \frac{5}{2} n^2$. Since $a_i b_i \le \frac{s_i^2}{4}$, we obtain $\frac{Z}{n^2} = 1 - \frac{1}{n^2}\sum_i a_i b_i \ge 1 - \frac{5}{8} = \frac{3}{8}$.
2. **$S_{\ge 7}$ components:** For each $r \in S_{\ge 7}$, $\sum_{j \in S_{3456}} s_j \le 2n - s_r$, so $C_{3456} \le \frac{17}{40}(2n - s_r)$, and AM-GM gives $s_r(2n - s_r) \le n^2$. Since $s_r \ge 7$ implies $s_r - 2 \ge \frac{5}{7} s_r$,
   $$\frac{17}{20}\frac{Z}{n^2}(s_r - 2) - \frac{a_r b_r}{n^2} C_{3456} \ge \frac{17}{20}\cdot\frac{3}{8}\cdot\frac{5}{7} s_r - \frac{s_r^2}{4 n^2}\cdot\frac{17}{40}(2n - s_r) \ge \frac{17}{40} s_r\Big(\frac{15}{28} - \frac{1}{4}\Big) > 0.$$
3. **4-simplex bound for $s_i \le 6$ and $\mathcal{C}^*$:** Set $y := \frac{N_1}{2n}$, $z := \frac{N_2}{n}$, $w := \frac{1}{2n}\sum_{j \in S_{3456}} s_j$, $x := \frac{1}{2n}\sum_{r \in S_{\ge 7}} s_r$, so $y, z, w, x \ge 0$ and $y + z + w + x = 1$.
   - Set $A := \sum_{j \in S_{3456}} a_j b_j$. By (12), $A + 2 C_{3456} \le \frac{49}{30}(2n w) = \frac{49}{15} n w$, so AM-GM gives $A C_{3456} = \frac{1}{2} A(2 C_{3456}) \le \frac{1}{8}(\frac{49}{15} n w)^2 = \frac{2401}{1800} n^2 w^2$. Since $\sum_{s_i \le 6} a_i b_i = n z + A$ and $C_{3456} \le \frac{17}{20} n w$,
     $$\frac{1}{n^2}\Big(\sum_{s_i \le 6} a_i b_i\Big) C_{3456} \le \frac{17}{20} z w + \frac{2401}{1800} w^2.$$
   - For the $N_1 N_2 = 2n^2 y z$ term: since $\max_{t \in \mathbb{R}}\big(t - \frac{t^2}{35} - \frac{17}{10}\big) = \frac{35}{4} - \frac{17}{10} = \frac{141}{20}$ and $y z \le \frac{(y + z)^2}{4}$,
     $$N_1 N_2\Big(\frac{1}{2n} - \frac{1}{70} - \frac{17}{20 n^2}\Big)_+ \le \frac{141}{20} y z \le \frac{141}{80}(y + z)^2.$$
   - Since $\frac{17}{20} \le 2\cdot\frac{141}{80}$ and $\frac{2401}{1800} \le \frac{141}{80}$, adding the two deficits gives at most $\frac{141}{80}(y + z + w)^2 = \frac{141}{80} u^2$, where $u := 1 - x \in [0, 1]$.
   - Meanwhile, $\sum_{r \in S_{\ge 7}} a_r b_r \le \frac{1}{4}(\frac{3}{2} n)(2n x) = \frac{3}{4} x n^2$ and $\sum_{s_i \le 6} a_i b_i \le \frac{3}{2}(2n u) = 3 n u$, so $\frac{Z}{n^2} \ge 1 - \frac{3}{4} x - \frac{3u}{n} = \frac{1}{4} + \frac{3}{4} u - \frac{3u}{n}$. For all $n \ge 17$ and $u \in [0, 1]$,
     $$\frac{51}{20}\frac{Z}{n^2} - \frac{141}{80} u^2 \ge \frac{51}{20}\Big(\frac{1}{4} + \frac{3}{4} u - \frac{3u}{17}\Big) - \frac{141}{80} u^2 = \frac{51}{80} - \frac{3}{10} u + \frac{141}{80} u(1 - u) \ge \frac{27}{80} > 0.$$
   Hence $\mathcal{R}_1(S) > 0$, completing Case 1.

**Case 2 (Giant Component: there is a unique component $C_0$ of size $s_0 = 2n - r > \frac{3}{2} n$, so $1 \le r < \frac{n}{2}$).**
Write $a_0 = n - u_s$, $b_0 = n - v_s$ with integers $u_s, v_s \ge 0$, $u_s + v_s = r < \frac{n}{2}$, $s_0 = 2n - r \ge 26 > 7$, and $d_0 = v_s - u_s$.
1. **Non-giant components $j \in S_3 \setminus \{0\}$:** Each has $s_j \le r < \frac{n}{2} < \frac{3}{2} n$. Assigning each $j \ne 0$ its own $\frac{N_1 d_j^2}{4n}$ (from $\frac{k}{4n} d_j^2$) and its own $\gamma_B \frac{N_1 a_j b_j}{n^2}$ from $\gamma_B N_1$ yields $\sum_{j \in S_3 \setminus \{0\}} \big[m_L \Psi_{++}(s_j, d_j, n) + m_R \Psi_{++}(s_j, -d_j, n)\big] \ge 0$ by Lemma 4! Because $\sum_{j \in S_3 \setminus \{0\}} a_j b_j \le \frac{1}{4}\sum_{j > 0} s_j^2 \le \frac{r^2}{4} < \frac{n^2}{16}$, the remaining unassigned portion of $\gamma_B N_1$ is at least $\gamma_B\cdot\frac{15}{16} N_1 = \frac{51}{64} N_1$.
2. **Lower bound on $\Psi(s_0, \pm d_0, n)$:** By symmetry of $(u_s, v_s)$, both $\Psi(s_0, d_0, n)$ and $\Psi(s_0, -d_0, n)$ satisfy
   $$\Psi(2n - u_s - v_s,\; v_s - u_s,\; n) \ge \frac{1}{12}(u_s + v_s) - 2 = \frac{r}{12} - 2 \qquad \forall n \ge 17,\; 1 \le r < \frac{n}{2}. \tag{13}$$
   *Proof of (13):* Clearing the positive denominator of $\Psi(2n - u_s - v_s, v_s - u_s, n) - (\frac{u_s + v_s}{12} - 2)$:
   - If $1 \le r \le 8$: for each of the $44$ integer pairs $(u_s, v_s)$ with $1 \le u_s + v_s \le 8$, substituting $n = t + 17$ ($t \ge 0$) gives a univariate polynomial in $t$ with all coefficients strictly nonnegative.
   - If $r \ge 9$: then $u_s \ge 5$ or $v_s \ge 5$, and $n \ge 2r + 1$. Substituting $n = 2(u_s + v_s) + 1 + t$ ($t \ge 0$) with $(u_s, v_s) = (u' + 5, v')$ or $(u', v' + 5)$ yields two degree-6 polynomials in $(u', v', t)$ (83 terms each) whose coefficients are all $\ge 64$.
3. **Remaining terms:** Since the non-giant components have total size $r = N_1 + 2N_2 + \sum_{j \in S_3 \setminus \{0\}} s_j$, we have:
   - $N_1 N_2 \le \frac{r^2}{8}$, so $\mathcal{C}^*(S) \ge -\frac{N_1 N_2}{2n} \ge -\frac{r^2}{16 n} \ge -\frac{r}{32}$;
   - $C_{3456}(S) \le \frac{17}{40}(r - N_1)$ (since $s_0 \ge 26 \ge 7$ contributes $0$ to $C_{3456}$);
   - $Z = n^2 - a_0 b_0 - \sum_{j > 0} a_j b_j \ge n^2 - \frac{(2n - r)^2}{4} - \frac{r^2}{4} = r\big(n - \frac{r}{2}\big)$;
   - $k \le 1 + r \implies 2(n - k) + 3 \ge 2(n - r) + 1 > 2(n - r)$.

   Set $x := r / n \in (0, \frac{1}{2})$. The remaining sum is bounded below by the affine function of $N_1 \in [0, r]$:
   $$T(N_1) := N_1\Big(\frac{r}{12} - 2\Big) + \frac{51}{64} N_1 + \frac{17}{20} r\Big(1 - \frac{x}{2}\Big)(2 - 2x) - \frac{17}{40}(r - N_1) - \frac{r}{32}.$$
   At the two endpoints $N_1 = 0$ and $N_1 = r$ (using $r = x n \ge 17 x$):
   $$\frac{T(0)}{r} = \frac{17}{20}\Big(1 - \frac{x}{2}\Big)(2 - 2x) - \frac{17}{40} - \frac{1}{32} \ge \frac{17}{20}\cdot\frac{3}{4}\cdot 1 - \frac{17}{40} - \frac{1}{32} = \frac{29}{160} > 0,$$
   $$\frac{T(r)}{r} \ge \frac{17}{12} x - 2 + \frac{51}{64} + \frac{17}{20}(2 - 3x + x^2) - \frac{1}{32} = \frac{17}{20}\Big(x - \frac{2}{3}\Big)^2 + \frac{253}{2880} > 0.$$
   Hence $T(N_1) > 0$ for all $N_1 \in [0, r]$, completing Case 2 and proving $\mathrm{GAP}(S) \ge 0$ for all $n \ge 17$. $\square$

---

### Step 5. Exact disjoint comparisons for $2\le n\le 16$

At $n=2$, both two-edge probabilities are $1/2<9/16$. For $3\le n\le 16$, the proof of `theorem4_disjoint_pnc_3_16` uses a single table indexed by two counts. The component recurrence is also used in [Schubr, edition 4, Section 9](https://research.luminaryoddities.org/LO-2026-0136/v/4). The following calculation derives a table for the specific coalescent definitions in this package.

#### From merges to a sum over subsets

Write $I$ for the current multiset of components, $s_i=a_i+b_i$ for a component size and $s(T)$ for the total size in a selected subfamily $T$. Selections distinguish occurrences, even when their counts agree. Let $I/ij$ merge the two indicated occurrences and put
$$Jf(I)=\sum_{i<j}w_{ij} f(I/ij),\qquad Z(I)=\sum_{i<j}w_{ij},\qquad g(s)=2(2n-s)(s-1)\quad(s>0).$$
Use $g(0)=0$. Adding the two one-step rewards gives $\sum_i g(s_i)/Z(I)$ whenever $I$ has at least two components. Thus the expected remaining reward $E$ satisfies
$$Z(I)E(I)-JE(I)=\sum_i g(s_i),\qquad E(I)=0\ \text{when}\ |I|=1.$$
A nonempty proper cut has positive weight because the underlying complete bipartite graph is connected. Each merge reduces the number of components by one, so the recurrence uniquely determines $E$. [`Correspondence.lean`](BipartiteMstPnc/Finite/Correspondence.lean) identifies this recursion with `coalescentExpectAux`. [`Counted.lean`](BipartiteMstPnc/Finite/Counted.lean) counts each ordered pair of distinct occurrences with rate $a_i b_j$. The two orientations give $w_{ij}$.

For an integer offset $h>0$ define $U(I,h)$ recursively by
$$(h+Z(I))U(I,h)-J[U(\cdot,h)]\,(I)=\mathbf 1_{\{|I|=1\}}.$$
This gives $U(\varnothing,h)=0$ and all values are nonnegative. For a function $f$ of total size, write $c(T)$ for the weight of the cut from $T$ to its complement in $I$ and put
$$V_f(I,h)=\sum_{T\subseteq I} f(s(T))\,U(T,h+c(T)).$$
We omit summands of zero reward. We also use this sum at $h=0$ when every contributing selection has positive cut. The key identity in [`Resolvent.lean`](BipartiteMstPnc/Finite/Resolvent.lean) is
$$(h+Z(I))V_f(I,h)-J[V_f(\cdot,h)]\,(I)=\sum_i f(s_i).$$
Indeed, a selection after a merge corresponds to an original selection containing either both merged positions or neither. Merges in the complement leave the selected term unchanged and cancel its outside rate. The rates of merges across the cut remain in the offset $h+c(T)$. Merges within the selection preserve its mass and cut, producing the jump term for $U$. Applying its recursion leaves exactly the singleton selections.

For $f=g$ and $h=0$, the empty and full selections have zero reward. The other cuts are positive. The identity and the terminal value therefore give $E(I)=V_g(I,0)$. For the additive reward $f(s)=s$ and $h>0$, the identity gives $V_f(I,h)=s(I)/h$ by induction, since a merge preserves total size.

#### A triangular table with exact integer entries

Let $I_{a,b}$ consist of $a$ left and $b$ right singletons. Selecting $i$ left and $j$ right vertices gives multiplicity $m_{ij}=\binom ai\binom bj$ and cut $c_{ij}=i(b-j)+j(a-i)$. Set $N=256$, $L=\operatorname{lcm}(1,\ldots,256)$ and $D=\operatorname{lcm}(1,\ldots,32)$. For $0\le a,b\le16$ and $0\le r<N-ab$, define
$$A_{ab}(r)=L(a+b)U(I_{a,b},r+1).$$
The additive identity at offset $r+1$ gives the recurrence
$$A_{ab}(r)=(a+b)\frac{L}{r+1}
-\sum_{\substack{0\le i\le a,\ 0\le j\le b\\(i,j)\ne(a,b)}}m_{ij}A_{ij}(r+c_{ij}).$$
The full selection has coefficient one. Each shift is valid because $c_{ij}+ij=ab-(a-i)(b-j)\le ab$. The right-hand side is integral by induction on $a+b$, and the definition of $U$ proves nonnegativity. All entries are at most $32L$.

Use radix $z=4^{184}>32L$ and store one integer $T_{ab}=\sum_{r<N-ab}A_{ab}(r)z^r$ per count pair. For $k=N-ab$, the shifted digits of a child are exactly $\lfloor T_{ij}/z^{c_{ij}}\rfloor\bmod z^k$. The sum being subtracted is bounded digit by digit by the corresponding minuend digit. Thus there is no carry or borrow across positions. [`Step.lean`](BipartiteMstPnc/Finite/Step.lean) proves this calculation, and [`TriangleSound.lean`](BipartiteMstPnc/Finite/TriangleSound.lean) proves that reflection recovers the square table from its $17\cdot18/2=153$ lower triangular cells.

For a given $n$, take $a=b=n$ in $m_{ij}$ and $c_{ij}$. Applying $E=V_g(\cdot,0)$ to the initial state gives the [exact readout](BipartiteMstPnc/Finite/Readout.lean)
$$LD\,E(I_{n,n})=\sum_{c_{ij}>0}m_{ij}\,g(i+j)\,\frac{D}{i+j}\,A_{ij}(c_{ij}-1).$$
Here $1\le i+j\le 2n$ and $c_{ij}+ij\le n^2\le N$, so the division is exact and every digit exists. [`CompleteData.lean`](BipartiteMstPnc/Finite/CompleteData.lean) computes the shared table in Lean and checks
$$n^2LD\,E(I_{n,n})>LD(2n-1)(n-1)(3n-1)$$
for each of the fourteen sizes. [`Pinned.lean`](BipartiteMstPnc/Finite/Pinned.lean) transfers the inequality to `BipartiteMST.pDisj`. By (5) this settles the remaining disjoint cases. Combining Steps 2, 4 and 5 gives `theorem4_pnc` for all $n\ge 2$ in the coalescent. Applying `theorem4_kruskal` to these comparisons and transferring the one-edge and two-edge events through `RankMST.iid_draw` gives `theorem4_iid_mst`, the assertion of Theorem 4. $\square$

---

## Independent interval verification

For $2\le n\le16$, the [integer verifier](#integer-verifier) evaluates the cross-multiplicative coalescent using **pure-integer 128-bit outward-rounded interval arithmetic** (zero floating-point operations in probability propagation: every probability $p \in [0, 1]$ is bracketed by $L \cdot 2^{-100} \le p \le U \cdot 2^{-100}$ via exact `__uint128_t` floor/ceiling division, with $U \cdot w < 2^{110}$, $U \cdot N_\Phi < 2^{113}$, and $n^2 E_{\mathrm{hi}} < 2^{119} \ll 2^{128}$ guaranteeing zero overflow and verifying $L_{\mathrm{final}} \le 2^{100} \le U_{\mathrm{final}}$). At every $n \in \{2, \dots, 16\}$, the certified interval $[E_{\mathrm{lo}}, E_{\mathrm{hi}}]$ for $\mathbb{E}[\Phi]$ has width $< 3.5 \times 10^{-22}$ and strictly satisfies both $n^2 E_{\mathrm{lo}} > (2n - 1)(n - 1)(3n - 1) 2^{100}$ (disjoint p-NC) and $n^2 E_{\mathrm{hi}} < 2(n - 1)(2n - 1)^2 2^{100}$ (adjacent p-NC):

| $n$ | Nonabsorbing states | Certified $\mathbb{E}[\Phi]$ | Disjoint LB $\frac{(2n-1)(n-1)(3n-1)}{n^2}$ | Margin |
|---:|---:|---:|---:|---:|
| 2 | 5 | `4.0000000000` | `3.750000` | `+0.2500` |
| 3 | 15 | `9.4047619048` | `8.888889` | `+0.5159` |
| 4 | 42 | `15.2304362304` | `14.437500` | `+0.7929` |
| 5 | 108 | `21.2426642366` | `20.160000` | `+1.0827` |
| 6 | 271 | `27.3561529678` | `25.972222` | `+1.3839` |
| 7 | 655 | `33.5316971568` | `31.836735` | `+1.6950` |
| 8 | 1,547 | `39.7484806291` | `37.734375` | `+2.0141` |
| 9 | 3,567 | `45.9943094730` | `43.654321` | `+2.3400` |
| 10 | 8,066 | `52.2615099979` | `49.590000` | `+2.6715` |
| 11 | 17,899 | `58.5449817081` | `55.537190` | `+3.0078` |
| 12 | 39,069 | `64.8411849839` | `61.493056` | `+3.3481` |
| 13 | 83,969 | `71.1475761117` | `67.455621` | `+3.6920` |
| 14 | 177,946 | `77.4622735555` | `73.423469` | `+4.0388` |
| 15 | 372,162 | `83.7838514207` | `79.395556` | `+4.3883` |
| 16 | 768,924 | `90.1112065550` | `85.371094` | `+4.7401` |

The displayed decimals summarize the independent interval calculation. All decisions use integer bounds. The Lean proof above uses its own exact recurrence.

---

## Integer verifier

This appendix reproduces the [public verifier](https://github.com/lskarada/bipartite-mst-pnc/blob/63238df4c2eb1aca33c3d9c502ce049c3cd8a08b/verification/verify_small_n_certified.cpp) with additional runtime checks on state counts and arithmetic bounds. Save the C++ block as `verify_small_n_certified.cpp`. Run the commands below using a compiler that supports `unsigned __int128`. Each of the 15 lines must contain two `CERT_TRUE` results and the program must exit successfully. Decimals are display values. All sign decisions use integer interval endpoints.

```sh
clang++ -std=c++17 -O3 verify_small_n_certified.cpp -o verify_small_n_certified
./verify_small_n_certified
```

Each step combines components with the transition weights in the proof of Theorem 1. There are at most 32 components per state. Each processed state produces at most 496 unordered pair transitions. The program checks that no more than one million states are processed in a run for a given $n$. In units of $2^{-100}$, each upward rounding adds less than one unit of excess mass. Transition probabilities sum to one, so the total excess is less than $496\cdot10^6 < 2^{60}$. Thus every upper mass is at most $2^{100}+2^{60}$. Transition weights are at most 256 and the cost numerator is at most $8n^2\le 2048$. Even bounding the accumulated upper cost by 31 layers of $2048(2^{100}+2^{60})$ plus one rounding unit per processed state leaves the final comparison after multiplication by $n^2\le 256$ below $2^{128}$.

```cpp
// Certified pure-integer 128-bit interval arithmetic verifier for K_{n,n} MST p-NC (n = 2..16).
// ZERO floating-point in the probability propagation: every probability p in [0, 1] is bracketed as
//   L / 2^100 <= p <= U / 2^100   with exact __uint128_t floor/ceil integer division!
// Since Z <= n^2 <= 256, num_Phi <= 8n^2 <= 2048, and sum(U) <= 2^100 + 2^60:
//   U * w + Z - 1 < 2^110,  U * num_Phi + Z - 1 < 2^113,  n^2 * E_Phi.hi < 2^119 << 2^128 (zero overflow!).
// At the end, we check exact __uint128_t inequalities proving p_adj < p_0^2 and p_disj < p_0^2!

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>

using u128 = unsigned __int128;

static constexpr int SHIFT = 100;
static const u128 SCALE = (u128(1) << SHIFT);

struct Interval {
    u128 lo = 0;
    u128 hi = 0;
};

// State = sorted list of (a, b, count), packed into a compact vector of uint16_t:
// each entry packs (a << 10) | (b << 5) | count  (valid for a, b, count <= 31, i.e. n <= 16!).
using State = std::vector<uint16_t>;

struct StateHash {
    size_t operator()(const State& s) const noexcept {
        size_t h = 1469598103934665603ULL;
        for (uint16_t x : s) {
            h ^= x;
            h *= 1099511628211ULL;
        }
        return h;
    }
};

static inline uint16_t pack(int a, int b, int c) {
    return uint16_t((a << 10) | (b << 5) | c);
}
static inline int get_a(uint16_t x) { return (x >> 10) & 31; }
static inline int get_b(uint16_t x) { return (x >> 5) & 31; }
static inline int get_c(uint16_t x) { return x & 31; }

static State make_next_state(const State& s, int i1, int dec1, int i2, int dec2, int ma, int mb) {
    // Build next state preserving sorted order by (a, b)
    State out;
    out.reserve(s.size() + 1);
    uint16_t mkey = uint16_t((ma << 10) | (mb << 5));
    bool inserted = false;
    for (int idx = 0; idx < (int)s.size(); ++idx) {
        int a = get_a(s[idx]), b = get_b(s[idx]), c = get_c(s[idx]);
        if (idx == i1) c -= dec1;
        if (idx == i2) c -= dec2;
        uint16_t key = uint16_t((a << 10) | (b << 5));
        if (!inserted && key == mkey) {
            c += 1;
            inserted = true;
        } else if (!inserted && key > mkey) {
            out.push_back(pack(ma, mb, 1));
            inserted = true;
        }
        if (c > 0) out.push_back(pack(a, b, c));
    }
    if (!inserted) out.push_back(pack(ma, mb, 1));
    return out;
}

static void verify_n(int n) {
    std::unordered_map<State, Interval, StateHash> states;
    State init;
    init.push_back(pack(0, 1, n));
    init.push_back(pack(1, 0, n));
    states[init] = {SCALE, SCALE};

    // Track E[Phi] = E[sum_{v in V} deg(v)*(deg(v) - 1)] in units of 1 / SCALE!
    // Exact one-step formula on K_{n,n}:
    //   E[Delta Phi | S] = (2 / Z) * sum_i (2n - a_i - b_i) * (a_i + b_i - 1)
    //   For factorial Phi_L = sum_{u in L} deg(u)(deg(u)-1):
    //     E[Delta Phi_L | S] = (2 / Z) * sum_i (n - b_i) * (a_i + b_i - 1)
    //   For factorial Phi_R = sum_{v in R} deg(v)(deg(v)-1):
    //     E[Delta Phi_R | S] = (2 / Z) * sum_i (n - a_i) * (a_i + b_i - 1)
    //   Sum: E[Delta Phi | S] = (2 / Z) * sum_i (2n - a_i - b_i) * (a_i + b_i - 1) !!
    //   Note: numerator N_Phi(S) = 2 * sum_i (2n - a_i - b_i) * (a_i + b_i - 1) >= 0 ALWAYS!
    //   (And <= 2 * 2n * 2n = 8n^2 <= 2048, so U * N_Phi << 2^128 — zero overflow!)
    Interval E_Phi{0, 0};
    size_t total_states = 0;

    for (int k = 2 * n; k >= 2; --k) {
        total_states += states.size();
        if (total_states > 1000000) std::exit(3);
        std::unordered_map<State, Interval, StateHash> nxt;
        nxt.reserve(states.size() * 2 + 16);

        for (const auto& kv : states) {
            const State& st = kv.first;
            const Interval& pr = kv.second;
            int m = (int)st.size();
            int sum_ab = 0;
            uint64_t num_Phi = 0;
            for (int i = 0; i < m; ++i) {
                int a = get_a(st[i]), b = get_b(st[i]), c = get_c(st[i]);
                sum_ab += c * a * b;
                num_Phi += uint64_t(2) * uint64_t(c) * uint64_t(2 * n - a - b) * uint64_t(a + b - 1);
            }
            uint64_t Z = uint64_t(n * n - sum_ab);

            if (Z == 0 || Z > 256 || num_Phi > 2048 || pr.hi > SCALE + (u128(1) << 60)) std::exit(4);
            // Accumulate E_Phi += pr * (num_Phi / Z) with rigorous outward rounding!
            E_Phi.lo += (pr.lo * num_Phi) / Z;
            E_Phi.hi += (pr.hi * num_Phi + Z - 1) / Z;

            // Transitions
            for (int i1 = 0; i1 < m; ++i1) {
                int a1 = get_a(st[i1]), b1 = get_b(st[i1]), c1 = get_c(st[i1]);
                if (c1 >= 2 && a1 > 0 && b1 > 0) {
                    uint64_t w = uint64_t(c1) * uint64_t(c1 - 1) * uint64_t(a1) * uint64_t(b1);
                    State ns = make_next_state(st, i1, 2, -1, 0, 2 * a1, 2 * b1);
                    auto& dst = nxt[ns];
                    dst.lo += (pr.lo * w) / Z;
                    dst.hi += (pr.hi * w + Z - 1) / Z;
                }
                for (int i2 = i1 + 1; i2 < m; ++i2) {
                    int a2 = get_a(st[i2]), b2 = get_b(st[i2]), c2 = get_c(st[i2]);
                    uint64_t w = uint64_t(c1) * uint64_t(c2) * uint64_t(a1 * b2 + b1 * a2);
                    if (w == 0) continue;
                    State ns = make_next_state(st, i1, 1, i2, 1, a1 + a2, b1 + b2);
                    auto& dst = nxt[ns];
                    dst.lo += (pr.lo * w) / Z;
                    dst.hi += (pr.hi * w + Z - 1) / Z;
                }
            }
        }
        states.swap(nxt);
    }

    // Verify probability mass conservation at final state (n, n):
    if (states.size() != 1) {
        std::fprintf(stderr, "ERROR: final state count != 1 for n=%d\n", n);
        std::exit(1);
    }
    Interval fin = states.begin()->second;
    if (!(fin.lo <= SCALE && SCALE <= fin.hi)) {
        std::fprintf(stderr, "ERROR: probability mass interval does not contain 1 for n=%d!\n", n);
        std::exit(1);
    }

    // Exact integer inequalities for strict p-NC on K_{n,n}:
    //   Adjacent p-NC: E[Phi] < 2 * (n - 1) * (2n - 1)^2 / n^2
    //     <==> n^2 * E_Phi.hi < 2 * (n - 1) * (2n - 1)^2 * SCALE
    //   Disjoint p-NC: E[Phi] > (2n - 1) * (n - 1) * (3n - 1) / n^2
    //     <==> n^2 * E_Phi.lo > (2n - 1) * (n - 1) * (3n - 1) * SCALE
    u128 n2 = u128(n) * u128(n);
    u128 adj_ub = u128(2) * u128(n - 1) * u128(2 * n - 1) * u128(2 * n - 1) * SCALE;
    u128 disj_lb = u128(2 * n - 1) * u128(n - 1) * u128(3 * n - 1) * SCALE;

    bool adj_cert = (n2 * E_Phi.hi < adj_ub);
    bool disj_cert = (n2 * E_Phi.lo > disj_lb);

    long double e_lo = (long double)E_Phi.lo / (long double)SCALE;
    long double e_hi = (long double)E_Phi.hi / (long double)SCALE;
    long double lb_d = (long double)(2 * n - 1) * (n - 1) * (3 * n - 1) / (long double)(n * n);
    long double ub_a = 2.0L * (n - 1) * (2 * n - 1) * (2 * n - 1) / (long double)(n * n);
    u128 width = E_Phi.hi - E_Phi.lo;

    std::printf(
        "n=%2d | states=%7zu | E[Phi] in [%.10Lf, %.10Lf] (width=%.2e) | disj_LB=%.6Lf [%s] | adj_UB=%.6Lf [%s]\n",
        n, total_states, e_lo, e_hi, (double)((long double)width / (long double)SCALE),
        lb_d, disj_cert ? "CERT_TRUE" : "FAIL",
        ub_a, adj_cert ? "CERT_TRUE" : "FAIL"
    );
    std::fflush(stdout);
    if (!adj_cert || !disj_cert) {
        std::fprintf(stderr, "CERTIFICATION FAILED FOR n=%d!\n", n);
        std::exit(2);
    }
}

int main() {
    std::printf("CERTIFIED PURE-INTEGER 128-BIT INTERVAL ARITHMETIC VERIFICATION OF K_{n,n} MST p-NC (n = 2..16)\n");
    std::printf("============================================================================================================\n");
    for (int n = 2; n <= 16; ++n) {
        verify_n(n);
    }
    std::printf("============================================================================================================\n");
    std::printf("ALL n = 2..16 RIGOROUSLY CERTIFIED WITH ZERO FLOATING-POINT ASSUMPTIONS!\n");
    return 0;
}
```
