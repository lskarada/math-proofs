# Tight Tangent Parabolas Imply 3-Convexity (Marinescu–Niculescu Problem 1)

[Bessenyei and Páles, Theorem A](https://files.ele-math.com/articles/mia-09-06.pdf) applies to a continuous function. Direct application to the derivative therefore covers the continuously differentiable case. Here the derivative is only assumed to exist on the interior. The Lean proof uses upper semicontinuity and a mean-value argument. We describe the method separately from the question of whether the result can also be derived from earlier criteria.

[Marinescu and Niculescu, §4, Problem 1](https://arxiv.org/pdf/2305.04353#page=9) discuss the tangent parabolas in terms of one-sided second derivatives. The Lean hypothesis only asks for a real quadratic coefficient at each interior point such that the parabola is above the graph to the left and below it to the right. A tight tangent with the stated crossing property therefore suffices. The proof does not require a one-sided second derivative or identify the coefficient with one.

**Author:** Lance Skarada  
**Formalization.** [Statement](Challenge.lean) and [Lean proof](Solution.lean). See the [verification notes](README.md) for version details.

---

## 1. Theorem Statement

Let $I \subseteq \mathbb{R}$ be an interval (`I.OrdConnected`), and let $f : \mathbb{R} \to \mathbb{R}$ be continuous on $I$ and differentiable on $\operatorname{int}(I)$ with derivative $f'$. Suppose $f$ admits a **tight tangent parabola** at every $a \in \operatorname{int}(I)$: there exists $c_a \in \mathbb{R}$ such that
$$P_a(x) := f(a) + f'(a)(x - a) + c_a (x - a)^2$$
satisfies $f(x) \le P_a(x)$ for all $x \in I$ with $x \le a$, and $f(x) \ge P_a(x)$ for all $x \in I$ with $x \ge a$.

**Theorem (Marinescu–Niculescu Problem 1, `arXiv:2305.04353`):**
1. (`marinescu_2305_deriv_convex`) The derivative $f'$ is convex on $\operatorname{int}(I)$.
2. (`marinescu_2305_tight_tangent_parabola_three_convex`) The function $f$ is $3$-convex on $I$: for all $x_0 < x_1 < x_2 < x_3$ in $I$, the third divided difference satisfies $[x_0, x_1, x_2, x_3; f] \ge 0$.

---

## 2. Proof (Four Elementary Real-Analysis Lemmas)

### Lemma 1 (Midpoint Slope Inequality)
For all $a, b \in \operatorname{int}(I)$ with $a < b$,
$$\frac{f(b) - f(a)}{b - a} \ge f'\!\left(\frac{a + b}{2}\right).$$

*Proof.* Set $m := (a + b)/2$ and $h := (b - a)/2 > 0$. Because $I$ is an interval, $[a, b] \subseteq \operatorname{int}(I)$, so $m \in \operatorname{int}(I)$. Let $P_m(x) = f(m) + f'(m)(x - m) + c_m(x - m)^2$ be a tight tangent parabola of $f$ at $m$. Evaluating at $a = m - h \le m$ and $b = m + h \ge m$ gives
$$f(a) \le f(m) - f'(m)h + c_m h^2, \qquad f(b) \ge f(m) + f'(m)h + c_m h^2.$$
Subtracting cancels $f(m)$ and $c_m h^2$, yielding $f(b) - f(a) \ge 2h f'(m) = (b - a)f'(m)$. Dividing by $b - a > 0$ gives the claim. $\square$

### Lemma 2 (Upper Semicontinuity of $f'$ on $\operatorname{int}(I)$)
For every $x \in \operatorname{int}(I)$ and every $\varepsilon > 0$, there exists $\eta > 0$ such that for all $y \in \operatorname{int}(I)$ with $|y - x| < \eta$, $f'(y) < f'(x) + \varepsilon$.

*Proof.* Pick $r > 0$ with $(x - r, x + r) \subseteq \operatorname{int}(I)$, and by differentiability at $x$ pick $r_1 > 0$ so that $|(f(x + t) - f(x))/t - f'(x)| < \varepsilon/2$ whenever $0 < |t| < r_1$ and $x + t \in \operatorname{int}(I)$. Set $\delta := \min(r/2, r_1)/2 > 0$. Then $[x - 2\delta, x + 2\delta] \subseteq \operatorname{int}(I)$ and averaging $t = \pm \delta$ yields
$$\frac{f(x + \delta) - f(x - \delta)}{2\delta} = \frac{1}{2}\left(\frac{f(x + \delta) - f(x)}{\delta} + \frac{f(x - \delta) - f(x)}{-\delta}\right) < f'(x) + \frac{\varepsilon}{2}.$$
By continuity of $f$ at $x \pm \delta \in \operatorname{int}(I)$, choose $\eta \in (0, \delta)$ such that $|y - x| < \eta$ implies $|f(y \pm \delta) - f(x \pm \delta)| < \delta\varepsilon/2$. Then $y \pm \delta \in (x - 2\delta, x + 2\delta) \subseteq \operatorname{int}(I)$, and Lemma 1 yields
$$f'(y) \le \frac{f(y + \delta) - f(y - \delta)}{2\delta} < \frac{f(x + \delta) - f(x - \delta)}{2\delta} + \frac{\varepsilon}{2} < f'(x) + \varepsilon. \qquad \square$$

### Lemma 3 (Convexity of $f'$ on $\operatorname{int}(I)$)
For all $u, v \in \operatorname{int}(I)$ with $u < v$ and all $w \in [u, v]$,
$$f'(w) \le \frac{v - w}{v - u} f'(u) + \frac{w - u}{v - u} f'(v).$$

*Proof.* Choose $\delta_0 > 0$ so that $[u - \delta_0, v + \delta_0] \subseteq \operatorname{int}(I)$, and define the quadratic
$$Q(x) := f'(u)(x - u) + \frac{f'(v) - f'(u)}{2(v - u)}(x - u)^2, \qquad Q'(x) = f'(u) + \frac{f'(v) - f'(u)}{v - u}(x - u).$$
Because $Q$ is quadratic, $\frac{Q(b) - Q(a)}{b - a} = Q'\bigl(\frac{a + b}{2}\bigr)$ holds identically for all $a < b$. Setting $H := f - Q$, we have $H'(u) = H'(v) = 0$, $H'$ is upper semicontinuous on $\operatorname{int}(I)$ (Lemma 2), and $H$ inherits the midpoint slope inequality $\frac{H(b) - H(a)}{b - a} \ge H'\bigl(\frac{a + b}{2}\bigr)$ on $\operatorname{int}(I)$.

Suppose for contradiction that $H'(w) > 0$ for some $w \in [u, v]$.
1. **Boundedness above:** Since $H$ is continuous on the compact interval $[u - \delta_0, v + \delta_0]$, $|H| \le K$ there for some $K \ge 0$, so for every $y \in [u, v]$, $H'(y) \le \frac{H(y + \delta_0) - H(y - \delta_0)}{2\delta_0} \le K/\delta_0$. Hence $M := \sup_{y \in [u, v]} H'(y)$ is finite and $M \ge H'(w) > 0$.
2. **Leftmost maximizer:** Because $H'$ is upper semicontinuous on compact $[u, v]$, the maximizer set $S := \{x \in [u, v] : H'(x) = M\}$ is nonempty and closed, so $x_0 := \inf S$ belongs to $S$ (i.e., $H'(x_0) = M$).
3. **MVT contradiction:** Since $H'(u) = H'(v) = 0 < M = H'(x_0)$, we have $u < x_0 < v$. Let $h := \min(x_0 - u, v - x_0) > 0$, so $[x_0 - h, x_0 + h] \subseteq [u, v] \subseteq \operatorname{int}(I)$. Applying the Mean Value Theorem to $H$ on $[x_0 - h, x_0]$ and $[x_0, x_0 + h]$ (requiring only differentiability of $H$, never continuity of $H'$) gives $\xi_1 \in (x_0 - h, x_0)$ and $\xi_2 \in (x_0, x_0 + h)$ with
   $$H(x_0) - H(x_0 - h) = H'(\xi_1) h, \qquad H(x_0 + h) - H(x_0) = H'(\xi_2) h.$$
   Because $\xi_1 \in [u, v]$ satisfies $\xi_1 < x_0 = \inf S$, we have $H'(\xi_1) < M$ strictly, while $H'(\xi_2) \le M$. Averaging gives
   $$\frac{H(x_0 + h) - H(x_0 - h)}{2h} = \frac{H'(\xi_1) + H'(\xi_2)}{2} < M = H'(x_0),$$
   contradicting the midpoint slope inequality for $H$ on $[x_0 - h, x_0 + h]$.

Thus $H'(w) \le 0$ for all $w \in [u, v]$, proving `ConvexOn ℝ (interior I) f'`. $\square$

### Lemma 4 (3-Convexity on $I$, Including Endpoints)
Let $x_0 < x_1 < x_2 < x_3$ in $I$. Then $[x_0, x_3] \subseteq I$ and $(x_0, x_3) \subseteq \operatorname{int}(I)$. Let $P$ be the Newton cubic interpolant of $f$ at $x_0, x_1, x_2, x_3$, whose leading coefficient is $A := [x_0, x_1, x_2, x_3; f]$ and whose derivative is the quadratic $P'(x) = 3A x^2 + 2Bx + C$. Applying Rolle's theorem to $R := f - P$ (continuous on $[x_0, x_3]$, differentiable on $(x_0, x_3) \subseteq \operatorname{int}(I)$, vanishing at $x_0, x_1, x_2, x_3$) on $[x_0, x_1]$, $[x_1, x_2]$, and $[x_2, x_3]$ produces $y_1 < y_2 < y_3$ strictly in $\operatorname{int}(I)$ with $f'(y_i) = P'(y_i)$. Computing the second divided difference of $P'$ gives $[y_1, y_2, y_3; P'] = 3A$, while convexity of $f'$ on $\operatorname{int}(I)$ (Lemma 3) implies $[y_1, y_2, y_3; f'] \ge 0$. Hence $3[x_0, x_1, x_2, x_3; f] = [y_1, y_2, y_3; f'] \ge 0$. $\blacksquare$

---

## 3. Provenance & Related Work

- **Source problem:** D.-Ş. Marinescu and C. P. Niculescu, *Old and new on the 3-convex functions*, `arXiv:2305.04353`, *Math. Inequal. Appl.* 26(4), pp. 911–933 (2023), Problem 1.
- **Prior literature:** Bessenyei and Páles (*MIA* 9(1), 2006, Theorem A) cover the $C^1(\operatorname{int} I)$ case; Olbryś (*JMAA* 475, 2019) uses both Hermite–Hadamard inequalities. Our proof eliminates both extra hypotheses using USC of $f'$ and the leftmost maximizer under the Mean Value Theorem.
- **Formalization:** Both theorems in [`Challenge.lean`](Challenge.lean) (`46` lines) are proved in [`Marinescu2305ThreeConvex/Proof.lean`](Marinescu2305ThreeConvex/Proof.lean) (`387` lines) and exported in [`Solution.lean`](Solution.lean) (`31` lines), with non-vacuity and anti-tautology checks in [`Marinescu2305ThreeConvex/Sanity.lean`](Marinescu2305ThreeConvex/Sanity.lean) (`120` lines).
