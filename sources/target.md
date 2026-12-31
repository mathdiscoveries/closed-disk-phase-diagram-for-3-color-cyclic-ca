# Closed-Disk Phase Diagram and Complete Classification of Scaling Limits for the Random Three-Color Cyclic Cellular Automaton Transient

## Definitions

### 1. The three-color cyclic cellular automaton on $\mathbb{Z}/n\mathbb{Z}$
For each integer $n \ge 3$, let $\mathbb{Z}/n\mathbb{Z}$ be the discrete cycle of $n$ sites with nearest neighbors $i - 1$ and $i + 1$ modulo $n$, and let $\Omega_n = (\mathbb{Z}/3\mathbb{Z})^{\mathbb{Z}/n\mathbb{Z}}$. Define the synchronous cellular automaton map $F : \Omega_n \to \Omega_n$ by
$$
(F(x))_i = \begin{cases}
x_i + 1 \pmod{3} & \text{if } x_{i-1} \equiv x_i + 1 \pmod{3} \text{ or } x_{i+1} \equiv x_i + 1 \pmod{3}, \\
x_i & \text{otherwise,}
\end{cases}
$$
for all $i \in \mathbb{Z}/n\mathbb{Z}$. For any deterministic initial configuration $x \in \Omega_n$, its *transient time* $\tau(x)$ is the least integer $t \ge 0$ for which there exists an integer $s \ge 1$ satisfying $F^{t+s}(x) = F^t(x)$.

For a sequence of probability triples $p^{(n)} = (p_{n,0}, p_{n,1}, p_{n,2})$ with $p_{n,0}, p_{n,1}, p_{n,2} \ge 0$ and $p_{n,0} + p_{n,1} + p_{n,2} = 1$ (allowed to vary arbitrarily with $n$), let $X = (X_i)_{i \in \mathbb{Z}/n\mathbb{Z}}$ be a random configuration in $\Omega_n$ with independent identically distributed coordinates $\mathbb{P}(X_i = a) = p_{n,a}$ ($a \in \{0, 1, 2\}$). Define the rescaled transient time
$$
Y_n = \frac{2\,\tau(X)}{n} \in [0, 1].
$$

### 2. Height lift, weak records, and first returns
For any $x \in \Omega_n$, let $d_i \in \{-1, 0, 1\}$ ($i \in \mathbb{Z}/n\mathbb{Z}$) be the unique representative in $\{-1, 0, 1\}$ of $x_{i+1} - x_i \pmod{3}$, and define the *winding number* $W(x) = \sum_{i=0}^{n-1} d_i \in 3\mathbb{Z}$. Set $\tilde{x} = x$ if $W(x) \ge 0$, and let $\tilde{x}$ be the spatial reflection $\tilde{x}_i = x_{-i \bmod n}$ if $W(x) < 0$, so that $\tilde{W} = W(\tilde{x}) = |W(x)| \ge 0$ with signed edge increments $\tilde{d}_i \in \{-1, 0, 1\}$.

Lift $\tilde{x}$ to $h : \mathbb{Z} \to \mathbb{Z}$ by choosing $h(0) \in \{0, 1, 2\}$ with $h(0) \equiv \tilde{x}_0 \pmod{3}$ and setting $h(i + 1) - h(i) = \tilde{d}_{i \bmod n}$ for all $i \in \mathbb{Z}$ (so $h(i + n) = h(i) + \tilde{W}$). Define the running maximum $R(m) = \max_{j \le m} h(j)$ ($m \in \mathbb{Z}$) and the $n$-periodic *weak-record set*
$$
\mathcal{R}(h) = \{m \in \mathbb{Z} : h(m) = R(m)\}.
$$
Set
$$
G(h) = \max\bigl\{b - a : a < b \text{ are consecutive elements of } \mathcal{R}(h)\bigr\},
$$
and for each $i \in \mathbb{Z}$ with $\tilde{d}_{i \bmod n} = -1$ define $k(i) = \min\{r \ge 1 : h(i + r) = h(i)\}$, putting
$$
D(h) = \max\bigl\{k(i) : i \in \mathbb{Z},\; \tilde{d}_{i \bmod n} = -1\bigr\}
$$
with the convention $\max \emptyset = 0$.

### 3. The rotation-invariant disk invariant $Z_n$
For each $n \ge 3$ and probability triple $p^{(n)} = (p_{n,0}, p_{n,1}, p_{n,2})$ (with color indices read modulo $3$), define the *winding parameter* $\lambda_n$, the *cyclic spike intensities* $u_a(n)$ ($a \in \mathbb{Z}/3\mathbb{Z}$), the *cyclic spike phase* $\theta_n \in \mathbb{R}/\mathbb{Z}$, and the *disk invariant* $Z_n \in \overline{\mathbb{D}^2} = \{z \in \mathbb{C} : |z| \le 1\}$ by
$$
\lambda_n = n\, p_{n,0}\, p_{n,1}\, p_{n,2}, \qquad u_a(n) = n\, p_{n,a}^2\, p_{n,a+1}\, \mathbf{1}_{\{p_{n,a+1} \le 1/2\}} \quad (a \in \mathbb{Z}/3\mathbb{Z}),
$$
$$
\theta_n = \sum_{a \in \mathbb{Z}/3\mathbb{Z}} \frac{u_a(n)}{1 + u_a(n)} \pmod{1}, \qquad Z_n = \frac{1}{1 + \lambda_n}\, e^{2\pi i \theta_n} \in \overline{\mathbb{D}^2}.
$$

### 4. The two-parameter Poisson step-and-spike family $L_{\lambda, \mu}$ and the infinite-winding law $L_\infty$
- **Finite-winding step-and-spike laws $L_{\lambda, \mu}$ ($(\lambda, \mu) \in [0, \infty)^2$).** On the unit circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ of circumference $1$, let $\Pi_+$, $\Pi_-$, and $\Pi_*$ be three independent homogeneous Poisson point processes of intensities $\lambda$, $\lambda$, and $\mu$, respectively (with the convention that a Poisson process of intensity $0$ is empty). Assign mark $+1$ to each point of $\Pi_+$, mark $-1$ to each point of $\Pi_-$, and mark $*$ (a *spike*) to each point of $\Pi_*$. Let $W_{\mathrm{P}} = |\Pi_+| - |\Pi_-|$ be the total signed mark. Traverse $\mathbb{T}$ clockwise, except that if $W_{\mathrm{P}} < 0$, reflect $\mathbb{T}$ via $u \mapsto -u \pmod{1}$ and swap $\Pi_+$ with $\Pi_-$ (equivalently, reverse traversal to counterclockwise, negate all $\pm 1$ marks, and leave $*$ marks unchanged). Almost surely, $\Pi_+$, $\Pi_-$, $\Pi_*$ are finite and pairwise disjoint, and the remaining signed total mark $W = ||\Pi_+| - |\Pi_-||$ is nonnegative.

  In the chosen clockwise traversal direction, assign a stopping arc length in $(0, 1]$ to each remaining $-1$ mark and each $*$ mark as follows:
  - *From each $-1$ mark $u \in \Pi_-$:* start a running sum at $-1$ (including $u$), advance clockwise around $\mathbb{T}$ adding $+1$ at each point of $\Pi_+$ and $-1$ at each point of $\Pi_-$ (ignoring $\Pi_*$), and stop at the first mark $v \in \Pi_+$ where the running sum returns to $0$; its arc length is $(v - u) \bmod 1 \in (0, 1)$.
  - *From each $*$ mark $u \in \Pi_*$:* start a running sum at $0$ (not including $u$), advance clockwise around $\mathbb{T}$ starting strictly after $u$, adding $+1$ at each point of $\Pi_+$ and $-1$ at each point of $\Pi_-$, and stop at the first point $v$ strictly after $u$ (up to one full turn around $\mathbb{T}$) at which either (i) $v \in \Pi_+$ and the running sum (including $v$) reaches $+1$, or (ii) $v \in \Pi_*$ and the running sum (of all $\pm 1$ marks strictly between $u$ and $v$) equals $0$. If $W = 0$ and no earlier stop occurs strictly before a full turn, the process stops at $u$ itself after one full turn, giving arc length $1$.

  Define $L_{\lambda, \mu} \in [0, 1]$ to be the maximum of all these stopping arc lengths over all remaining $-1$ marks and all $*$ marks, or $0$ if neither a $-1$ mark nor a $*$ mark remains. In particular, when $\mu = 0$, $\Pi_* = \emptyset$ almost surely and $L_{\lambda, 0}$ is the spike-free Poisson first-return maximum $L_\lambda$.

- **Infinite-winding law $L_\infty$.** Let $V_1, V_2, \dots$ be independent random variables with $V_j \sim \operatorname{Beta}(1/2, j/2)$ for every integer $j \ge 1$ (density $\frac{\Gamma((j+1)/2)}{\Gamma(1/2)\Gamma(j/2)} v^{-1/2}(1 - v)^{j/2 - 1}$ on $(0, 1)$), and define
$$
L_\infty = \sup_{j \ge 1} \left(V_j \prod_{i=1}^{j-1} (1 - V_i)\right),
$$
with the empty product for $j = 1$ equal to $1$.

- **Closed-disk parameterization $L : \overline{\mathbb{D}^2} \to \mathcal{P}([0, 1])$.** Let $\mathcal{P}([0, 1])$ denote the space of Borel probability measures on $[0, 1]$ equipped with the topology of weak convergence ($\Longrightarrow$). Define $L(0) = \operatorname{Law}(L_\infty)$, and for every $z = r e^{2\pi i \theta} \in \overline{\mathbb{D}^2} \setminus \{0\}$ with $r = |z| \in (0, 1]$ and unique $\theta \in [0, 1)$, set
$$
\lambda(z) = \frac{1 - r}{r} \in [0, \infty), \qquad \mu(z) = \frac{\theta}{1 - \theta} \in [0, \infty), \qquad L(z) = \operatorname{Law}\bigl(L_{\lambda(z), \mu(z)}\bigr).
$$
Let $\mathcal{L} = \{L(z) : z \in \overline{\mathbb{D}^2}\} \subset \mathcal{P}([0, 1])$.

---

## Main Theorems

### Theorem 1 (Exact Deterministic Transient Formula)
For every integer $n \ge 3$ and every configuration $x \in \Omega_n$, the set $\mathcal{R}(h)$ is nonempty, $k(i)$ is finite (at most $n$) for every $i \in \mathbb{Z}$ with $\tilde{d}_{i \bmod n} = -1$, and
$$
\tau(x) = \left\lfloor \frac{G(h)}{2} \right\rfloor = \left\lfloor \frac{D(h)}{2} \right\rfloor.
$$

### Theorem 2 (Closed-Disk Phase Diagram and Complete Classification of All Scaling Limits)
1. **Homeomorphic limit space and global identifiability.** The map $L : \overline{\mathbb{D}^2} \to \mathcal{L}$ is a homeomorphism from the closed unit disk $\overline{\mathbb{D}^2}$ onto $\mathcal{L} \subset \mathcal{P}([0, 1])$. In particular:
   - all laws in $\mathcal{L}$ are pairwise distinct: $\operatorname{Law}(L_{\lambda, \mu}) = \operatorname{Law}(L_{\lambda', \mu'})$ if and only if $(\lambda, \mu) = (\lambda', \mu')$, and $\operatorname{Law}(L_{\lambda, \mu}) \ne \operatorname{Law}(L_\infty)$ for all $(\lambda, \mu) \in [0, \infty)^2$;
   - for every fixed $\lambda \in [0, \infty)$, $L_{\lambda, \mu} \Longrightarrow L_{\lambda, 0}$ both as $\mu \downarrow 0$ and as $\mu \to \infty$;
   - for any sequences $\lambda_k \to \infty$ and $\mu_k \in [0, \infty)$, $L_{\lambda_k, \mu_k} \Longrightarrow L_\infty$.

2. **Complete realization.** Every law in $\mathcal{L}$ is realized as the weak limit of $Y_n$ along an explicit sequence of probability triples $(p_{n,0}, p_{n,1}, p_{n,2})_{n \ge 3}$.

3. **Unconditional necessary and sufficient convergence law.** For every sequence of probability triples $(p_{n,0}, p_{n,1}, p_{n,2})_{n \ge 3}$ on $\{0, 1, 2\}$ (with no restriction on $n \min_i p_{n,i}$) and every probability measure $\nu \in \mathcal{P}([0, 1])$,
   $$
   Y_n \Longrightarrow \nu \qquad \Longleftrightarrow \qquad \text{there exists } z \in \overline{\mathbb{D}^2} \text{ such that } Z_n \longrightarrow z \text{ in } \overline{\mathbb{D}^2} \text{ and } \nu = L(z).
   $$
   In particular, every subsequential weak limit of $Y_n$ belongs to $\mathcal{L}$, and:
   - *(Infinite-winding characterization)* $Y_n \Longrightarrow L_\infty$ if and only if $\lambda_n \to \infty$;
   - *(Exact dichotomy for the spike-free crossover law $L_{\lambda, 0}$)* for every $\lambda \in (0, \infty)$,
     $$
     Y_n \Longrightarrow L_{\lambda, 0} \qquad \Longleftrightarrow \qquad \lambda_n \to \lambda \quad \text{and} \quad n \min_{i \in \{0, 1, 2\}} p_{n,i} \to \infty;
     $$
   - *(Chiral zero-winding boundary)* for $\lambda = 0$, $Y_n \Longrightarrow L_{0, 0} = \delta_0$ if and only if $\lambda_n \to 0$ and $\theta_n \to 0 \pmod{1}$; here $n \min_i p_{n,i} \to \infty$ is sufficient (together with $\lambda_n \to 0$) but not necessary: for any $c > 0$ and $n \ge \max(3, \lceil c \rceil)$, the chiral pair of triples
     $$
     p^{(n)} = \left(1 - \frac{c}{n},\; 0,\; \frac{c}{n}\right) \qquad \text{versus} \qquad \widetilde{p}^{(n)} = \left(1 - \frac{c}{n},\; \frac{c}{n},\; 0\right)
     $$
     both have $\lambda_n = 0$ and $n \min_i p_{n,i} = 0$, yet yield $Y_n \Longrightarrow \delta_0$ for $p^{(n)}$ and $Y_n \Longrightarrow L_{0, c} \ne \delta_0$ for $\widetilde{p}^{(n)}$.

### Theorem 3 (Exact Distributional Invariants of the Limit Family $\mathcal{L}$)
Let $I_1(w) = \sum_{k=0}^\infty \frac{(w/2)^{2k+1}}{k!\,(k+1)!}$ denote the modified Bessel function of the first kind of order $1$.

1. **Exact dual atoms and continuity on $(0, 1)$.** For every $(\lambda, \mu) \in [0, \infty)^2$, $L_{\lambda, \mu}$ has no atoms in $(0, 1)$ (that is, $\mathbb{P}(L_{\lambda, \mu} = x) = 0$ for every $x \in \mathbb{R} \setminus \{0, 1\}$), exact atom at $0$
   $$
   \mathbb{P}(L_{\lambda, \mu} = 0) = e^{-\mu}\bigl(2 e^{-\lambda} - e^{-2\lambda}\bigr) > 0,
   $$
   and exact atom at $1$
   $$
   \mathbb{P}(L_{\lambda, \mu} = 1) = e^{-2\lambda}\left(\mu e^{-\mu} + \lambda\mu \int_0^1 x\, e^{-\mu x} \frac{I_1\bigl(2\lambda\sqrt{1 - x}\bigr)}{\sqrt{1 - x}}\, dx\right),
   $$
   where the integrand $\frac{I_1(2\lambda\sqrt{1 - x})}{\sqrt{1 - x}}$ extends continuously to value $\lambda$ at $x = 1$. In particular, $\mathbb{P}(L_{\lambda, \mu} = 1) > 0$ if and only if $\mu > 0$.

2. **Exact left-limit density at $1^-$.** For every $(\lambda, \mu) \in [0, \infty)^2$,
   $$
   \lim_{\varepsilon \downarrow 0} \frac{\mathbb{P}(1 - \varepsilon < L_{\lambda, \mu} < 1)}{\varepsilon} = \lambda e^{-2\lambda} I_1(2\lambda) + (2\lambda + \mu)\,\mathbb{P}(L_{\lambda, \mu} = 1).
   $$

3. **Exact zero-winding boundary law ($\lambda = 0$).** For every $\mu \in [0, \infty)$ and every $x \in (0, 1)$,
   $$
   \mathbb{P}(L_{0, \mu} \le x) = 1 + \sum_{1 \le j < 1/x} (-1)^j \frac{\mu^j (1 - j x)^{j - 1}}{j!} e^{-\mu j x}.
   $$
   In particular, $\mathbb{P}(L_{0, \mu} > x) = \mu e^{-\mu x}$ for all $x \in [1/2, 1)$.

4. **Exact infinite-winding law ($\lambda = \infty$).** The random variable $L_\infty$ has a continuous distribution giving probability one to $(0, 1)$ (in particular $\mathbb{P}(L_\infty = x) = 0$ for all $x \in \mathbb{R}$) and satisfies
   $$
   \mathbb{P}(L_\infty > x) = \frac{2}{\pi}\sqrt{\frac{1 - x}{x}} \qquad \text{for all } x \in \left[\tfrac{1}{2}, 1\right].
   $$
