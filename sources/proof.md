# Proof of the Closed-Disk Phase Diagram and Complete Classification of Scaling Limits for the Random Three-Color Cyclic Cellular Automaton Transient

We follow the notation and definitions of `target.md`. Assuming standard probability results (such as the martingale functional central limit theorem, Donsker's invariance principle, the continuous mapping theorem, the Mecke formula for Poisson point processes, the Brownian reflection principle, and Scheffé's lemma), the proof is self-contained and organized into seven sections:

1. **Section 1** proves **Theorem 1** (the exact deterministic height-lift, weak-record gap, and first-return formulas for $\tau(x)$).
2. **Section 2** proves **Theorem 3(1)–(3)** (exact dual atoms at $0$ and $1$, continuity on $(0, 1)$, exact left-limit density at $1^-$, and exact zero-winding Whitworth–Stevens law for $L_{0, \mu}$).
3. **Section 3** proves the **Martingale Functional Central Limit Theorem** and **almost-sure continuity** of the periodic running-maximum gap functional $\Phi \circ \mathcal{T}$ (together with the flat-interval upper bound $L_{\mathrm{flat}}$), establishing $Y_n \Longrightarrow \Phi(\mathcal{T}(B))$ whenever $\lambda_n \to \infty$.
4. **Section 4** identifies $\Phi(\mathcal{T}(B)) \stackrel{d}{=} L_\infty$ and proves **Theorem 3(4)** via the auxiliary symmetric lazy walk, indexed cyclic weak-record cutting, exact rationalized generating functions, and size-biased convergence.
5. **Section 5** proves **Theorem 2(1)** (global identifiability of all laws in $\mathcal{L}$, continuity of $L : \overline{\mathbb{D}^2} \to \mathcal{L}$ across all boundary and origin limits, and the homeomorphism theorem).
6. **Section 6** establishes convergence in all finite-winding regimes (the dense spike-free regime, the two-dense-color step-and-spike regime, and the single-dominant-color zero-winding boundary regimes).
7. **Section 7** proves the **Key Engine** ($Z_n \to z \implies Y_n \Longrightarrow L(z)$) by an exhaustive compactness analysis of the $2$-simplex and completes **Theorem 2(2)–(3)** (complete realization, unconditional equivalence, infinite-winding characterization, spike-free dichotomy, and chiral zero-winding boundary).

Throughout the proof, we use the following elementary cyclic covering lemma whenever we need a deterministic bound on gaps from hitting a bounded family of arcs.

**Lemma 0.1 (Cyclic block cover).** *Let $n \ge 3$ and $\varepsilon \in (0, 1/2)$ satisfy $L := \lfloor \varepsilon n / 2 \rfloor \ge 1$. Set $K := \lceil n / L \rceil \le \frac{4}{\varepsilon} + 1$ (since $\lfloor t \rfloor \ge t/2$ for all $t \ge 1$, giving $L \ge \varepsilon n / 4$ and $n/L \le 4/\varepsilon$), and for $r = 0, 1, \dots, K - 1$ define the cyclic arc $B_r := \{rL + j \bmod n : 0 \le j \le L - 1\} \subset \mathbb{Z}/n\mathbb{Z}$ of $L$ consecutive sites. Then every cyclic arc of $\mathbb{Z}/n\mathbb{Z}$ consisting of $\lfloor \varepsilon n \rfloor$ consecutive sites contains $B_r$ for some $r \in \{0, \dots, K - 1\}$. Consequently, if a subset $A \subseteq \mathbb{Z}/n\mathbb{Z}$ intersects every $B_r$ ($0 \le r \le K - 1$), then $A$ is nonempty and the cyclic distance between consecutive elements of $A$ is at most $2L \le \varepsilon n$.*

*Proof.* Since $2L = 2\lfloor \varepsilon n / 2 \rfloor \le \lfloor \varepsilon n \rfloor$ and $\varepsilon < 1/2$, we have $2L < n$. Let $I = \{a + j \bmod n : 0 \le j \le 2L - 1\}$ be any cyclic arc of $2L$ consecutive sites, with $a \in \{0, 1, \dots, n - 1\}$.
- If $a \le (K - 1)L$, let $r = \lceil a / L \rceil \in \{0, \dots, K - 1\}$. Then $a \le rL \le a + L - 1$, so $[rL, rL + L - 1] \subseteq [a, a + 2L - 2] \subset [a, a + 2L - 1]$, giving $B_r \subseteq I$.
- If $a > (K - 1)L$, then since $KL \ge n$ we have $a < n \le KL = (K - 1)L + L < a + L$, hence $n \le a + L - 1$ and $[n, n + L - 1] \subseteq [a, a + 2L - 2] \subset [a, a + 2L - 1]$. Reducing modulo $n$ gives $B_0 \subseteq I$.

Thus every arc of $\lfloor \varepsilon n \rfloor \ge 2L$ consecutive sites contains some $B_r$. Finally, if $A$ meets every $B_r$ and $x < y$ are consecutive elements of $A$ lifted $n$-periodically to $\mathbb{Z}$, then the open interval $(x, y)$ contains $y - x - 1$ sites and avoids $A$, so $y - x - 1 < 2L$, whence $y - x \le 2L \le \varepsilon n$. $\square$

---

## 1. Exact Deterministic Transient Formula (Proof of Theorem 1)

Fix an integer $n \ge 3$ and a configuration $x \in \Omega_n = (\mathbb{Z}/3\mathbb{Z})^{\mathbb{Z}/n\mathbb{Z}}$.

### 1.1 Spatial reflection and lifted dynamics
The local rule $F$ is symmetric in left and right neighbors, so it commutes with the spatial reflection $(Rx)_i = x_{-i \bmod n}$; hence $\tau(Rx) = \tau(x)$. The signed edge increments $d_i \in \{-1, 0, 1\}$ satisfy $d_i \equiv x_{i+1} - x_i \pmod{3}$, so
$$
W(x) = \sum_{i=0}^{n-1} d_i \equiv \sum_{i=0}^{n-1} (x_{i+1} - x_i) = 0 \pmod{3},
$$
meaning $W(x) \in 3\mathbb{Z}$. For $Rx$, we have $d_i(Rx) \equiv x_{-i-1} - x_{-i} \equiv -d_{(-i-1) \bmod n} \pmod{3}$, so $d_i(Rx) = -d_{(-i-1) \bmod n}$ and $W(Rx) = -W(x)$. Replacing $x$ by $\tilde{x} \in \{x, Rx\}$ with $\tilde{W} = |W(x)| \ge 0$ preserves $\tau$. Suppressing tildes, we assume $W = W(x) \ge 0$ for the remainder of Section 1.

Let $h : \mathbb{Z} \to \mathbb{Z}$ be the height lift with $h(0) \in \{0, 1, 2\}$, $h(0) \equiv x_0 \pmod{3}$, and $h(i + 1) - h(i) = d_{i \bmod n}$ for all $i \in \mathbb{Z}$. By induction, $h(i) \equiv x_{i \bmod n} \pmod{3}$, $|h(i+1) - h(i)| \le 1$, and $h(i + n) = h(i) + W$ for all $i \in \mathbb{Z}$. For every integer $t \ge 0$, define
$$
h_t(i) = \max_{|j - i| \le t} h(j) \qquad (i \in \mathbb{Z}).
$$

**Lemma 1.1.** *For every $t \ge 0$ and $i \in \mathbb{Z}$, we have $|h_t(i + 1) - h_t(i)| \le 1$, $h_t(i + n) = h_t(i) + W$, $h_{t+1}(i) = \max\{h_t(i - 1), h_t(i), h_t(i + 1)\}$, and $h_t(i) \equiv (F^t x)_{i \bmod n} \pmod{3}$.*

*Proof.* The recursion $h_{t+1}(i) = \max_{|u - i| \le 1} h_t(u)$ follows directly from $\{j : |j - i| \le t + 1\} = \bigcup_{|u - i| \le 1} \{j : |j - u| \le t\}$, and $h_t(i + n) = h_t(i) + W$ follows from $h(j + n) = h(j) + W$. We prove the $1$-Lipschitz bound and congruence mod $3$ by induction on $t$. Both hold at $t = 0$ since $h_0 = h$. Assuming they hold at $t$:
- For every $u \in \{i - 1, i, i + 1\}$, $h_t(u) \le h_t(u + 1) + 1 \le h_{t+1}(i + 1) + 1$, so $h_{t+1}(i) \le h_{t+1}(i + 1) + 1$; symmetrically $h_{t+1}(i + 1) \le h_{t+1}(i) + 1$, giving $|h_{t+1}(i + 1) - h_{t+1}(i)| \le 1$.
- Because $h_t(i \pm 1) - h_t(i) \in \{-1, 0, 1\}$, we have $h_{t+1}(i) \in \{h_t(i), h_t(i) + 1\}$, with $h_{t+1}(i) = h_t(i) + 1$ iff $h_t(i - 1) = h_t(i) + 1$ or $h_t(i + 1) = h_t(i) + 1$. Since increments lie in $\{-1, 0, 1\}$, equality $h_t(i \pm 1) = h_t(i) + 1$ is equivalent to $h_t(i \pm 1) \equiv h_t(i) + 1 \pmod{3}$, i.e., $(F^t x)_{(i \pm 1) \bmod n} \equiv (F^t x)_{i \bmod n} + 1 \pmod{3}$. Hence $h_{t+1}(i) \equiv (F^{t+1} x)_{i \bmod n} \pmod{3}$. $\square$

### 1.2 Running maximum, periodicity criterion, and exact formulas
Since $W \ge 0$, $h(j - mn) = h(j) - mW \le h(j)$ for every integer $m \ge 0$, so
$$
R(m) = \max_{j \le m} h(j) = \max_{m - n < j \le m} h(j) \qquad (m \in \mathbb{Z})
$$
is finite, nondecreasing, satisfies $R(m + 1) - R(m) \in \{0, 1\}$, and $R(m + n) = R(m) + W$. The weak-record set $\mathcal{R}(h) = \{m \in \mathbb{Z} : h(m) = R(m)\}$ is $n$-periodic and nonempty: indeed, for any $m \in \mathbb{Z}$, a maximizer $j^* \in (m - n, m]$ of $h$ satisfies $R(j^*) \le R(m) = h(j^*) \le R(j^*)$, so $j^* \in \mathcal{R}(h)$.

**Lemma 1.2.** *For every integer $t \ge 0$, there exists $s \ge 1$ with $F^{t+s}(x) = F^t(x)$ if and only if $h_t(i) = R(i + t)$ for all $i \in \mathbb{Z}$.*

*Proof.* ($\Leftarrow$) If $h_t(i) = R(i + t)$ for all $i \in \mathbb{Z}$, then $h_t$ is nondecreasing, so induction via Lemma 1.1 yields $h_{t+r}(i) = R(i + t + r)$ for all $r \ge 0$. At $r = n \ge 1$, $h_{t+n}(i) = R(i + t) + W = h_t(i) + W \equiv h_t(i) \pmod{3}$ since $3 \mid W$, so $F^{t+n}(x) = F^t(x)$.

($\Rightarrow$) Suppose $F^{t+s}(x) = F^t(x)$ for some $s \ge 1$. Pick an integer $k \ge 1$ such that $T := t + kns \ge n$. Then $F^T(x) = F^t(x)$ and $2T \ge n$, so $[i - T, i + T] \supseteq (i + T - n, i + T]$ and
$$
h_T(i) = \max_{i - T \le j \le i + T} h(j) = R(i + T) = R(i + t) + ks W \equiv R(i + t) \pmod{3}.
$$
Put $g(i) := R(i + t) - h_t(i)$. For all $i \in \mathbb{Z}$: (i) $g(i) \ge 0$ since $h_t(i) \le \max_{j \le i+t} h(j) = R(i + t)$; (ii) $g(i) \equiv R(i + t) - h_T(i) \equiv 0 \pmod{3}$; and (iii) $g(i + 1) - g(i) \in \{0, 1\} - \{-1, 0, 1\} = \{-1, 0, 1, 2\}$. Because $0$ is the unique multiple of $3$ in $\{-1, 0, 1, 2\}$, $g$ is constant on $\mathbb{Z}$. Choosing $m_0 \in \mathcal{R}(h)$ and $i_0 = m_0 - t$ gives $m_0 = i_0 + t \in [i_0 - t, i_0 + t]$, so $h_t(i_0) \ge h(m_0) = R(m_0) = R(i_0 + t)$, forcing $g(i_0) \le 0$. Thus $g \equiv 0$. $\square$

*Proof of Theorem 1.* For each $m \in \mathbb{Z}$, set $r(m) := \max\{r \in \mathcal{R}(h) : r \le m\}$ and $j^* := \max\{j \le m : h(j) = R(m)\}$. Since $h(j) \le R(m) = h(j^*)$ for all $j \le j^*$, we have $j^* \in \mathcal{R}(h)$ and $r(m) \ge j^*$; conversely, any $r \in \mathcal{R}(h)$ with $j^* < r \le m$ would satisfy $h(r) < R(m) = h(j^*) \le R(r)$, contradicting $r \in \mathcal{R}(h)$. Thus $r(m) = j^*$. Substituting $m = i + t$,
$$
h_t(i) = R(i + t) \iff \max_{m - 2t \le j \le m} h(j) = R(m) \iff r(m) \ge m - 2t \iff m - r(m) \le 2t.
$$
As $m$ runs over $[a, b - 1]$ between consecutive elements $a < b$ of $\mathcal{R}(h)$, $m - r(m) = m - a$ has maximum $b - a - 1$. Hence $\max_{m \in \mathbb{Z}} (m - r(m)) = G(h) - 1$, and by Lemma 1.2, $\tau(x)$ is the least integer $t \ge 0$ with $2t \ge G(h) - 1$, namely $\tau(x) = \lfloor G(h)/2 \rfloor$.

Next, for every $i \in \mathbb{Z}$ with $d_{i \bmod n} = -1$, we have $h(i + 1) = h(i) - 1$ and $h(i + n) = h(i) + W \ge h(i)$. Since increments lie in $\{-1, 0, 1\}$, the discrete intermediate value property gives a least $k(i) \in \{2, \dots, n\}$ with $h(i + k(i)) = h(i)$.
- If $G(h) = 1$, then $\mathcal{R}(h) = \mathbb{Z}$, $h = R$ is nondecreasing, no down-step occurs, $D(h) = 0$, and $\lfloor G(h)/2 \rfloor = 0 = \lfloor D(h)/2 \rfloor$.
- If $G(h) \ge 2$, take consecutive $a < b$ in $\mathcal{R}(h)$ with $b - a \ge 2$. Since $(a, b) \cap \mathcal{R}(h) = \emptyset$, $R$ is constant on $[a, b - 1]$ (any first jump of $R$ in $(a, b)$ would lie in $\mathcal{R}(h)$), so $h(j) < R(a) = h(a)$ for all $a < j < b$. In particular $d_{a \bmod n} = -1$, and $h(a) = R(a) \le R(b) = h(b) \le h(b - 1) + 1 \le h(a)$, so $h(b) = h(a)$ and $k(a) = b - a$, giving $D(h) \ge G(h)$. Conversely, for any $i$ with $d_{i \bmod n} = -1$, let $a = r(i)$ and $b = \min\{r \in \mathcal{R}(h) : r > a\}$ so $a \le i < b$. If $i = a$, then $k(i) = b - a \le G(h)$; if $a < i < b$, then $h(i + 1) < h(i) < h(a) = h(b)$, so $h$ hits $h(i)$ strictly before $b$, giving $k(i) < b - i < b - a \le G(h)$. Hence $D(h) = G(h)$ whenever $G(h) \ge 2$, and $\tau(x) = \lfloor G(h)/2 \rfloor = \lfloor D(h)/2 \rfloor$ in all cases. $\square$

---

## 2. Exact Distributional Invariants of $L_{\lambda, \mu}$ (Proof of Theorem 3(1)–(3))

Fix $(\lambda, \mu) \in [0, \infty)^2$ and let $(\Pi_+, \Pi_-, \Pi_*)$ be independent homogeneous Poisson point processes on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ of intensities $\lambda, \lambda, \mu$, respectively. Almost surely all points of $\Pi := \Pi_+ \cup \Pi_- \cup \Pi_*$ are finitely many and pairwise distinct. Throughout Section 2, for any homogeneous Poisson point process on $\mathbb{T}$ or $[0, 1]$ of intensity $\alpha \ge 0$, we fix the canonical regular conditional distribution given its total count $k \ge 0$ (and likewise given any joint count tuple of independent homogeneous Poisson processes) to be the i.i.d.-uniform kernel on $\mathbb{T}^k$ or $[0, 1]^k$ for every integer $k \ge 0$, including null counts $k \ge 1$ when $\alpha = 0$ (which carry weight $0$ when integrating over the count).

### 2.1 Well-definedness, continuity on $(0, 1)$, and exact atom at $0$
After applying the reflection/negation rule when $|\Pi_+| < |\Pi_-|$, the remaining signed total mark $W = ||\Pi_+| - |\Pi_-||$ is nonnegative, the remaining number of $-1$ marks is $\min(|\Pi_+|, |\Pi_-|)$, and the number of $*$ marks is $|\Pi_*|$.
- From every remaining $-1$ mark $u$, advancing clockwise through all remaining $\pm 1$ marks strictly before returning to $u$ moves the running sum from $-1$ to $W \ge 0$ in unit steps, so it hits $0$ at some $+1$ mark $v$ at clockwise distance $(v - u) \bmod 1 \in (0, 1)$.
- From every $*$ mark $u$, if $W \ge 1$ the running sum over all $\pm 1$ marks reaches $W \ge 1$ strictly before a full turn, so $u$ stops strictly before a full turn at distance in $(0, 1)$; if $W = 0$ and no earlier stop occurs, $u$ stops at itself after one full turn at distance $1$.

Thus $L_{\lambda, \mu} \in [0, 1]$ is well-defined almost surely, and $L_{\lambda, \mu} = 0$ if and only if no $-1$ mark remains and no $*$ mark exists, i.e., $\min(|\Pi_+|, |\Pi_-|) = 0$ and $|\Pi_*| = 0$. By independence,
$$
\mathbb{P}(L_{\lambda, \mu} = 0) = \mathbb{P}(|\Pi_*| = 0)\,\mathbb{P}\bigl(|\Pi_+| = 0 \text{ or } |\Pi_-| = 0\bigr) = e^{-\mu}\bigl(2 e^{-\lambda} - e^{-2\lambda}\bigr) > 0. \tag{2.1}
$$
For any $x \in \mathbb{R} \setminus \{0, 1\}$, we trivially have $\mathbb{P}(L_{\lambda, \mu} = x) = 0$ if $x \notin (0, 1)$. If $x \in (0, 1)$, then $L_{\lambda, \mu} = x$ implies that some ordered pair of distinct points $(u, v)$ in $\Pi$ satisfies $(v - u) \bmod 1 = x$. Conditioned on $(|\Pi_+|, |\Pi_-|, |\Pi_*|) = (k_+, k_-, k_*)$, the $k_+ + k_- + k_*$ locations are i.i.d. uniform on $\mathbb{T}$, so $(v - u) \bmod 1 \sim \operatorname{Uniform}(0, 1)$ for each ordered pair of distinct points; a finite union bound and summing over $(k_+, k_-, k_*)$ gives $\mathbb{P}(L_{\lambda, \mu} = x) = 0$.

### 2.2 Dyck level-$0$ occupation law and exact atom at $1$
Let $\widetilde{\Pi}_+, \widetilde{\Pi}_-, \widetilde{\Pi}_*$ be independent homogeneous Poisson point processes on $[0, 1]$ of intensities $\lambda, \lambda, \mu$, and set $S(t) = |\widetilde{\Pi}_+ \cap [0, t]| - |\widetilde{\Pi}_- \cap [0, t]|$ for $t \in [0, 1]$. Define the *balanced nonpositive bridge survival probability*
$$
q(\lambda, \mu) := \mathbb{P}\Bigl(S(1) = 0,\; \max_{t \in [0, 1]} S(t) = 0,\; \text{and } \widetilde{\Pi}_* \cap \{t \in (0, 1) : S(t) = 0\} = \emptyset\Bigr). \tag{2.2}
$$

**Lemma 2.1.** *For every $(\lambda, \mu) \in [0, \infty)^2$,*
$$
q(\lambda, \mu) = e^{-2\lambda}\left(e^{-\mu} + \lambda \int_0^1 x\, e^{-\mu x} \frac{I_1\bigl(2\lambda\sqrt{1 - x}\bigr)}{\sqrt{1 - x}}\, dx\right). \tag{2.3}
$$

*Proof.* Decompose (2.2) over the event $A_k := \{|\widetilde{\Pi}_+| = |\widetilde{\Pi}_-| = k\}$ ($k \ge 0$), which has probability $e^{-2\lambda} \lambda^{2k}/(k!)^2$. For $k = 0$, $S \equiv 0$ on $[0, 1]$, so $\{t \in (0, 1) : S(t) = 0\}$ has Lebesgue measure $1$ and $\mathbb{P}(\widetilde{\Pi}_* \cap (0, 1) = \emptyset) = e^{-\mu}$, contributing $e^{-2\lambda} e^{-\mu}$.

Now fix $k \ge 1$. Under the canonical i.i.d.-uniform conditional kernel given $A_k$ (for all $\lambda \ge 0$, weighted by $\mathbb{P}(A_k) = 0$ when $\lambda = 0$), the $2k$ points of $\widetilde{\Pi}_+ \cup \widetilde{\Pi}_-$ have order statistics $0 < U_{(1)} < \dots < U_{(2k)} < 1$ of $2k$ i.i.d. $\operatorname{Uniform}(0, 1)$ variables, independent of a uniformly chosen sign word $\sigma = (\sigma_1, \dots, \sigma_{2k}) \in \{-1, +1\}^{2k}$ with $k$ pluses and $k$ minuses (out of $\binom{2k}{k}$ words). The event $\{\max_{[0, 1]} S = 0\}$ holds if and only if $-\sigma$ is a Dyck path of semilength $k$ (all partial sums of $-\sigma$ are $\ge 0$ and the total sum is $0$).

We count the number $D(k, j)$ of Dyck paths of semilength $k$ having exactly $j$ returns to $0$ ($1 \le j \le k$). Every such Dyck path splits uniquely into $j$ primitive excursions $E_1, \dots, E_j$ (each starting with $+1$, staying $\ge 1$ until its final $-1$). Deleting the final $-1$ of each $E_r$ and concatenating produces a walk of $2k - j$ steps in $\{+1, -1\}$ from $0$ to $j$ that stays strictly positive at every step $1, \dots, 2k - j$ (conversely, cutting immediately after the last visit to each height $1, \dots, j$ and appending $-1$ to each piece recovers $E_1, \dots, E_j$ uniquely). Any walk of $2k - j$ steps from $0$ to $j$ staying $> 0$ starts with $+1$ and continues from $(1, 1)$ to $(2k - j, j)$ in $2k - j - 1$ steps ($k - 1$ up, $k - j$ down) without touching $0$. By André's reflection principle (reflecting the prefix up to the first hit of $0$ puts bad paths in bijection with paths from $(1, -1)$ to $(2k - j, j)$, which have $k$ up-steps and $k - j - 1$ down-steps),
$$
D(k, j) = \binom{2k - j - 1}{k - 1} - \binom{2k - j - 1}{k} = \frac{j}{k}\binom{2k - j - 1}{k - 1}.
$$

Given a Dyck path $-\sigma$ with $j$ returns to $0$, the $2k$ points $U_{(1)} < \dots < U_{(2k)}$ partition $[0, 1]$ into $2k + 1$ spacings $(D_0, D_1, \dots, D_{2k}) \sim \operatorname{Dirichlet}(1, \dots, 1)$, and the level-$0$ set $Z := \{t \in (0, 1) : S(t) = 0\}$ is the union of exactly $j + 1$ of these spacings (the initial spacing $D_0$ plus the $j$ spacings immediately following the $j$ returns to $0$). Hence the Lebesgue measure $|Z|$ has distribution $\operatorname{Beta}(j + 1, 2k - j)$ with density $\frac{(2k)!}{j!(2k - j - 1)!} x^j (1 - x)^{2k - j - 1}$ on $(0, 1)$. Weighting by $D(k, j)/\binom{2k}{k}$ and summing over $j = 1, \dots, k$, the sub-density of $|Z|$ on $\{\max_{[0, 1]} S = 0\}$ given $A_k$ simplifies via exact factorial cancellation to
$$
\begin{aligned}
\sum_{j=1}^k \frac{j}{k}\frac{(2k - j - 1)!}{(k - 1)!(k - j)!} \cdot \frac{(k!)^2}{(2k)!} \cdot \frac{(2k)!}{j!(2k - j - 1)!} x^j (1 - x)^{2k - j - 1}
&= k\, x (1 - x)^{k - 1} \sum_{j=1}^k \binom{k - 1}{j - 1} x^{j - 1}(1 - x)^{k - j} \\
&= k\, x (1 - x)^{k - 1}.
\end{aligned}
$$
By independence of $\widetilde{\Pi}_*$ from $(\widetilde{\Pi}_+, \widetilde{\Pi}_-)$, the probability that $\widetilde{\Pi}_* \cap Z = \emptyset$ given $|Z| = x$ is $e^{-\mu x}$. Multiplying by $\mathbb{P}(A_k) = e^{-2\lambda} \lambda^{2k}/(k!)^2$ and summing over $k \ge 1$ via Tonelli's theorem gives
$$
\sum_{k=1}^\infty e^{-2\lambda} \frac{\lambda^{2k}}{(k!)^2} \int_0^1 e^{-\mu x} k\, x (1 - x)^{k - 1}\, dx
= e^{-2\lambda} \lambda \int_0^1 x\, e^{-\mu x} \left(\sum_{k=1}^\infty \frac{\lambda^{2k - 1} (1 - x)^{k - 1}}{(k - 1)!\, k!}\right) dx,
$$
and the inner series equals $I_1(2\lambda\sqrt{1 - x})/\sqrt{1 - x}$ (which extends continuously to $\lambda$ at $x = 1$). Adding the $k = 0$ term yields (2.3). $\square$

*Proof of the exact atom at $1$ (Theorem 3(1)).* Since every $-1$ mark has stopping arc length strictly less than $1$, we have $L_{\lambda, \mu} = 1$ if and only if $W = 0$ and there exists a spike $u \in \Pi_*$ whose stopping arc length equals $1$ (that is, starting from $u$, the running sum of $\Pi_+ \cup \Pi_-$ stays $\le 0$ around $\mathbb{T}$ and returns to $0$, and no other point of $\Pi_*$ lies at running sum $0$). At most one $u \in \Pi_*$ can have this property (two such spikes would stop at each other at distance $< 1$). Hence $\mathbf{1}_{\{L_{\lambda, \mu} = 1\}}$ equals the sum over $u \in \Pi_*$ of the indicator that $u$ satisfies this condition. By the Mecke formula for the homogeneous Poisson process $\Pi_*$ of intensity $\mu$ on $\mathbb{T}$ and rotation invariance,
$$
\mathbb{P}(L_{\lambda, \mu} = 1) = \mu \int_{\mathbb{T}} q(\lambda, \mu)\, du = \mu\, q(\lambda, \mu). \tag{2.4}
$$
Substituting (2.3) gives the claimed formula in Theorem 3(1). Since $q(\lambda, \mu) \ge e^{-2\lambda - \mu} > 0$, we have $\mathbb{P}(L_{\lambda, \mu} = 1) > 0$ if and only if $\mu > 0$. This completes the proof of Theorem 3(1). $\square$

### 2.3 Exact left-limit density at $1^-$ (Proof of Theorem 3(2))
Fix $(\lambda, \mu) \in [0, \infty)^2$ and let $\varepsilon \in (0, 1/4)$. Let $\Pi = \Pi_+ \cup \Pi_- \cup \Pi_*$, which is a homogeneous Poisson point process of intensity $\gamma := 2\lambda + \mu$ on $\mathbb{T}$. Let $\mathcal{C}(\varepsilon)$ be the event that there exist three distinct points of $\Pi$ contained in some closed arc of $\mathbb{T}$ of length $2\varepsilon$, or two disjoint pairs of distinct points of $\Pi$ each at circular distance $< \varepsilon$.

**Lemma 2.2.** *Let $N := |\Pi| \sim \operatorname{Poisson}(\gamma)$, with the canonical i.i.d.-uniform regular conditional kernel given $N = n$ for every integer $n \ge 0$ (including null counts $n \ge 1$ when $\gamma = 0$). For every $\varepsilon \in (0, 1/4)$ and every integer $n \ge 0$,*
$$
\mathbb{P}\bigl(\mathcal{C}(\varepsilon) \mid N = n\bigr) \le \left(\frac{8}{3} n^3 + \frac{1}{2} n^4\right)\varepsilon^2.
$$
*Consequently, $\mathbb{P}(\mathcal{C}(\varepsilon)) = O_{\lambda, \mu}(\varepsilon^2)$ and $\mathbb{E}[N^2\,\mathbf{1}_{\mathcal{C}(\varepsilon)}] = O_{\lambda, \mu}(\varepsilon^2)$ as $\varepsilon \downarrow 0$.*

*Proof.* Under the canonical conditional kernel given $N = n$, the points $U_1, \dots, U_n$ of $\Pi$ are i.i.d. uniform on $\mathbb{T}$. Since $4\varepsilon < 1$:
- For any fixed unordered triple $\{a, b, c\} \subseteq \{1, \dots, n\}$, if $U_a, U_b, U_c$ lie in some closed arc of length $2\varepsilon$, then $U_b$ and $U_c$ both lie in $[U_a - 2\varepsilon, U_a + 2\varepsilon] \bmod 1$, which occurs with probability $(4\varepsilon)^2 = 16\varepsilon^2$. By a union bound over all $\binom{n}{3}$ triples, the probability of a triple in a closed arc of length $2\varepsilon$ is at most $\binom{n}{3} \cdot 16\varepsilon^2 \le \frac{8}{3} n^3 \varepsilon^2$.
- For any four distinct indices $a, b, c, d \in \{1, \dots, n\}$ grouped into an unordered pair $\{\{a, b\}, \{c, d\}\}$ of disjoint $2$-element subsets of $\{1, \dots, n\}$, independence of $(U_a, U_b)$ and $(U_c, U_d)$ gives probability $(2\varepsilon)^2 = 4\varepsilon^2$ that both pairs have circular distance $< \varepsilon$. There are $3\binom{n}{4} = \frac{n(n - 1)(n - 2)(n - 3)}{8} \le \frac{n^4}{8}$ such pairings (zero when $n < 4$), so a union bound over all of them contributes at most $3\binom{n}{4} \cdot 4\varepsilon^2 \le \frac{1}{2} n^4 \varepsilon^2$.

Summing both bounds gives the conditional inequality. Taking expectations over $N \sim \operatorname{Poisson}(\gamma)$ (which has finite moments of all orders) yields both $\mathbb{P}(\mathcal{C}(\varepsilon)) = O_{\lambda, \mu}(\varepsilon^2)$ and $\mathbb{E}[N^2\,\mathbf{1}_{\mathcal{C}(\varepsilon)}] \le \mathbb{E}[N^2(\frac{8}{3} N^3 + \frac{1}{2} N^4)]\varepsilon^2 = O_{\lambda, \mu}(\varepsilon^2)$. $\square$

*Proof of Theorem 3(2).* On the event $\{1 - \varepsilon < L_{\lambda, \mu} < 1\} \setminus \mathcal{C}(\varepsilon)$, since $L_{\lambda, \mu} \in (1 - \varepsilon, 1)$, some mark $u \in \Pi$ starts an excursion (in the chosen traversal direction) stopping at a distinct mark $v \in \Pi$ at arc length $1 - \delta \in (1 - \varepsilon, 1)$, so $u$ and $v$ lie at circular distance $\delta \in (0, \varepsilon)$. Because $\mathcal{C}(\varepsilon)$ does not hold and $\varepsilon < 1/4$, any two distinct unordered pairs of points of $\Pi$ each at circular distance $< \varepsilon$ would either be disjoint (contradicting $\mathcal{C}(\varepsilon)^c$) or share a point $w$ and hence lie in the closed arc $[w - \varepsilon, w + \varepsilon] \bmod 1$ of length $2\varepsilon$ (again contradicting $\mathcal{C}(\varepsilon)^c$). Thus $\{u, v\}$ is the unique unordered pair of distinct points of $\Pi$ at circular distance $< \varepsilon$, and the short open arc of length $\delta$ between $v$ and $u$ contains no points of $\Pi$. Therefore, writing $A$ for the complementary long open arc of length $1 - \delta$, we have $\Pi = \{u, v\} \cup (\Pi \cap A)$.

Partition $\{1 - \varepsilon < L_{\lambda, \mu} < 1\} \setminus \mathcal{C}(\varepsilon)$ into four disjoint events $E_1, E_2, E_3, E_4$ according to the original sign of $W_{\mathrm{P}} = |\Pi_+| - |\Pi_-|$ and the mark types of $(u, v)$. For each $i \in \{1, 2, 3, 4\}$, let $M_i(\varepsilon)$ denote the count of ordered pairs $(u, v)$ of distinct points of $\Pi$ satisfying the Case-$i$ condition below with short-arc length $\delta \in (0, \varepsilon)$. Because $\delta < \varepsilon < 1/4$, only one orientation of any close unordered pair has length $< \varepsilon$; thus on $\mathcal{C}(\varepsilon)^c$ we have $M_i(\varepsilon) = \mathbf{1}_{E_i}$ identically, while deterministically $0 \le M_i(\varepsilon) \le N(N - 1) \le N^2$. By Lemma 2.2,
$$
\bigl|\mathbb{P}(E_i \cap \mathcal{C}(\varepsilon)^c) - \mathbb{E}[M_i(\varepsilon)]\bigr| = \mathbb{E}\bigl[M_i(\varepsilon)\,\mathbf{1}_{\mathcal{C}(\varepsilon)}\bigr] \le \mathbb{E}\bigl[N^2\,\mathbf{1}_{\mathcal{C}(\varepsilon)}\bigr] = O_{\lambda, \mu}(\varepsilon^2),
$$
so each $\mathbb{P}(E_i \cap \mathcal{C}(\varepsilon)^c)$ equals the Mecke expectation $\mathbb{E}[M_i(\varepsilon)]$ up to $O(\varepsilon^2)$, while $\mathbb{P}(\{1 - \varepsilon < L_{\lambda, \mu} < 1\} \cap \mathcal{C}(\varepsilon)) \le \mathbb{P}(\mathcal{C}(\varepsilon)) = O(\varepsilon^2)$:
1. **$u \in \Pi_-$ and $v \in \Pi_+$ (clockwise distance $(u - v) \bmod 1 = \delta \in (0, \varepsilon)$):** Since $u$ starts at $-1$ and stops at $v = +1$ with running sum $0$, the $\pm 1$ marks inside $A$ must have equal counts $|\Pi_+ \cap A| = |\Pi_- \cap A| = k$ ($k \ge 0$) and their running sum on $A$ starting after $u$ must stay $\le 0$ (a negated Dyck path). Consequently $W_{\mathrm{P}} = 0$ (no reversal). Conversely, whenever $(u, v) \in \Pi_- \times \Pi_+$ with $(u - v) \bmod 1 = \delta \in (0, \varepsilon)$, no points of $\Pi$ lie in $(v, u)$, and $\Pi_\pm \cap A$ forms a balanced nonpositive bridge (probability $e^{-2\lambda(1-\delta)} \sum_{k=0}^\infty \frac{(\lambda(1-\delta))^{2k}}{(k!)^2} \frac{1}{k+1}$), under the right-continuous (inclusive jump) convention the global maximum level of the height function is attained precisely on the clockwise half-open arc $[v, u)$ (where no point of $\Pi$ lies strictly after $v$), so every $*$ mark in $A$ sits strictly below that level and stops at or before $v$ (arc length $< 1 - \delta$), and every $-1$ mark in $A$ starts from strictly below that level and stops strictly before $v$ (arc length $< 1 - \delta$); thus $L_{\lambda, \mu} = 1 - \delta \in (1 - \varepsilon, 1)$. By the Mecke formula for ordered pairs $(u, v) \in \Pi_- \times \Pi_+$ and Lemma 2.2, this case contributes
$$
\lambda^2 \int_0^\varepsilon e^{-\gamma\delta} \cdot e^{-2\lambda(1 - \delta)} \sum_{k=0}^\infty \frac{\bigl(\lambda(1 - \delta)\bigr)^{2k}}{k!\,(k + 1)!}\, d\delta + O(\varepsilon^2)
= \varepsilon\, \lambda e^{-2\lambda} I_1(2\lambda) + O(\varepsilon^2).
$$
2. **$u \in \Pi_*$ and $v \in \Pi_*$ ($(u - v) \bmod 1 = \delta \in (0, \varepsilon)$):** Since neither $u$ nor $v$ carries a $\pm 1$ mark, for $u$ to stop at $v$ at running sum $0$ and not earlier, the marks in $A$ must satisfy $S_A(1 - \delta) = 0$, $\max_A S_A = 0$, and $\Pi_* \cap A$ contains no point at level $0$ (hence $W_{\mathrm{P}} = 0$, no reversal). Conversely, on this event (outside $\mathcal{C}(\varepsilon)$), $u$ stops at $v$ (distance $1 - \delta$), $v$ stops at $u$ (distance $\delta < 1 - \delta$), every $-1$ mark in $A$ returns to its starting level strictly before $v$, and every $*$ mark in $A$ sits at level $\le -1$ and reaches one level higher (or another spike) strictly before $v$, so every $-1$ and $*$ mark in $A$ stops strictly before $v$ (distance $< 1 - \delta$), giving $L_{\lambda, \mu} = 1 - \delta$. By scaling time by $1 - \delta$, the probability of the bridge-and-no-level-$0$-spike event on $A$ is $q(\lambda(1 - \delta), \mu(1 - \delta)) = q(\lambda, \mu) + O(\delta)$ (since $q$ is continuously differentiable on $[0, \infty)^2$ by (2.3)). By the Mecke formula for ordered pairs $(u, v) \in \Pi_* \times \Pi_*$, this case contributes
$$
\mu^2 \int_0^\varepsilon e^{-\gamma\delta}\, q\bigl(\lambda(1 - \delta), \mu(1 - \delta)\bigr)\, d\delta + O(\varepsilon^2)
= \varepsilon\, \mu^2 q(\lambda, \mu) + O(\varepsilon^2) = \varepsilon\,\mu\,\mathbb{P}(L_{\lambda, \mu} = 1) + O(\varepsilon^2).
$$
3. **$W_{\mathrm{P}} \ge 0$, $u \in \Pi_*$, and $v \in \Pi_+$ ($(u - v) \bmod 1 = \delta \in (0, \varepsilon)$):** For $u$ to stop at $v \in \Pi_+$ (running sum $+1$) and not earlier, the marks in $A$ must form a balanced nonpositive bridge with no level-$0$ spike in $A$, which forces $W_{\mathrm{P}} = +1 > 0$ (consistent with no reversal). Conversely, on this event (outside $\mathcal{C}(\varepsilon)$), $W = 1 > 0$ rules out $L_{\lambda, \mu} = 1$, $u$ stops at $v$ (distance $1 - \delta$), and every $-1$ mark in $A$ (starting from height $\le 0$) and every $*$ mark in $A$ (sitting at height $\le -1$) stops strictly before $v$ (since $S_A(v-) = 0$), so every other excursion has length $< 1 - \delta$; hence $L_{\lambda, \mu} = 1 - \delta$. By the Mecke formula for $(u, v) \in \Pi_* \times \Pi_+$, this case contributes
$$
\lambda\mu \int_0^\varepsilon e^{-\gamma\delta}\, q\bigl(\lambda(1 - \delta), \mu(1 - \delta)\bigr)\, d\delta + O(\varepsilon^2)
= \varepsilon\,\lambda\mu\, q(\lambda, \mu) + O(\varepsilon^2) = \varepsilon\,\lambda\,\mathbb{P}(L_{\lambda, \mu} = 1) + O(\varepsilon^2).
$$
4. **$W_{\mathrm{P}} < 0$, so after reflection and negation a spike $u \in \Pi_*$ stops at a negated original $-1$ mark $v \in \Pi_-$:** By exact symmetry under reflecting $\mathbb{T}$ and swapping $\Pi_+$ with $\Pi_-$, this event is the mirror image of Case 3 (with $W_{\mathrm{P}} = -1$), disjoint from Cases 1–3, and contributes the identical value $\varepsilon\,\lambda\,\mathbb{P}(L_{\lambda, \mu} = 1) + O(\varepsilon^2)$.

No other case is possible: if $W_{\mathrm{P}} \ge 0$ and $u \in \Pi_-$, $u$ can only stop at $v \in \Pi_+$ (Case 1, forcing $W_{\mathrm{P}} = 0$); if $W_{\mathrm{P}} < 0$ and an original $+1$ mark stops at an original $-1$ mark after reflection, that would again force $W_{\mathrm{P}} = 0$, contradicting $W_{\mathrm{P}} < 0$. Summing the four disjoint contributions and dividing by $\varepsilon \downarrow 0$ yields
$$
\lim_{\varepsilon \downarrow 0} \frac{\mathbb{P}(1 - \varepsilon < L_{\lambda, \mu} < 1)}{\varepsilon} = \lambda e^{-2\lambda} I_1(2\lambda) + (2\lambda + \mu)\,\mathbb{P}(L_{\lambda, \mu} = 1). \quad \square
$$

### 2.4 Exact zero-winding boundary law (Proof of Theorem 3(3))
Fix $\mu \in [0, \infty)$ and $x \in (0, 1)$. For $\lambda = 0$, $\Pi_+ = \Pi_- = \emptyset$ almost surely. If $|\Pi_*| = 0$, then $L_{0, \mu} = 0 \le x$. Under the canonical i.i.d.-uniform conditional kernel given $|\Pi_*| = k \ge 1$ (for all $\mu \ge 0$, weighted by $\mathbb{P}(|\Pi_*| = k) = 0$ when $\mu = 0$), the points $U_1, \dots, U_k$ of $\Pi_*$ are i.i.d. uniform on $\mathbb{T}$, and $L_{0, \mu}$ is the maximum clockwise spacing between consecutive points (equal to $1$ when $k = 1$). For each $i \in \{1, \dots, k\}$, let $E_i$ be the event that the open clockwise arc $(U_i, U_i + x)$ contains no other point $U_r$ ($r \ne i$). Since $U_1, \dots, U_k$ are i.i.d. uniform (atomless) on $\mathbb{T}$, the tie event $\mathcal{N}_x := \{\exists\, i \ne r : (U_r - U_i) \bmod 1 \in \{0, x\}\}$ has probability $0$. Off $\mathcal{N}_x$, all $k$ points are distinct and no forward spacing equals $x$, so $E_i$ holds if and only if the forward spacing from $U_i$ is strictly greater than $x$; hence $\{L_{0, \mu} > x\} = \bigcup_{i=1}^k E_i$ almost surely (including $k = 1$, where $\mathcal{N}_x = \emptyset$, $E_1$ holds surely, and $L_{0, \mu} = 1 > x$).

Fix any nonempty subset $J \subseteq \{1, \dots, k\}$ of size $j \ge 1$. On $(\bigcap_{i \in J} E_i) \setminus \mathcal{N}_x$, the $j$ clockwise arcs $[U_i, U_i + x)$ ($i \in J$) are pairwise disjoint on $\mathbb{T}$ and every consecutive clockwise gap between points of $J$ is strictly greater than $x$. Thus $\mathbb{P}(\bigcap_{i \in J} E_i) = 0$ whenever $j x \ge 1$ (since $x < 1$, $j = 1$ has $jx < 1$, while for $j \ge 2$ the boundary $jx = 1$ lies in $\mathcal{N}_x$ and has probability $0$). When $j x < 1$, fix $U_{i_0} = 0$ by rotation invariance for one $i_0 \in J$:
- For $j = 1$, there are no remaining points of $J$, so the single arc $[0, x)$ is trivially valid with probability $1 = (1 - x)^0$. For $j \ge 2$, the remaining $j - 1$ points of $J$ are i.i.d. uniform on $(0, 1)$. In each of the $(j - 1)!$ cyclic orders $0 < y_1 < \dots < y_{j - 1} < 1$, the first $j - 1$ clockwise gaps $g_1 = y_1$ and $g_r = y_r - y_{r - 1}$ ($2 \le r \le j - 1$) determine the last gap $g_j = 1 - \sum_{r=1}^{j - 1} g_r$. The affine change of coordinates $(y_1, \dots, y_{j - 1}) \mapsto (s_1, \dots, s_{j - 1}) := (g_1 - x, \dots, g_{j - 1} - x)$ has lower-triangular Jacobian matrix with $1$'s on the diagonal (Jacobian determinant $1$) and maps $\{g_1 > x, \dots, g_j > x\}$ onto the projected simplex $\{(s_1, \dots, s_{j - 1}) \in \mathbb{R}_{>0}^{j - 1} : \sum_{r=1}^{j - 1} s_r < 1 - jx\}$, whose $(j - 1)$-dimensional Lebesgue volume in $\mathbb{R}^{j - 1}$ is $(1 - jx)^{j - 1}/(j - 1)!$. Summing over all $(j - 1)!$ orders gives probability $(1 - jx)^{j - 1}$ that the $j$ arcs $[U_i, U_i + x)$ are pairwise disjoint (and all gaps exceed $x$).
- Conditioned on these $j$ disjoint arcs, each of the remaining $k - j$ points $U_r$ ($r \notin J$) independently avoids their union (which has total length $jx$) with probability $1 - jx$.

Hence $\mathbb{P}(\bigcap_{i \in J} E_i) = (1 - jx)^{j - 1}(1 - jx)^{k - j} = (1 - jx)^{k - 1}$ for $1 \le j < 1/x$. Inclusion-exclusion yields
$$
\mathbb{P}(L_{0, \mu} \le x \mid |\Pi_*| = k) = 1 + \sum_{\substack{1 \le j < 1/x \\ j \le k}} (-1)^j \binom{k}{j} (1 - jx)^{k - 1} \qquad (k \ge 1).
$$
Averaging over $|\Pi_*| \sim \operatorname{Poisson}(\mu)$ (with $\mathbb{P}(L_{0, \mu} \le x \mid |\Pi_*| = 0) = 1$) gives
$$
\begin{aligned}
\mathbb{P}(L_{0, \mu} \le x)
&= e^{-\mu} + \sum_{k=1}^\infty e^{-\mu}\frac{\mu^k}{k!} \left(1 + \sum_{\substack{1 \le j < 1/x \\ j \le k}} (-1)^j \binom{k}{j} (1 - jx)^{k - 1}\right) \\
&= 1 + \sum_{1 \le j < 1/x} (-1)^j \frac{\mu^j (1 - jx)^{j - 1}}{j!} e^{-\mu} \sum_{k=j}^\infty \frac{\bigl(\mu(1 - jx)\bigr)^{k - j}}{(k - j)!} \\
&= 1 + \sum_{1 \le j < 1/x} (-1)^j \frac{\mu^j (1 - jx)^{j - 1}}{j!} e^{-\mu j x}.
\end{aligned}
$$
When $x \in [1/2, 1)$, the only integer $j$ satisfying $1 \le j < 1/x$ is $j = 1$, giving $\mathbb{P}(L_{0, \mu} > x) = \mu e^{-\mu x}$. This proves Theorem 3(3). $\square$

---

## 3. Martingale FCLT and Continuity of the Periodic Gap Functional

### 3.1 Martingale functional central limit theorem when $\lambda_n \to \infty$
Suppose $(p^{(n)})_{n \ge 3}$ satisfies $\lambda_n = n p_{n,0} p_{n,1} p_{n,2} \to \infty$. Choose $N_0 \ge 3$ so that $\lambda_n > 0$ (hence $p_{n,0}, p_{n,1}, p_{n,2} > 0$) for all $n \ge N_0$, and work throughout this subsection with $n \ge N_0$, suppressing the subscript $n$ on $p_0, p_1, p_2$.

Let $X_0, \dots, X_{n-1}, X_n^*$ be i.i.d. with law $(p_0, p_1, p_2)$, and define the filtration $\mathcal{F}_k = \sigma(X_0, \dots, X_k)$ ($0 \le k \le n - 1$) and $\mathcal{F}_n = \sigma(X_0, \dots, X_{n-1}, X_n^*)$. For $a, b \in \{0, 1, 2\}$, let $\delta(a, b) \in \{-1, 0, 1\}$ represent $b - a \pmod{3}$, and define $g(a) := \mathbb{E}[\delta(a, X_1)]$, so
$$
g(0) = p_1 - p_2, \qquad g(1) = p_2 - p_0, \qquad g(2) = p_0 - p_1,
$$
satisfying $|g(a)| \le 1$ and $\mathbb{E}[g(X_1)] = 0$. Setting $X_k^{\mathrm{ind}} := X_k$ for $k \le n - 1$ and $X_n^{\mathrm{ind}} := X_n^*$, define
$$
\xi_i := \delta(X_i, X_{i+1}^{\mathrm{ind}}) + g(X_{i+1}^{\mathrm{ind}}) - g(X_i) \qquad (0 \le i \le n - 1).
$$

**Lemma 3.1.** *The sequence $(\xi_i)_{0 \le i \le n - 1}$ is a martingale difference sequence with respect to $(\mathcal{F}_i)_{0 \le i \le n}$ satisfying:*
1. *For every $(a, b) \in \{0, 1, 2\}^2$, $\delta(a, b) + g(b) - g(a)$ equals $0$ if $a = b$, and equals $3\,\delta(a, b)\, p_c$ if $a \ne b$ where $\{c\} = \{0, 1, 2\} \setminus \{a, b\}$. In particular $|\xi_i| \le 3$ deterministically.*
2. *The conditional variance is $\mathbb{E}[\xi_i^2 \mid \mathcal{F}_i] = V(X_i)$, where for $\{a, b, c\} = \{0, 1, 2\}$,*
$$
V(a) = 9\, p_b p_c (1 - p_a), \qquad \mathbb{E}[V(X_i)] = 18\, p_0 p_1 p_2, \qquad \mathbb{E}[V(X_i)^2] \le 27\, p_0 p_1 p_2.
$$

*Proof.* Independence of $X_{i+1}^{\mathrm{ind}}$ from $\mathcal{F}_i$ gives $\mathbb{E}[\xi_i \mid \mathcal{F}_i] = g(X_i) + \mathbb{E}[g(X_{i+1}^{\mathrm{ind}})] - g(X_i) = 0$. For (1), $\delta(a, a) + g(a) - g(a) = 0$, while for $(a, b) = (0, 1)$,
$$
\delta(0, 1) + g(1) - g(0) = 1 + (p_2 - p_0) - (p_1 - p_2) = (p_0 + p_1 + p_2) + 2p_2 - p_0 - p_1 = 3p_2;
$$
cyclic symmetry and antisymmetry $\delta(b, a) = -\delta(a, b)$ cover all pairs, giving $|\xi_i| \le 3$. For (2), given $X_i = a$ with $\{a, b, c\} = \{0, 1, 2\}$, $V(a) = p_b(3p_c)^2 + p_c(3p_b)^2 = 9p_b p_c(1 - p_a)$, so $\mathbb{E}[V(X_i)] = 9p_0 p_1 p_2 \sum_{a=0}^2 (1 - p_a) = 18 p_0 p_1 p_2$. Finally,
$$
\mathbb{E}[V(X_i)^2] = 81 p_0 p_1 p_2 \sum_{a=0}^2 p_b p_c (1 - p_a)^2 \le 81 p_0 p_1 p_2 (p_0 p_1 + p_1 p_2 + p_2 p_0) \le 27 p_0 p_1 p_2,
$$
using $3(p_0 p_1 + p_1 p_2 + p_2 p_0) \le (p_0 + p_1 + p_2)^2 = 1$. $\square$

For $n \ge N_0$, set $s_n := \sqrt{18 \lambda_n} > 0$, let $h(0) = 0$ and $h(k) = \sum_{i=0}^{k-1} d_{i \bmod n}(X)$ be the unreflected height lift of $X$, and let $H_n \in C_0([0, 1]) := \{f \in C([0, 1]) : f(0) = 0\}$ be the continuous piecewise-linear interpolation of $k/n \mapsto h(k)/s_n$ ($0 \le k \le n$).

**Proposition 3.2.** *If $\lambda_n = n p_{n,0} p_{n,1} p_{n,2} \to \infty$, then $H_n \Longrightarrow B$ in $(C_0([0, 1]), \|\cdot\|_\infty)$, where $B$ is standard Brownian motion on $[0, 1]$.*

*Proof.* Let $M_n \in C_0([0, 1])$ be the piecewise-linear interpolation of $k/n \mapsto s_n^{-1}\sum_{i=0}^{k-1} \xi_i$. Telescoping gives $|h(k) - \sum_{i=0}^{k-1} \xi_i| = |g(X_0) - g(X_k)| \le 2$ for $0 \le k \le n - 1$, and $|h(n) - \sum_{i=0}^{n-1} \xi_i| = |\delta(X_{n-1}, X_0) - \delta(X_{n-1}, X_n^*) + g(X_0) - g(X_n^*)| \le 4$, so $\|H_n - M_n\|_\infty \le 4/s_n \to 0$ deterministically.

Consider the martingale difference array $\zeta_{n, i} := \xi_i / s_n$ ($0 \le i \le n - 1$). By Lemma 3.1(1), $|\zeta_{n, i}| \le 3/s_n \to 0$ deterministically, so the conditional Lindeberg condition $\sum_{i=0}^{n-1} \mathbb{E}[\zeta_{n,i}^2 \mathbf{1}_{\{|\zeta_{n,i}| > \varepsilon\}} \mid \mathcal{F}_i] \xrightarrow{p} 0$ holds (indeed the sum vanishes identically for $s_n > 3/\varepsilon$). By Lemma 3.1(2) and independence of $X_0, \dots, X_{n-1}$, for every $t \in [0, 1]$ the predictable quadratic variation $A_n(t) := \sum_{i=0}^{\lfloor nt \rfloor - 1} \mathbb{E}[\zeta_{n, i}^2 \mid \mathcal{F}_i] = \frac{1}{18\lambda_n}\sum_{i=0}^{\lfloor nt \rfloor - 1} V(X_i)$ has mean $\lfloor nt \rfloor / n \to t$ and variance
$$
\operatorname{Var}\bigl(A_n(t)\bigr) \le \frac{n\,\mathbb{E}[V(X_0)^2]}{(18\lambda_n)^2} \le \frac{27 n p_0 p_1 p_2}{324 \lambda_n^2} = \frac{1}{12 \lambda_n} \longrightarrow 0,
$$
so $A_n(t) \xrightarrow{p} t$. By the Martingale Functional Central Limit Theorem (Brown 1971, Theorem 3; Billingsley, *Convergence of Probability Measures*, Theorem 18.2), $M_n \Longrightarrow B$ in $(C_0([0, 1]), \|\cdot\|_\infty)$, and hence $H_n \Longrightarrow B$. $\square$

### 3.2 Continuity of the periodic gap and flat-interval functionals
For *every* $f \in C_0([0, 1])$ (regardless of the sign of $f(1)$), define its quasi-periodic extension $\bar{f} : \mathbb{R} \to \mathbb{R}$ by
$$
\bar{f}(t) := f(t - \lfloor t \rfloor) + \lfloor t \rfloor f(1) \qquad (t \in \mathbb{R}),
$$
and its reflection $\mathcal{T}(f) \in C_0([0, 1])$ by $\mathcal{T}(f)(t) = f(t)$ if $f(1) \ge 0$ and $\mathcal{T}(f)(t) = f(1 - t) - f(1)$ if $f(1) < 0$. Note that $\mathcal{T}(f)(1) = |f(1)| \ge 0$.

For any $f \in C_0([0, 1])$ with $f(1) > 0$, the running maximum $R_f(t) := \sup_{s \le t} \bar{f}(s) = \max_{t - 1 \le s \le t} \bar{f}(s)$ is continuous, nondecreasing, and satisfies $R_f(t + 1) = R_f(t) + f(1)$. The contact set $\mathcal{R}(f) := \{t \in \mathbb{R} : \bar{f}(t) = R_f(t)\}$ is closed, $1$-periodic, and nonempty (it contains any global maximizer of the $1$-periodic function $t \mapsto \bar{f}(t) - f(1) t$). Define two functionals $\Phi, L_{\mathrm{flat}} : C_0([0, 1]) \to [0, 1]$ by setting $\Phi(f) = L_{\mathrm{flat}}(f) = 0$ if $f(1) \le 0$, and for $f(1) > 0$:
$$
\Phi(f) := \sup\bigl\{b - a : (a, b) \text{ is a connected component of } \mathbb{R} \setminus \mathcal{R}(f)\bigr\} \quad (\sup \emptyset = 0),
$$
$$
L_{\mathrm{flat}}(f) := \sup\bigl\{b - a : a \le b,\; R_f(a) = R_f(b)\bigr\}.
$$
Clearly $0 \le \Phi(f) \le L_{\mathrm{flat}}(f) \le 1$ whenever $f(1) > 0$ (since $R_f$ is constant on every connected component of $\mathbb{R} \setminus \mathcal{R}(f)$, and $R_f(a + 1) = R_f(a) + f(1) > R_f(a)$).

**Lemma 3.3 (Discrete-to-continuous exact agreement).** *Let $n \ge 1$ and $h : \mathbb{Z} \to \mathbb{Z}$ satisfy $h(i + 1) - h(i) \in \{-1, 0, 1\}$ and $h(i + n) = h(i) + W$ with $W > 0$. For any scale $s > 0$, let $f \in C_0([0, 1])$ be the piecewise-linear interpolation of $k/n \mapsto (h(k) - h(0))/s$ ($0 \le k \le n$). Then $\Phi(f) = D(h)/n$ and $|\Phi(f) - G(h)/n| \le 1/n$.*

*Proof.* Without loss of generality $h(0) = 0$ and $s = 1$. Since $\bar{f}$ is affine on each $[k/n, (k+1)/n]$, its maximum over $(-\infty, k/n]$ equals $\max_{j \le k} h(j) = R(k)$, so $k/n \in \mathcal{R}(f) \iff k \in \mathcal{R}(h)$. If $k, k + 1 \in \mathcal{R}(h)$, then $h(k + 1) \in \{h(k), h(k) + 1\}$, so $\bar{f}$ is nondecreasing on $[k/n, (k + 1)/n]$ and $[k/n, (k + 1)/n] \subseteq \mathcal{R}(f)$. If $a < b$ are consecutive in $\mathcal{R}(h)$ with $b - a \ge 2$, then $h(j) \le h(a) - 1$ for $a < j < b$ and $h(b) = h(a)$, so by linearity $\bar{f}(t) < h(a) = R_f(t)$ for all $t \in (a/n, b/n)$, making $(a/n, b/n)$ a connected component of $\mathbb{R} \setminus \mathcal{R}(f)$. Taking the supremum gives $\Phi(f) = D(h)/n$ (both $0$ if $G(h) = 1$, both $G(h)/n$ if $G(h) \ge 2$). $\square$

**Lemma 3.4 (Simultaneous continuity of $\Phi$ and $L_{\mathrm{flat}}$).** *Let $f \in C_0([0, 1])$ satisfy (i) $f(1) > 0$, and (ii) no two distinct local maxima of $\bar{f}$ on $\mathbb{R}$ share the same value. Then $\Phi(f) = L_{\mathrm{flat}}(f)$, and both $\Phi$ and $L_{\mathrm{flat}}$ are continuous at $f$ in $(C_0([0, 1]), \|\cdot\|_\infty)$.*

*Proof.* Let $f_n \to f$ uniformly on $[0, 1]$. For all sufficiently large $n$, $f_n(1) > 0$, $\bar{f}_n \to \bar{f}$ uniformly on every compact interval, and $R_{f_n}(t) = \max_{t-1 \le s \le t} \bar{f}_n(s) \to R_f(t)$ uniformly on every compact interval.

*Lower semicontinuity of $\Phi$ ($\liminf \Phi(f_n) \ge \Phi(f)$).* If $\Phi(f) = 0$ this is trivial. Otherwise let $(a, b)$ be any connected component of $\mathbb{R} \setminus \mathcal{R}(f)$ and fix $\eta \in (0, (b - a)/2)$. On the compact interval $[a + \eta, b - \eta]$, $R_f(t) - \bar{f}(t) > 0$, so $m_\eta := \min_{t \in [a + \eta, b - \eta]} (R_f(t) - \bar{f}(t)) > 0$. By uniform convergence on $[a, b]$, for all large $n$ we have $R_{f_n}(t) - \bar{f}_n(t) \ge m_\eta / 2 > 0$ on $[a + \eta, b - \eta]$, so $[a + \eta, b - \eta] \subseteq \mathbb{R} \setminus \mathcal{R}(f_n)$ and $\Phi(f_n) \ge b - a - 2\eta$. Letting $n \to \infty$, $\eta \downarrow 0$, and taking the supremum over $(a, b)$ gives $\liminf \Phi(f_n) \ge \Phi(f)$.

*Upper semicontinuity of $L_{\mathrm{flat}}$ ($\limsup L_{\mathrm{flat}}(f_n) \le \Phi(f)$).* Set $L := \limsup_{n \to \infty} L_{\mathrm{flat}}(f_n)$. If $L = 0$ there is nothing to prove. Otherwise pass to a subsequence with $L_{\mathrm{flat}}(f_n) \to L > 0$, and for each $n$ pick $a_n \in [0, 1]$ and $b_n \in [a_n, a_n + 1]$ (using $1$-periodicity) with $R_{f_n}(a_n) = R_{f_n}(b_n)$ and $b_n - a_n \to L$. Passing to a further subsequence, $a_n \to a \in [0, 1]$ and $b_n \to b = a + L \in [0, 2]$. Uniform convergence $R_{f_n} \to R_f$ on $[0, 2]$ yields $R_f(a) = R_f(b) =: M$. Since $f(1) > 0$, $\bar{f}(s) \to -\infty$ as $s \to -\infty$, so $M = \sup_{s \le a} \bar{f}(s)$ is attained at some $s_0 \le a$, while $\bar{f}(s) \le R_f(b) = M$ for all $s \le b$. If any $c \in (a, b)$ belonged to $\mathcal{R}(f)$, then $\bar{f}(c) = R_f(c) = M = \bar{f}(s_0)$, making $s_0 < c$ two distinct local maxima of $\bar{f}$ in $(-\infty, b)$ with equal value $M$, contradicting (ii). Hence $(a, b) \cap \mathcal{R}(f) = \emptyset$, so $(a, b)$ lies in a single connected component of $\mathbb{R} \setminus \mathcal{R}(f)$, giving $L = b - a \le \Phi(f)$.

Combining $\Phi(f) \le \liminf \Phi(f_n) \le \limsup \Phi(f_n) \le \limsup L_{\mathrm{flat}}(f_n) \le \Phi(f)$ (and taking $f_n \equiv f$) proves $\Phi(f) = L_{\mathrm{flat}}(f)$ and continuity of both $\Phi$ and $L_{\mathrm{flat}}$ at $f$. $\square$

**Lemma 3.5 (Brownian regularity).** *For standard Brownian motion $B$ on $[0, 1]$, almost surely $B(1) \ne 0$ and no two distinct local maxima of $\bar{B}$ on $\mathbb{R}$ take the same value. Consequently, both $\Phi \circ \mathcal{T}$ and $L_{\mathrm{flat}} \circ \mathcal{T}$ are continuous at $B$ almost surely, and $\Phi(\mathcal{T}(B)) = L_{\mathrm{flat}}(\mathcal{T}(B))$ almost surely.*

*Proof.* Clearly $\mathbb{P}(B(1) = 0) = 0$. For every integer $m \ge 1$, the reflection principle gives $\max_{0 \le t \le 1/m} B(t) \stackrel{d}{=} |B(1/m)| > 0$ a.s.; intersecting over $m \ge 1$ shows $\sup_{0 < t < \delta} B(t) > 0$ for all $\delta \in (0, 1]$ a.s. (and hence $\sup_{0 < t < \delta} \bar{B}(t) > 0$ for all $\delta > 0$ a.s.), so by $1$-periodicity of the increments of $\bar{B}$ no integer $k \in \mathbb{Z}$ is a local maximum of $\bar{B}$.

If $u_1 < u_2$ are distinct local maxima of $\bar{B}$ outside $\mathbb{Z}$ with $\bar{B}(u_1) = \bar{B}(u_2)$, write $u_i = k_i + s_i$ with $k_i \in \mathbb{Z}$ and $s_i \in (0, 1)$. If $s_1 = s_2$, then $k_1 \ne k_2$ and $(k_2 - k_1) B(1) = 0$, probability $0$. If $s_1 \ne s_2$, relabeling so $0 < s_1 < s_2 < 1$ and putting $k = k_2 - k_1 \in \mathbb{Z}$, there exist rationals $0 < a < s_1 < b < c < s_2 < d < 1$ with
$$
M_{[a, b]} := \max_{t \in [a, b]} B(t) = B(s_1) = B(s_2) + k B(1) = \max_{t \in [c, d]} B(t) + k B(1) =: M_{[c, d]} + k B(1).
$$
For each fixed rational tuple $0 < a < b < c < d < 1$ and $k \in \mathbb{Z}$:
- If $k \ne 0$, the Gaussian increment $B(1) - B(d) \sim \mathcal{N}(0, 1 - d)$ is independent of $\sigma(B(t) : 0 \le t \le d)$, which contains $M_{[a, b]}, M_{[c, d]}, B(d)$, so $\mathbb{P}(M_{[a, b]} = M_{[c, d]} + k B(1)) = 0$.
- If $k = 0$, writing $M_{[c, d]} - M_{[a, b]} = (M_{[c, d]} - B(c)) + (B(c) - B(b)) - (M_{[a, b]} - B(b))$, the Gaussian increment $B(c) - B(b) \sim \mathcal{N}(0, c - b)$ is independent of $(M_{[a, b]} - B(b), M_{[c, d]} - B(c))$, so $\mathbb{P}(M_{[a, b]} = M_{[c, d]}) = 0$.

Taking the countable union over $(a, b, c, d, k)$ shows all local maxima of $\bar{B}$ have distinct values almost surely. Since $\mathcal{T}$ is continuous on $\{f : f(1) \ne 0\}$ and $(B(1 - t) - B(1))_{t \in [0, 1]} \stackrel{d}{=} B$, $\mathcal{T}(B)$ satisfies the hypotheses of Lemma 3.4 almost surely, completing the proof. $\square$

**Corollary 3.6.** *Whenever $\lambda_n = n p_{n,0} p_{n,1} p_{n,2} \to \infty$, we have $Y_n \Longrightarrow \Phi(\mathcal{T}(B))$.*

*Proof.* For $n \ge N_0$ (where $\lambda_n > 0$), on $\{W(X) \ne 0\}$ the reflected path $\mathcal{T}(H_n)$ is the piecewise-linear interpolation of the reflected height function $h$ of $\tilde{x}$ scaled by $s_n$, so Theorem 1 and Lemma 3.3 give $|Y_n - \Phi(\mathcal{T}(H_n))| \le 2/n$. By Proposition 3.2, $H_n(1) \Longrightarrow B(1)$, whence $\mathbb{P}(W(X) = 0) = \mathbb{P}(H_n(1) = 0) \to 0$. Thus $Y_n - \Phi(\mathcal{T}(H_n)) \xrightarrow{p} 0$, and the Continuous Mapping Theorem (via Proposition 3.2 and Lemma 3.5) gives $Y_n \Longrightarrow \Phi(\mathcal{T}(B))$. $\square$

---

## 4. Identification of $\Phi(\mathcal{T}(B)) \stackrel{d}{=} L_\infty$ (Proof of Theorem 3(4))

### 4.1 Auxiliary symmetric lazy walk and indexed cyclic cutting
For each integer $n \ge 1$, let $\eta = (\eta_0, \dots, \eta_{n-1})$ be uniformly distributed on $\{-1, 0, +1\}^n$. Define $h_\eta : \mathbb{Z} \to \mathbb{Z}$ for *every* $\eta \in \{-1, 0, +1\}^n$ by $h_\eta(0) = 0$ and $h_\eta(i + 1) - h_\eta(i) = \eta_{i \bmod n}$, with total displacement $W(\eta) = h_\eta(n) = \sum_{i=0}^{n-1} \eta_i$. By symmetry $\mathbb{P}(W(\eta) > 0) = \mathbb{P}(W(\eta) < 0)$, and by the central limit theorem $W(\eta)/\sqrt{2n/3} \Longrightarrow \mathcal{N}(0, 1)$, so $\mathbb{P}(W(\eta) = 0) \to 0$ and $\mathbb{P}(W(\eta) \ge 0) \to 1/2$.

Let $S_n \in C_0([0, 1])$ be the piecewise-linear interpolation of $k/n \mapsto h_\eta(k)/\sqrt{2n/3}$ ($0 \le k \le n$). On $\{W(\eta) \ge 0\}$, define the weak-record set $\mathcal{R}(\eta) = \{m \in \mathbb{Z} : h_\eta(m) = \max_{j \le m} h_\eta(j)\}$ and the rescaled maximum gap $\Lambda_n := G(h_\eta)/n$. By Donsker's invariance principle, $S_n \Longrightarrow B$ in $(C_0([0, 1]), \|\cdot\|_\infty)$. For any bounded continuous $\psi : \mathbb{R} \to \mathbb{R}$, $f \mapsto \psi(\Phi(f))\mathbf{1}_{\{f(1) > 0\}}$ is continuous at $B$-almost every path by Lemma 3.5. By Lemma 3.3, $|\Lambda_n - \Phi(S_n)| \le 1/n$ on $\{W(\eta) > 0\}$, and $\mathbb{P}(W(\eta) = 0) \to 0$, so
$$
\mathbb{E}[\psi(\Lambda_n) \mid W(\eta) \ge 0] = \frac{\mathbb{E}[\psi(\Phi(S_n))\mathbf{1}_{\{S_n(1) > 0\}}] + o(1)}{\mathbb{P}(W(\eta) \ge 0)} \longrightarrow \frac{\mathbb{E}[\psi(\Phi(B))\mathbf{1}_{\{B(1) > 0\}}]}{1/2} = \mathbb{E}[\psi(\Phi(\mathcal{T}(B)))]. \tag{4.1}
$$

Let $\mathcal{G}$ be the set of *primitive gap words* over $\{-1, 0, +1\}$, consisting of the length-$1$ words $(0)$ and $(+1)$, together with all words $u = (u_0, \dots, u_{\ell - 1})$ of length $\ell \ge 2$ whose nonempty proper prefixes all have strictly negative sum ($\sum_{r=0}^{j-1} u_r < 0$ for $1 \le j \le \ell - 1$) and whose total sum is $0$ (equivalently, $u = (-1, v, +1)$ where $-v$ is a Motzkin path of length $\ell - 2$).

**Lemma 4.1.** *For every $n \ge 1$, laying $(u_1, \dots, u_k) \in \mathcal{G}^k$ (with $|u_1| + \dots + |u_k| = n$) cyclically around $\mathbb{Z}/n\mathbb{Z}$ starting at a root $r \in \{0, \dots, n - 1\}$ produces an indexed word $\eta \in \{-1, 0, +1\}^n$ with $W(\eta) \ge 0$ whose weak-record set $\mathcal{R}(\eta) \cap \{0, \dots, n - 1\}$ consists precisely of the $k$ block starting positions. Conversely, every $\eta$ with $W(\eta) \ge 0$ and $k = |\mathcal{R}(\eta) \cap \{0, \dots, n - 1\}| \ge 1$ arises from exactly $k$ rooted tuples $(r, u_1, \dots, u_k)$.*

*Proof.* Given $(r, u_1, \dots, u_k)$, let $a_0 < a_1 < \dots < a_k = a_0 + n$ be the $n$-periodically lifted block starts. Each $u_j$ has nonnegative total sum, so $W(\eta) \ge 0$ and $h_\eta(a_i) \le h_\eta(a_j)$ for $i \le j$. Every nonempty proper prefix of $u_j$ has strictly negative sum (when $|u_j| \ge 2$), so every $m \in (a_i, a_{i+1})$ satisfies $h_\eta(m) < h_\eta(a_i)$. Hence for every $m \le a_j$, $h_\eta(m) \le h_\eta(a_j)$ (giving $a_j \in \mathcal{R}(\eta)$), while for $m \in (a_j, a_{j+1})$, $h_\eta(m) < h_\eta(a_j) \le R_\eta(m)$ (giving $m \notin \mathcal{R}(\eta)$). Conversely, cutting any $\eta$ with $W(\eta) \ge 0$ at its $k$ weak records in $\{0, \dots, n - 1\}$ yields $k$ primitive gap words (as verified in Section 1.2), and each of the $k$ weak records serves as a unique root $r$. $\square$

### 4.2 Generating functions, exact asymptotics, and size-biased convergence
Put $r_\ell := |\mathcal{G}_\ell| \cdot 3^{-\ell}$ ($\ell \ge 1$) and $R(z) := \sum_{\ell \ge 1} r_\ell z^\ell$. The weighted Motzkin series $M(z) = \sum_{m \ge 0} M_m (z/3)^m$ satisfies $M(z) = 1 + \frac{z}{3}M(z) + \frac{z^2}{9} M(z)^2$. Setting $A(z) = (z/3)M(z)$ gives $A(z) = \frac{z}{3}(1 + A(z) + A(z)^2)$ with $A(0) = 0$, and $R(z) = \frac{z(2 + A(z))}{3}$. Solving the quadratic on $|z| < 1$ (with principal square roots and removable singularity at $z = 0$, where $A(0) = R(0) = 0$) yields
$$
R(z) = \frac{1 + z}{2} - \frac{1}{2}(1 + z/3)^{1/2}(1 - z)^{1/2} \qquad (|z| < 1). \tag{4.2}
$$
For $0 < |z| < 1$, rationalizing $1 - R(z) = \frac{1}{2}(1 - z)^{1/2}\bigl((1 - z)^{1/2} + (1 + z/3)^{1/2}\bigr)$ via $(1 + z/3) - (1 - z) = 4z/3$ gives
$$
z\bigl(1 - R(z)\bigr)^{-1} = \frac{3}{2}\left(\frac{(1 + z/3)^{1/2}}{(1 - z)^{1/2}} - 1\right) \qquad (|z| < 1), \tag{4.3}
$$
which extends holomorphically to $z = 0$ (both sides vanish at $z = 0$ with derivative $1 = (1 - R(0))^{-1}$).

**Lemma 4.2.** *Set $c_M^{(m)} := [z^M](1 - R(z))^{-m}$ for integers $m \ge 1$ and $M \ge 0$. Then:*
1. *If $F(z) = \sum_{j=0}^\infty b_j z^j$ is analytic on $|z| < \rho$ for some $\rho > 1$ and $\alpha \in \mathbb{R} \setminus \{0, -1, -2, \dots\}$, then $[z^N](F(z)(1 - z)^{-\alpha}) = \frac{F(1)}{\Gamma(\alpha)} N^{\alpha - 1} + O(N^{\alpha - 2})$ as $N \to \infty$.*
2. *As $\ell \to \infty$, $r_\ell = \frac{1}{2\sqrt{3\pi}} \ell^{-3/2} + O(\ell^{-5/2})$.*
3. *For every fixed integer $m \ge 1$, as $M \to \infty$, $c_M^{(m)} = \frac{3^{m/2}}{\Gamma(m/2)} M^{m/2 - 1} + O_m(M^{m/2 - 3/2})$.*

*Proof.* (1) Choose $r \in (1, \rho)$ so $|b_j| \le C r^{-j}$. For $a_K := [z^K](1 - z)^{-\alpha} = \frac{\Gamma(K + \alpha)}{\Gamma(\alpha)\Gamma(K + 1)}$, Stirling's formula gives $a_K = \frac{K^{\alpha - 1}}{\Gamma(\alpha)}(1 + O(K^{-1}))$ for $K \ge 1$, $|a_K| \le C_1 (K + 1)^{\alpha - 1}$ for all $K \ge 0$, and $|a_{N - j} - \frac{N^{\alpha - 1}}{\Gamma(\alpha)}| \le C_2 (j + 1) N^{\alpha - 2}$ for $0 \le j \le K_0 := \lfloor N/2 \rfloor$. Splitting $\sum_{j=0}^N b_j a_{N - j}$ at $K_0$: the tail $j > K_0$ is $O(N^{|\alpha| + 1} r^{-N/2}) = O(N^{\alpha - 2})$, while the head $j \le K_0$ equals $(\sum_{j=0}^{K_0} b_j)\frac{N^{\alpha - 1}}{\Gamma(\alpha)} + O(N^{\alpha - 2} \sum_{j=0}^\infty (j + 1) r^{-j}) = \frac{F(1)}{\Gamma(\alpha)} N^{\alpha - 1} + O(N^{\alpha - 2})$.

(2) Apply (1) to (4.2) with $F(z) = -\frac{1}{2}(1 + z/3)^{1/2}$ ($\rho = 3$, $F(1) = -1/\sqrt{3}$) and $\alpha = -1/2$ ($\Gamma(-1/2) = -2\sqrt{\pi}$).

(3) Raise (4.3) to the $m$-th power and extract $[z^{M + m}]$:
$$
c_M^{(m)} = [z^{M+m}] \left(\frac{3}{2}\right)^m \sum_{r=0}^m \binom{m}{r} (-1)^{m-r} (1 + z/3)^{r/2} (1 - z)^{-r/2}.
$$
The $r = 0$ term vanishes since $M + m \ge 1$. By (1) with $\rho = 3$, each $1 \le r \le m - 1$ contributes $O_m(M^{r/2 - 1}) = O_m(M^{m/2 - 3/2})$, while $r = m$ has $F(1) = (4/3)^{m/2} = 2^m 3^{-m/2}$, contributing $\frac{3^{m/2}}{\Gamma(m/2)} (M + m)^{m/2 - 1} + O_m(M^{m/2 - 2}) = \frac{3^{m/2}}{\Gamma(m/2)} M^{m/2 - 1} + O_m(M^{m/2 - 3/2})$. $\square$

Conditioned on $W(\eta) \ge 0$, form a *size-biased permutation without replacement* $(G_1^*, G_2^*, \dots)$ of the weak-record gap lengths of $\eta$ (sequentially picking an unchosen gap with probability proportional to its length, padding with $0$ once all gaps are exhausted). For any $m \ge 1$ and positive integers $\ell_1, \dots, \ell_m$ with $S_m := \ell_1 + \dots + \ell_m \le n$ (and $S_j = \ell_1 + \dots + \ell_j$, $S_0 = 0$), rooting at the starting position $r \in \{0, \dots, n - 1\}$ of the first chosen gap $g_1$ via Lemma 4.1 puts pairs $(\eta, (g_1, \dots, g_m))$ of words with $W(\eta) \ge 0$ and ordered distinct weak-record gaps of lengths $(\ell_1, \dots, \ell_m)$ in exact bijection with: $r$ ($n$ choices), the $m$ marked blocks (weight $\prod_{j=1}^m r_{\ell_j}$), $(m - 1)!$ cyclic relative orders of $(g_2, \dots, g_m)$, and $m$ linear sequences of unmarked blocks of total length $n - S_m$ (weight $c_{n - S_m}^{(m)}$). Multiplying by $\prod_{j=1}^m \frac{\ell_j}{n - S_{j-1}}$ cancels the factor $n$ and yields
$$
\mathbb{P}\bigl(G_1^* = \ell_1, \dots, G_m^* = \ell_m \text{ and } W(\eta) \ge 0\bigr) = (m - 1)! \left(\prod_{j=1}^m \ell_j r_{\ell_j}\right)\left(\prod_{j=1}^{m-1} \frac{1}{n - S_j}\right) c_{n - S_m}^{(m)}. \tag{4.4}
$$

**Proposition 4.3.** *Let $P_j = V_j \prod_{i=1}^{j-1}(1 - V_i)$ for independent $V_j \sim \operatorname{Beta}(1/2, j/2)$ ($j \ge 1$). Then:*
1. *For every fixed $m \ge 1$, conditionally on $W(\eta) \ge 0$, $(G_1^*/n, \dots, G_m^*/n) \Longrightarrow (P_1, \dots, P_m)$.*
2. *$L_\infty = \sup_{j \ge 1} P_j$ has a continuous distribution giving probability one to $(0, 1)$ (so $\mathbb{P}(L_\infty = x) = 0$ for all $x \in \mathbb{R}$), satisfies $\Phi(\mathcal{T}(B)) \stackrel{d}{=} L_\infty$, and obeys $\mathbb{P}(L_\infty > x) = \frac{2}{\pi}\sqrt{\frac{1 - x}{x}}$ for all $x \in [1/2, 1]$.*

*Proof.* (1) On $\Delta_m = \{x \in (0, 1)^m : s_m := x_1 + \dots + x_m < 1\}$, put $r_j(x) = 1 - s_j$ ($r_0(x) = 1$). The inverse transformation $v_j = x_j / r_{j-1}(x)$ has $1 - v_j = r_j(x)/r_{j-1}(x)$ and Jacobian $\prod_{j=1}^{m-1} r_j(x)^{-1}$. Multiplying the independent $\operatorname{Beta}(1/2, j/2)$ densities and applying Legendre's duplication formula $\Gamma(m/2)\Gamma((m+1)/2) = 2^{1-m}\sqrt{\pi}(m - 1)!$ gives the joint density of $(P_1, \dots, P_m)$ on $\Delta_m$:
$$
f_m(x) = \frac{(m - 1)!}{2^{m - 1}\pi^{m/2}\Gamma(m/2)} \left(\prod_{j=1}^m x_j^{-1/2}\right)\left(\prod_{j=1}^{m-1} r_j(x)^{-1}\right) r_m(x)^{m/2 - 1}. \tag{4.5}
$$
Let $(U_1, \dots, U_m)$ be i.i.d. $\operatorname{Uniform}(0, 1)$ independent of *both* $\eta$ and the randomized size-biased permutation $(G_1^*, \dots, G_m^*)$, and define the smoothed vector $\widetilde{G}^{(n)} = ((G_1^* + U_1)/n, \dots, (G_m^* + U_m)/n)$. On the event $E_{n, m} := \{G_1^* \ge 1, \dots, G_m^* \ge 1, \sum_{j=1}^m G_j^* < n\}$, the sub-density of $\widetilde{G}^{(n)}$ given $W(\eta) \ge 0$ is
$$
f_{n, m}(x) = n^m\, \mathbb{P}\bigl(G_1^* = \lfloor n x_1 \rfloor, \dots, G_m^* = \lfloor n x_m \rfloor \mid W(\eta) \ge 0\bigr)\mathbf{1}_{\{\forall j,\; \lfloor nx_j \rfloor \ge 1,\; \sum \lfloor nx_j \rfloor < n\}},
$$
which satisfies $f_{n, m} \ge 0$ and $\int_{\mathbb{R}_{\ge 0}^m} f_{n, m} = \mathbb{P}(E_{n, m} \mid W(\eta) \ge 0) \le 1$. Fix $x \in \Delta_m$. As $n \to \infty$, $\lfloor n x_j \rfloor \sim n x_j$, $n - S_j \sim n r_j(x)$, and $\mathbb{P}(W(\eta) \ge 0) \to 1/2$. Substituting Lemma 4.2 into (4.4) cancels the factors $3^{m/2}$ and yields $f_{n, m}(x) \to f_m(x)$ pointwise on $\Delta_m$. Since $(f_m - f_{n, m})_+ \le f_m \in L^1(\Delta_m)$, dominated convergence gives $\int_{\Delta_m} (f_m - f_{n, m})_+ \to 0$; because $\int_{\mathbb{R}_{\ge 0}^m} f_{n, m} \le 1 = \int_{\Delta_m} f_m$, we also get $\int_{\mathbb{R}_{\ge 0}^m} |f_{n, m} - f_m| \to 0$ and $\mathbb{P}(E_{n, m} \mid W(\eta) \ge 0) \to 1$. Hence $\widetilde{G}^{(n)} \Longrightarrow (P_1, \dots, P_m)$, and $\|\widetilde{G}^{(n)} - G^*/n\|_\infty \le 1/n \to 0$ implies $(G_1^*/n, \dots, G_m^*/n) \Longrightarrow (P_1, \dots, P_m)$.

(2) Let $R_m := 1 - \sum_{j=1}^m P_j = \prod_{i=1}^m (1 - V_i)$. Since $\mathbb{E}[1 - V_i] = \frac{i/2}{(i + 1)/2} = \frac{i}{i + 1}$, independence yields $\mathbb{E}[R_m] = \frac{1}{m + 1} \to 0$. As $R_m$ is nonincreasing, $R_m \to 0$ a.s., so $\sum_{j=1}^\infty P_j = 1$ a.s. and $0 < V_1 \le L_\infty = \max_{j \ge 1} P_j < 1$ a.s. (since $P_2 = V_2(1 - V_1) > 0$ a.s.). For every $x \in \mathbb{R}$ and $j \ge 1$, conditioning on $(V_1, \dots, V_{j-1})$ (where $R_{j-1} > 0$ a.s.) shows $\mathbb{P}(P_j = x) = 0$, so $\mathbb{P}(L_\infty = x) \le \sum_{j=1}^\infty \mathbb{P}(P_j = x) = 0$.

On $\{W(\eta) \ge 0\}$, $\max_{1 \le j \le m} (G_j^*/n) \le \Lambda_n \le \max(\max_{1 \le j \le m}(G_j^*/n),\, 1 - \sum_{j=1}^m G_j^*/n)$. For every $x > 0$ and $m \ge 1$, Part (1) and continuity of the coordinate maxima/sums give
$$
\mathbb{P}(L_\infty \le x) - \frac{1}{(m + 1)x} \le \mathbb{P}\!\left(\max_{1 \le j \le m} P_j \le x,\; R_m \le x\right) \le \liminf_{n \to \infty} \mathbb{P}(\Lambda_n \le x \mid W(\eta) \ge 0)
$$
and $\limsup_{n \to \infty} \mathbb{P}(\Lambda_n \le x \mid W(\eta) \ge 0) \le \mathbb{P}(\max_{1 \le j \le m} P_j \le x)$. Letting $m \to \infty$ (and noting the $x \le 0$ case gives $0$) shows $\Lambda_n \Longrightarrow L_\infty$ given $W(\eta) \ge 0$. Comparing with (4.1) proves $\Phi(\mathcal{T}(B)) \stackrel{d}{=} L_\infty$.

Finally, fix $x \in [1/2, 1]$. For $x = 1$, both sides equal $0$. For $x \in [1/2, 1)$, put $\ell_0 := \lfloor nx \rfloor$; at most one weak-record gap has length $> nx$, so $\mathbf{1}_{\{\Lambda_n > x\}} = \sum_{\ell = \ell_0 + 1}^n \mathbf{1}_{\{\text{gap of length }\ell\}}$ on $\{W(\eta) \ge 0\}$. Separating the endpoint term $\ell = n$ (which is omitted by $f_{n, 1}$ since $E_{n, 1}$ restricts to $G_1^* < n$) gives
$$
\mathbb{P}(\Lambda_n > x \mid W(\eta) \ge 0) = \sum_{\ell = \ell_0 + 1}^{n - 1} \frac{n}{\ell}\,\mathbb{P}(G_1^* = \ell \mid W(\eta) \ge 0) + \mathbb{P}(G_1^* = n \mid W(\eta) \ge 0) = \int_x^1 \frac{f_{n, 1}(y)}{y}\, dy + \mathbb{P}(G_1^* = n \mid W(\eta) \ge 0) + O_x(n^{-1}),
$$
because: (i) on the partial cell $[x, (\ell_0 + 1)/n)$ where $\lfloor ny \rfloor = \ell_0$, the integral $\int_x^{(\ell_0 + 1)/n} \frac{f_{n, 1}(y)}{y}\, dy$ is bounded by $\frac{1}{x}\mathbb{P}(G_1^* = \ell_0 \mid W(\eta) \ge 0) = O_x(n^{-1})$ by (4.4) and Lemma 4.2 (since $\ell_0 \sim nx$ and $n - \ell_0 \sim n(1 - x)$); and (ii) on each full cell $[\ell/n, (\ell + 1)/n)$ with $\ell_0 + 1 \le \ell \le n - 1$, $f_{n, 1}(y) = n\,\mathbb{P}(G_1^* = \ell \mid W(\eta) \ge 0)$ and $|n/\ell - 1/y| \le n/\ell^2 \le 4/n$, contributing at most $4/n = O(n^{-1})$ in total. Meanwhile, by (4.4) (with $m = 1$ and $c_0^{(1)} = 1$), Lemma 4.2(2), and $\mathbb{P}(W(\eta) \ge 0) \to 1/2$, the retained endpoint term satisfies
$$
\mathbb{P}(G_1^* = n \mid W(\eta) \ge 0) = \frac{n r_n}{\mathbb{P}(W(\eta) \ge 0)} \sim \frac{1}{\sqrt{3\pi n}} \longrightarrow 0.
$$
Because $1/y$ is bounded on $[x, 1]$ and $f_{n, 1} \to f_1(y) = \frac{1}{\pi\sqrt{y(1 - y)}}$ in $L^1([0, 1])$, letting $n \to \infty$ yields
$$
\mathbb{P}(L_\infty > x) = \int_x^1 \frac{dy}{\pi y^{3/2}(1 - y)^{1/2}} = \int_0^{\sqrt{(1 - x)/x}} \frac{2}{\pi}\, du = \frac{2}{\pi}\sqrt{\frac{1 - x}{x}},
$$
via the substitution $u = \sqrt{(1 - y)/y}$ ($y = (1 + u^2)^{-1}$, $dy = -2u(1 + u^2)^{-2}\, du$). This proves Theorem 3(4) and, together with Corollary 3.6, establishes $Y_n \Longrightarrow L_\infty$ whenever $\lambda_n \to \infty$. $\square$

---

## 5. Global Identifiability and the Homeomorphism $L : \overline{\mathbb{D}^2} \to \mathcal{L}$ (Proof of Theorem 2(1))

### 5.1 Global identifiability (injectivity of $L$)
**Lemma 5.1.** *The map $L : \overline{\mathbb{D}^2} \to \mathcal{P}([0, 1])$ is injective.*

*Proof.* First, for every $(\lambda, \mu) \in [0, \infty)^2$, Theorem 3(1) gives $\mathbb{P}(L_{\lambda, \mu} = 0) > 0$, whereas Theorem 3(4) gives $\mathbb{P}(L_\infty = 0) = 0$; hence $L(0) \ne L(z)$ for all $z \in \overline{\mathbb{D}^2} \setminus \{0\}$.

Next, suppose $\operatorname{Law}(L_{\lambda, \mu}) = \operatorname{Law}(L_{\lambda', \mu'})$ for two pairs $(\lambda, \mu), (\lambda', \mu') \in [0, \infty)^2$. Then they share the same three distributional invariants from Theorem 3(1)–(2):
$$
a_0 := \mathbb{P}(L_{\lambda, \mu} = 0) = e^{-\mu}\bigl(2 e^{-\lambda} - e^{-2\lambda}\bigr), \qquad a_1 := \mathbb{P}(L_{\lambda, \mu} = 1),
$$
$$
f_1 := \lim_{\varepsilon \downarrow 0}\frac{\mathbb{P}(1 - \varepsilon < L_{\lambda, \mu} < 1)}{\varepsilon} = \lambda e^{-2\lambda} I_1(2\lambda) + (2\lambda + \mu)\, a_1.
$$
- *Case 1: $a_1 = 0$.* By Theorem 3(1), $a_1 = 0 \iff \mu = 0$, so $\mu = \mu' = 0$. Then $a_0 = 2e^{-\lambda} - e^{-2\lambda} = 1 - (1 - e^{-\lambda})^2$ is strictly decreasing on $[0, \infty)$, forcing $\lambda = \lambda'$.
- *Case 2: $a_1 > 0$.* Then $\mu, \mu' > 0$. Put $g(t) := 2e^{-t} - e^{-2t}$ on $[0, \infty)$; $g$ is strictly decreasing with $g(0) = 1$ and $g(\infty) = 0$, and $a_0 = e^{-\mu} g(\lambda) \in (0, 1)$. Let $t_{\max} > 0$ be the unique solution of $g(t_{\max}) = a_0$. Both $\lambda$ and $\lambda'$ lie in $[0, t_{\max})$ and satisfy $\mu = \mu(\lambda)$, $\mu' = \mu(\lambda')$, where
$$
\mu(t) := \log\frac{g(t)}{a_0} \qquad \bigl(t \in [0, t_{\max})\bigr).
$$
Differentiating $2t + \mu(t)$ yields
$$
\frac{d}{dt}\bigl(2t + \mu(t)\bigr) = 2 + \frac{-2e^{-t} + 2e^{-2t}}{2e^{-t} - e^{-2t}} = \frac{2e^{-t}}{2e^{-t} - e^{-2t}} = \frac{2}{2 - e^{-t}} \ge 1 > 0.
$$
Meanwhile, from the power series $I_0(w) = \sum_{k=0}^\infty \frac{(w/2)^{2k}}{(k!)^2}$ and $I_1(w) = \sum_{k=0}^\infty \frac{(w/2)^{2k+1}}{k!(k+1)!}$, termwise differentiation gives $\frac{d}{dw}(w I_1(w)) = w I_0(w)$, so $\psi(t) := t e^{-2t} I_1(2t) = \frac{1}{2} e^{-w} w I_1(w)$ ($w = 2t$) satisfies
$$
\psi'(t) = 2t e^{-2t}\bigl(I_0(2t) - I_1(2t)\bigr).
$$
By the Wallis integrals $\frac{1}{\pi}\int_0^\pi \cos^{2k}\theta\, d\theta = 2^{-2k}\binom{2k}{k}$ and $\frac{1}{\pi}\int_0^\pi \cos^{2k+1}\theta\, d\theta = 0$, expanding $e^{w\cos\theta}$ gives $I_0(w) = \frac{1}{\pi}\int_0^\pi e^{w\cos\theta}\, d\theta$ and $I_1(w) = \frac{1}{\pi}\int_0^\pi e^{w\cos\theta}\cos\theta\, d\theta$, whence
$$
I_0(w) - I_1(w) = \frac{1}{\pi}\int_0^\pi e^{w\cos\theta}(1 - \cos\theta)\, d\theta > 0 \qquad (\forall w \ge 0).
$$
Therefore the function $F(t) := \psi(t) + (2t + \mu(t)) a_1$ has strictly positive derivative $F'(t) = 2t e^{-2t}(I_0(2t) - I_1(2t)) + \frac{2}{2 - e^{-t}} a_1 > 0$ on $[0, t_{\max})$. Since $F(\lambda) = f_1 = F(\lambda')$, we conclude $\lambda = \lambda'$ and hence $\mu = \mu(\lambda) = \mu(\lambda') = \mu'$.

Because $z \mapsto (\lambda(z), \mu(z))$ is a bijection from $\overline{\mathbb{D}^2} \setminus \{0\}$ onto $[0, \infty)^2$, $L$ is injective on $\overline{\mathbb{D}^2}$. $\square$

### 5.2 Continuity of $L$ on $\overline{\mathbb{D}^2}$ and completion of Theorem 2(1)
**Lemma 5.2.** *The map $L : \overline{\mathbb{D}^2} \to \mathcal{P}([0, 1])$ is continuous at every $z \in \overline{\mathbb{D}^2}$.*

*Proof.* Let $z_k \to z$ in $\overline{\mathbb{D}^2}$. Since $\mathcal{P}([0, 1])$ is metrizable, $L(z_k) \Longrightarrow L(z)$ follows once we partition the index set into finitely many subsets and verify $L(z_k) \Longrightarrow L(z)$ along every infinite subset. First separate $\{k : z_k = 0\}$ (where $z = 0$ and $L(z_k) = L(0) = L(z)$ trivially if infinite) from $\{k : z_k \ne 0\}$. Restricting to $\{k : z_k \ne 0\}$ (assumed infinite), write $z_k = r_k e^{2\pi i \theta_k}$ with $r_k \in (0, 1]$ and $\theta_k \in [0, 1)$, and set $\lambda_k = \lambda(z_k) = (1 - r_k)/r_k \in [0, \infty)$ and $\mu_k = \mu(z_k) = \theta_k/(1 - \theta_k) \in [0, \infty)$.
- If $z = 0$, then $r_k \to 0$ and $\lambda_k \to \infty$ (Case C below).
- If $z = r e^{2\pi i \theta}$ with $r \in (0, 1]$ and $\theta \in (0, 1)$, then $r_k \to r$ and $\theta_k \to \theta$, so $(\lambda_k, \mu_k) \to (\lambda(z), \mu(z)) \in [0, \infty)^2$ (Case A below).
- If $z = r \in (0, 1]$ (so $\theta(z) = 0$ and $\mu(z) = 0$), then $r_k \to r$ (so $\lambda_k \to \lambda(z)$) and $e^{2\pi i \theta_k} \to 1$, whence $\min(\theta_k, 1 - \theta_k) \to 0$. Partition the indices further into $I_- := \{k : \theta_k \in [0, 1/2)\}$ and $I_+ := \{k : \theta_k \in [1/2, 1)\}$. Along $I_-$ (if infinite), $\theta_k \to 0$, so $(\lambda_k, \mu_k) \to (\lambda(z), 0)$ (Case A below); along $I_+$ (if infinite), $\theta_k \to 1$, so $\lambda_k \to \lambda(z)$ and $\mu_k \to \infty$ (Case B below). Both convergent subsequences share the same weak limit $L(z) = \operatorname{Law}(L_{\lambda(z), 0})$, so recombining them yields $L(z_k) \Longrightarrow L(z)$.

It therefore suffices to verify convergence in the following three cases:

- **Case A: $z \ne 0$ and $(\lambda_k, \mu_k) \to (\lambda, \mu) \in [0, \infty)^2$.**
  For any two nonnegative reals $\alpha, \beta$, the total variation distance between $\operatorname{Poisson}(\alpha)$ and $\operatorname{Poisson}(\beta)$ is at most $|\alpha - \beta|$ (by coupling via independent $\operatorname{Poisson}(\min(\alpha, \beta))$ and $\operatorname{Poisson}(|\alpha - \beta|)$). Using the same superposition/thinning coupling on $\mathbb{T}$ for the three independent homogeneous Poisson processes $(\Pi_+^{(k)}, \Pi_-^{(k)}, \Pi_*^{(k)})$ and $(\Pi_+, \Pi_-, \Pi_*)$ yields
  $$
  d_{\mathrm{TV}}\bigl(L_{\lambda_k, \mu_k},\, L_{\lambda, \mu}\bigr) \le 2|\lambda_k - \lambda| + |\mu_k - \mu| \longrightarrow 0,
  $$
  which implies $L_{\lambda_k, \mu_k} \Longrightarrow L_{\lambda, \mu}$.

- **Case B: $z = r \in (0, 1]$ (so $\lambda_k \to \lambda = (1 - r)/r \in [0, \infty)$) and $\mu_k \to \infty$** (approaching the positive real radius from below, $\theta(z_k) \uparrow 1$).
  Couple $(\Pi_+^{(k)}, \Pi_-^{(k)})$ with $(\Pi_+, \Pi_-)$ so that they agree on an event $G_k$ with $\mathbb{P}(G_k) \ge 1 - 2|\lambda_k - \lambda| \to 1$, independently of $\Pi_*^{(k)}$. On $G_k$, let $L_{\mathrm{step}} = L_{\lambda, 0}$ be the spike-free functional of $(\Pi_+, \Pi_-)$. Because $-1$ marks ignore $\Pi_*^{(k)}$, we have $L_{\lambda_k, \mu_k} \ge L_{\mathrm{step}}$ deterministically on $G_k$.

  For the upper bound, fix $\varepsilon \in (0, 1/4)$. Let $\mathcal{S}(2\varepsilon)$ be the event that all distinct points of $\Pi_+ \cup \Pi_-$ have circular distance $> 2\varepsilon$ on $\mathbb{T}$. Cover $\mathbb{T}$ by $m = \lceil 2/\varepsilon \rceil$ arcs $I_j = [j\varepsilon/2, (j + 1)\varepsilon/2) \bmod 1$ ($0 \le j \le m - 1$) of length $\varepsilon/2$ (note every arc of length $\varepsilon$ contains some $I_j$), and let $\mathcal{D}_k(\varepsilon)$ be the event that $\Pi_*^{(k)} \cap I_j \ne \emptyset$ for all $0 \le j \le m - 1$. Then $\mathbb{P}(\mathcal{D}_k(\varepsilon)^c) \le m e^{-\mu_k \varepsilon / 2} \to 0$ as $k \to \infty$. On $G_k \cap \mathcal{S}(2\varepsilon) \cap \mathcal{D}_k(\varepsilon)$, after applying the reflection/negation rule to $(\Pi_+, \Pi_-)$ (which preserves $\mathcal{S}(2\varepsilon)$ and $\mathcal{D}_k(\varepsilon)$ up to reflection), take any spike $u \in \Pi_*^{(k)}$ and consider the clockwise arc $(u, u + \varepsilon]$:
  1. If $(u, u + \varepsilon]$ contains no point of $\Pi_+ \cup \Pi_-$, then by $\mathcal{D}_k(\varepsilon)$ it contains another spike $v \in \Pi_*^{(k)}$ at running sum $0$, so $u$ stops at distance $\le \varepsilon$.
  2. Otherwise, by $\mathcal{S}(2\varepsilon)$ it contains a unique point $w \in \Pi_+ \cup \Pi_-$. If $w \in \Pi_+$, then $u$ stops by $w$ (either at an earlier spike in $(u, w)$ at running sum $0$, or at $w$ itself at running sum $+1$), hence at distance $\le (w - u) \bmod 1 \le \varepsilon$. If $w \in \Pi_-$, either $u$ already stops at an earlier spike in $(u, w)$ (distance $\le \varepsilon$), or the running sum drops to $-1$ at $w$ and first returns to $0$ at $w$'s stopping $+1$ mark $w^* \in \Pi_+$ (clockwise distance $\Delta(w) \le L_{\mathrm{step}}$ from $w$); by $\mathcal{S}(2\varepsilon)$, $(w^*, w^* + \varepsilon]$ contains no point of $\Pi_+ \cup \Pi_-$, so by $\mathcal{D}_k(\varepsilon)$ it contains a spike $v \in \Pi_*^{(k)}$ at running sum $0$. Thus (capping at one full turn) $u$ stops at distance at most $\min(1,\, (w - u) \bmod 1 + \Delta(w) + (v - w^*) \bmod 1) \le \min(1,\, L_{\mathrm{step}} + 2\varepsilon)$.

  Hence on $G_k \cap \mathcal{S}(2\varepsilon) \cap \mathcal{D}_k(\varepsilon)$, we have $L_{\mathrm{step}} \le L_{\lambda_k, \mu_k} \le \min(1, L_{\mathrm{step}} + 2\varepsilon)$. Since $\mathbb{P}(\mathcal{S}(2\varepsilon)^c) \to 0$ as $\varepsilon \downarrow 0$ (as $\Pi_+ \cup \Pi_-$ is finite a.s.), letting $k \to \infty$ and then $\varepsilon \downarrow 0$ gives $L_{\lambda_k, \mu_k} \xrightarrow{p} L_{\mathrm{step}} = L_{\lambda, 0}$, hence $L_{\lambda_k, \mu_k} \Longrightarrow L_{\lambda, 0}$.

- **Case C: $z = 0$ (so $\lambda_k \to \infty$, with $\mu_k \in [0, \infty)$ arbitrary).**
  Restrict to the eventually positive tail $\lambda_k > 0$ (which holds for all sufficiently large $k$ since $\lambda_k \to \infty$). Define the compound Poisson path $S_k(t) := |\Pi_+^{(k)} \cap [0, t]| - |\Pi_-^{(k)} \cap [0, t]|$ on $[0, 1]$, with total winding $W_k := S_k(1) = |\Pi_+^{(k)}| - |\Pi_-^{(k)}|$. Note $\mathbb{P}(W_k = 0) = e^{-2\lambda_k} I_0(2\lambda_k) \to 0$ (since $W_k/\sqrt{2\lambda_k} \Longrightarrow \mathcal{N}(0, 1)$). Let $L_{\mathrm{step}}^{(k)} := L_{\lambda_k, 0}$ be the spike-free functional of $(\Pi_+^{(k)}, \Pi_-^{(k)})$. On the event $\{W_k \ne 0\}$, let $\widetilde{S}_k$ be the cadlag step function on $[0, 1]$ obtained after reflecting $\mathbb{T}$ and swapping $\Pi_+^{(k)}, \Pi_-^{(k)}$ if $W_k < 0$, so $\widetilde{S}_k(0) = 0$ and $\widetilde{S}_k(1) = |W_k| \ge 1$; extend $\widetilde{S}_k$ quasi-periodically to $\mathbb{R}$ by $\bar{S}_k(t + m) := \widetilde{S}_k(t) + m|W_k|$ ($t \in [0, 1), m \in \mathbb{Z}$), let $R_k(t) := \sup_{s \le t} \bar{S}_k(s)$, and define $L_{\mathrm{flat}}^{(k)} := \sup\{b - a : a \le b,\; R_k(a) = R_k(b)\}$. Extend $L_{\mathrm{flat}}^{(k)}$ to the full probability space by setting $L_{\mathrm{flat}}^{(k)} := 0$ on $\{W_k = 0\}$.

  We claim that on $\{W_k \ne 0\}$ (almost surely),
  $$
  L_{\mathrm{step}}^{(k)} \le L_{\lambda_k, \mu_k} \le L_{\mathrm{flat}}^{(k)}. \tag{5.1}
  $$
  The lower bound holds because $-1$ marks ignore $\Pi_*^{(k)}$. For the upper bound:
  - For every remaining $-1$ mark $u$, its stopping $+1$ mark $v$ satisfies $\bar{S}_k(t) \le \bar{S}_k(u-) - 1$ on $[u, v)$ and $\bar{S}_k(v) = \bar{S}_k(u-) \le R_k(u-)$, so $R_k$ is constant on $[u, v]$ and $v - u \le L_{\mathrm{flat}}^{(k)}$.
  - For every spike $u \in \Pi_*^{(k)}$ (almost surely not a jump of $\bar{S}_k$), let $v_* := \inf\{t > u : \bar{S}_k(t) = \bar{S}_k(u) + 1\}$ (finite with $v_* < u + 1$ since $|W_k| \ge 1$). Its stopping arc length is at most $v_* - u$, and for every $t \in [u, v_*)$ we have $\bar{S}_k(t) \le \bar{S}_k(u) \le R_k(u)$, so $R_k(t) = R_k(u)$ throughout $[u, v_*)$, giving $v_* - u \le L_{\mathrm{flat}}^{(k)}$.

  This proves (5.1). Now take $N_k := \lceil \lambda_k^3 \rceil + 1$ and (on the tail $\lambda_k > 0$) let $f_k \in C_0([0, 1])$ be the continuous piecewise-linear interpolation of $j/N_k \mapsto S_k(j/N_k)/\sqrt{2\lambda_k}$ ($0 \le j \le N_k$). Because the increments $\Delta_{k, j} := S_k(j/N_k) - S_k((j - 1)/N_k)$ ($1 \le j \le N_k$) are i.i.d. differences of independent $\operatorname{Poisson}(\lambda_k / N_k)$ random variables, they have mean $0$, variance $2\lambda_k / N_k$, and fourth moment $\mathbb{E}[\Delta_{k, j}^4] = 2\lambda_k/N_k + 3(2\lambda_k/N_k)^2$. Thus the scaled increments $\Delta_{k, j}/\sqrt{2\lambda_k}$ satisfy the Lyapounov condition $\sum_{j=1}^{N_k} \mathbb{E}[(\Delta_{k, j}/\sqrt{2\lambda_k})^4] = \frac{1}{2\lambda_k} + \frac{3}{N_k} \to 0$, so by the Martingale FCLT (or Lindeberg–Donsker invariance principle), $f_k \Longrightarrow B$ in $(C_0([0, 1]), \|\cdot\|_\infty)$.

  Let $\mathcal{G}_k$ be the event that $0 \notin \Pi_+^{(k)} \cup \Pi_-^{(k)}$ and each half-open grid interval $((j - 1)/N_k, j/N_k]$ ($1 \le j \le N_k$) contains at most one point of $\Pi_+^{(k)} \cup \Pi_-^{(k)}$. Then $\mathbb{P}(\mathcal{G}_k^c) \le N_k \cdot \frac{(2\lambda_k/N_k)^2}{2} = \frac{2\lambda_k^2}{N_k} \to 0$. On $\mathcal{G}_k \cap \{W_k \ne 0\}$, define the integer height sequence $h_k : \mathbb{Z} \to \mathbb{Z}$ by $h_k(j) := \sqrt{2\lambda_k}\,\overline{\mathcal{T}(f_k)}(j/N_k)$, so $h_k(j) - h_k(j - 1) \in \{-1, 0, +1\}$, $h_k(j + N_k) = h_k(j) + |W_k|$, and $\mathcal{T}(f_k)$ is the piecewise-linear interpolation of $j/N_k \mapsto h_k(j)/\sqrt{2\lambda_k}$. In both cases $W_k > 0$ (where each jump $t \in ((j - 1)/N_k, j/N_k]$ of $\bar{S}_k$ matches $h_k(j) - h_k(j - 1)$) and $W_k < 0$ (where reflection $u \mapsto 1 - u$ sends $((m - 1)/N_k, m/N_k]$ to $[(j - 1)/N_k, j/N_k)$ with $j = N_k - m + 1$ and negates the jump, again matching $h_k(j) - h_k(j - 1)$), the jumps of $\bar{S}_k$ are in order- and sign-preserving bijection with the nonzero steps $h_k(j) - h_k(j - 1) \ne 0$, with each jump time lying in $[(j - 1)/N_k, j/N_k]$.
  - *First-return comparison:* Every $-1$ jump $u$ of $\bar{S}_k$ corresponds to a down-step $h_k(i + 1) - h_k(i) = -1$ with $u \in [i/N_k, (i + 1)/N_k]$, and its first return to its own level $\bar{S}_k(u-)$ occurs at the $+1$ jump $v$ corresponding to the step $h_k(i + k(i)) - h_k(i + k(i) - 1) = +1$, so $v \in [(i + k(i) - 1)/N_k, (i + k(i))/N_k]$. Hence $\frac{k(i) - 2}{N_k} \le v - u \le \frac{k(i)}{N_k}$ for every $-1$ jump (whether outer or nested). Taking the maximum over all $-1$ jumps and applying $\Phi(\mathcal{T}(f_k)) = D(h_k)/N_k$ from Lemma 3.3 yields $0 \le \Phi(\mathcal{T}(f_k)) - L_{\mathrm{step}}^{(k)} \le 2/N_k$.
  - *Flat-interval comparison:* Since $|W_k| \ge 1$, the strict record jump times $\cdots < \tau_{-1} < \tau_0 < \tau_1 < \cdots$ of $\bar{S}_k$ (where $\bar{S}_k(\tau_m) > R_k(\tau_m-)$) partition $\mathbb{R}$ into the maximal constant-level plateaus $[\tau_m, \tau_{m + 1})$ of $R_k$, so $L_{\mathrm{flat}}^{(k)} = \max_m (\tau_{m + 1} - \tau_m)$. Under the jump bijection, $\tau_m \in [(j_m - 1)/N_k, j_m/N_k]$ corresponds to the $m$-th strict record index $j_m$ of $h_k$ (satisfying $h_k(j_m) = h_k(j_m - 1) + 1 > \max_{r < j_m} h_k(r)$). Between consecutive strict records, $h_k(r) \le h_k(j_m)$ for $j_m \le r \le j_{m + 1} - 1$ while $h_k(j_{m + 1} - 1) = h_k(j_m)$ and $h_k(j_{m + 1}) = h_k(j_m) + 1$, so $R_{\mathcal{T}(f_k)}$ is constant on $[j_m/N_k, (j_{m + 1} - 1)/N_k]$ and strictly increasing on $[(j_{m + 1} - 1)/N_k, j_{m + 1}/N_k]$. Hence the maximal flat plateaus of $R_{\mathcal{T}(f_k)}$ have lengths $(j_{m + 1} - 1 - j_m)/N_k$, and comparing with $\tau_{m + 1} - \tau_m$ gives $\frac{j_{m + 1} - 1 - j_m}{N_k} \le \tau_{m + 1} - \tau_m \le \frac{j_{m + 1} - 1 - j_m}{N_k} + \frac{2}{N_k}$ for every $m$. Taking the maximum over $m$ yields $0 \le L_{\mathrm{flat}}^{(k)} - L_{\mathrm{flat}}(\mathcal{T}(f_k)) \le 2/N_k$.

  Thus on $\mathcal{G}_k \cap \{W_k \ne 0\}$,
  $$
  \bigl|L_{\mathrm{step}}^{(k)} - \Phi(\mathcal{T}(f_k))\bigr| \le \frac{2}{N_k}, \qquad \bigl|L_{\mathrm{flat}}^{(k)} - L_{\mathrm{flat}}(\mathcal{T}(f_k))\bigr| \le \frac{2}{N_k}.
  $$
  Since $\mathbb{P}(\mathcal{G}_k^c) + \mathbb{P}(W_k = 0) \to 0$, we obtain $L_{\mathrm{step}}^{(k)} - \Phi(\mathcal{T}(f_k)) \xrightarrow{p} 0$ and $L_{\mathrm{flat}}^{(k)} - L_{\mathrm{flat}}(\mathcal{T}(f_k)) \xrightarrow{p} 0$. By Lemma 3.5 and the Continuous Mapping Theorem, $\bigl(\Phi(\mathcal{T}(f_k)),\, L_{\mathrm{flat}}(\mathcal{T}(f_k))\bigr) \Longrightarrow \bigl(\Phi(\mathcal{T}(B)),\, \Phi(\mathcal{T}(B))\bigr)$, whence $L_{\mathrm{flat}}^{(k)} - L_{\mathrm{step}}^{(k)} \xrightarrow{p} 0$ and $L_{\mathrm{step}}^{(k)} \Longrightarrow \Phi(\mathcal{T}(B)) \stackrel{d}{=} L_\infty$ (Proposition 4.3(2)). Because $0 \le L_{\lambda_k, \mu_k} - L_{\mathrm{step}}^{(k)} \le L_{\mathrm{flat}}^{(k)} - L_{\mathrm{step}}^{(k)}$ almost surely on $\{W_k \ne 0\}$ by (5.1) and $\mathbb{P}(W_k = 0) \to 0$, it follows that $L_{\lambda_k, \mu_k} - L_{\mathrm{step}}^{(k)} \xrightarrow{p} 0$, and therefore $L_{\lambda_k, \mu_k} \Longrightarrow L_\infty$. $\square$

*Proof of Theorem 2(1).* Since $\overline{\mathbb{D}^2}$ is compact and $\mathcal{P}([0, 1])$ is Hausdorff (metrizable by the Lévy–Prokhorov metric), Lemmas 5.1 and 5.2 imply that $L : \overline{\mathbb{D}^2} \to \mathcal{L}$ is a continuous bijection from a compact space onto a Hausdorff space, and therefore a homeomorphism. The three itemized consequences in Theorem 2(1) are immediate restatements of Lemma 5.1 and Cases A, B, C of Lemma 5.2. $\square$

---

## 6. Convergence in All Finite-Winding Regimes

We now prove convergence $Y_n \Longrightarrow L_{\lambda, \mu}$ in all four finite-winding regimes of $(p^{(n)})$. Throughout Section 6, since cyclic color rotation $a \mapsto a + 1 \pmod{3}$ commutes with $F$ and preserves $\tau(X)$ and $\lambda_n$, we suppress the subscript $n$ on $p_0, p_1, p_2$ where unambiguous.

### 6.1 Dense spike-free regime: $p_0 \to 1$, $p_1 \to 0$, $p_2 \to 0$, $n p_1 \to \infty$, $n p_2 \to \infty$, $\lambda_n \to \lambda \in [0, \infty)$

**Proposition 6.1.** *Suppose $n \min_i p_{n, i} \to \infty$ and $\lambda_n = n p_{n,0} p_{n,1} p_{n,2} \to \lambda \in [0, \infty)$. Then $Y_n \Longrightarrow L_{\lambda, 0}$.*

*Proof.* Rotate colors for each $n$ so that $p_0 = \max(p_0, p_1, p_2) \ge 1/3$. Choose $N_0 \ge 4$ so that $n \min_i p_i \ge 1$ for all $n \ge N_0$, and work with $n \ge N_0$. Then
$$
p_1 = \frac{\lambda_n}{p_0(n p_2)} \le \frac{3\lambda_n}{n p_2} \longrightarrow 0, \qquad p_2 = \frac{\lambda_n}{p_0(n p_1)} \le \frac{3\lambda_n}{n p_1} \longrightarrow 0,
$$
so $p_0 = 1 - p_1 - p_2 \to 1$ and $n p_1 p_2 = \lambda_n / p_0 \to \lambda$.

Define $\phi : \{0, 1, 2\} \to \{-1, 0, 1\}$ by $\phi(0) = 0, \phi(1) = 1, \phi(2) = -1$, and for each $i \in \mathbb{Z}/n\mathbb{Z}$ set
$$
\sigma_i(x) := \mathbf{1}_{\{(x_i, x_{i+1}) = (1, 2)\}} - \mathbf{1}_{\{(x_i, x_{i+1}) = (2, 1)\}} \in \{-1, 0, 1\}.
$$
Checking all nine pairs $(a, b) \in \{0, 1, 2\}^2$ gives the exact identity $d_i(x) = \phi(x_{i+1}) - \phi(x_i) + 3\sigma_i(x)$, so $W(x) = 3\sum_{i=0}^{n-1} \sigma_i(x)$, and under reflection $(Rx)_i = x_{-i \bmod n}$ we have $\sigma_i(Rx) = -\sigma_{(-i-1)\bmod n}(x)$. Choosing $\tilde{x} \in \{x, Rx\}$ with $W(\tilde{x}) \ge 0$ and setting $M(0) = 0$, $M(k + 1) - M(k) = \sigma_{k \bmod n}(\tilde{x})$, the shifted height lift $h(k) := 3 M(k) + \phi(\tilde{x}_k)$ has the exact same increments, $D(h)$, and $G(h)$ as in Theorem 1. Call $m \in \mathbb{Z}/n\mathbb{Z}$ a *mark* of $\tilde{x}$ if $\sigma_m(\tilde{x}) \in \{-1, +1\}$; for every negative mark $m$, let $\Delta(m) \in \{1, \dots, n - 1\}$ be the least $j \ge 1$ with $\sum_{r=0}^j \sigma_{(m+r)\bmod n}(\tilde{x}) = 0$, and put $\Delta_{\max}(x) := \max\{\Delta(m) : \sigma_m(\tilde{x}) = -1\}$ ($\max\emptyset = 0$).

For $\delta, \varepsilon > 0$, define three reflection-invariant events on $\Omega_n$:
- $E_1$: none of the six length-$3$ substrings $112, 121, 122, 211, 212, 221$ appears cyclically in $x$ (so every $(1, 2)$ edge is surrounded as $0120$ and every $(2, 1)$ edge as $0210$).
- $E_2(\delta)$: every pair of distinct marks of $x$ has circular distance $> \delta n$ in $\mathbb{Z}/n\mathbb{Z}$.
- $E_3(\varepsilon)$: every cyclic arc of $\lfloor \varepsilon n \rfloor$ consecutive sites contains at least one $0$ and at least one $1$.

*Deterministic sandwich.* Suppose $0 < \varepsilon < \delta/4$ and $n > 10/\varepsilon$. We claim that on $E_1 \cap E_2(\delta) \cap E_3(\varepsilon)$,
$$
\Delta_{\max}(x) \le D(h) \le \Delta_{\max}(x) + 2\varepsilon n + 3. \tag{6.1}
$$
Indeed, work with $\tilde{x}$ and $h(k) = 3M(k) + \phi(\tilde{x}_k)$. For the lower bound: if $\Delta_{\max}(x) > 0$, take a negative mark $m$ ($0210$) with $M(m) = M_0$ and return $+1$ mark $m^* = m + \Delta(m)$ ($0120$). Then $h(m - 1) = 3M_0$, $d_{m-1} = -1$, $h(j) \le 3M_0 - 2$ for $m + 1 \le j \le m^*$, $h(m^* + 1) = 3M_0 - 1$, and $h(m^* + 2) = 3M_0$, giving $k(m - 1) = \Delta(m) + 3 > \Delta(m)$. For the upper bound, take any $i$ with $\tilde{d}_{i \bmod n} = -1$ and put $M_0 = M(i)$:
- If $i \in \{m - 1, m, m + 1\}$ for a negative mark $m$: $k(m - 1) = \Delta(m) + 3$, $k(m) \le \Delta(m) + 1$ (since $h(m) = h(m^* + 1) = 3M(m) - 1$), and for $i = m + 1$ ($h(m + 1) = 3(M(m) - 1) + 1$), $E_2(\delta)$ keeps $M$ constant on $[m + 2, m + 2 + \lfloor \varepsilon n \rfloor]$, so $E_3(\varepsilon)$ gives a $1$ within $\lfloor \varepsilon n \rfloor$ steps, yielding $k(m + 1) \le \varepsilon n$.
- Otherwise $M(i + 1) = M(i) = M_0$ and $(\tilde{x}_i, \tilde{x}_{i+1}) \in \{(0, 2), (1, 0)\}$, so $\tilde{x}_i \in \{0, 1\}$. Let $m_a > i$ be the first mark strictly after $i$ (if any). If no mark exists or $m_a - i > \lfloor \varepsilon n \rfloor + 1$, $E_3(\varepsilon)$ gives a site of color $\tilde{x}_i$ in $[i + 1, i + \lfloor \varepsilon n \rfloor]$ at the same macro-level $M_0$, so $k(i) \le \varepsilon n$. If $m_a - i \le \lfloor \varepsilon n \rfloor + 1$ and $\sigma_{m_a}(\tilde{x}) = +1$, then $h(m_a + 1) = 3M_0 + 2 > h(i)$, so $k(i) \le \varepsilon n + 2$. If $m_a - i \le \lfloor \varepsilon n \rfloor + 1$ and $\sigma_{m_a}(\tilde{x}) = -1$, let $m_a^* = m_a + \Delta(m_a)$; then $h(m_a^* + 2) = 3M_0$ (already giving $k(i) \le \Delta(m_a) + \varepsilon n + 3$ if $\tilde{x}_i = 0$), while if $\tilde{x}_i = 1$, $E_2(\delta)$ keeps $M = M_0$ on $[m_a^* + 2, m_a^* + 2 + \lfloor \varepsilon n \rfloor]$ and $E_3(\varepsilon)$ yields a $1$ in $[m_a^* + 2, m_a^* + 1 + \lfloor \varepsilon n \rfloor]$, giving $k(i) \le \Delta_{\max}(x) + 2\varepsilon n + 2$. This proves (6.1).

*Probabilities of $E_1$ and $E_3(\varepsilon)$.* By a union bound, $\mathbb{P}(E_1^c) \le 3n(p_1^2 p_2 + p_1 p_2^2) = 3(p_1 + p_2)(n p_1 p_2) \to 0$. For any fixed $\varepsilon \in (0, 1/2)$ and $n \ge 2/\varepsilon$, applying Lemma 0.1 with $L = \lfloor \varepsilon n / 2 \rfloor$ and $K = \lceil n/L \rceil \le 4/\varepsilon + 1$ gives
$$
\mathbb{P}(E_3(\varepsilon)^c) \le K\bigl((1 - p_0)^L + (1 - p_1)^L\bigr) \le 2K \exp\bigl(-L \min(p_0, p_1)\bigr) \longrightarrow 0.
$$

*Multivariate Poisson convergence on $M$ equal arcs.* Fix an integer $M \ge 4$ and partition $\mathbb{T}$ into $I_a = [(a - 1)/M, a/M)$ ($1 \le a \le M$). Let $Z_n = (N_n^+(I_1), N_n^-(I_1), \dots, N_n^+(I_M), N_n^-(I_M))$ count $(1, 2)$ and $(2, 1)$ edges with $i/n \in I_a$, and let $Z$ be the corresponding vector of $2M$ independent $\operatorname{Poisson}(\mu_M)$ variables with $\mu_M = \lambda/M$.

We verify that for every $r = (r_1, \dots, r_{2M}) \in \mathbb{Z}_{\ge 0}^{2M}$ with $R = \sum r_t$, $\mathbb{E}[\prod_{t=1}^{2M} (Z_{n, t})_{r_t}] \to \mu_M^R$. For $R = 0$ this is $1$. Fix $R \ge 1$ and choose $n$ large enough that every arc $I_a$ contains $n_a = n/M + O(1) \ge 5R$ indices (so $n_a - 3R > 0$ and $n > R + 3$). Expanding the falling factorials sums $P(e_1, \dots, e_R)$ over ordered $R$-tuples of distinct edges matching their prescribed arcs and signs:
- *Vertex-disjoint tuples:* All $2R$ endpoints are distinct, contributing $(p_1 p_2)^R$ each. Choosing edges sequentially forbids at most $3R$ indices per arc, so the number of vertex-disjoint tuples lies between $\prod_{a=1}^M (n_a - 3R)^{r_{2a-1} + r_{2a}}$ and $\prod_{a=1}^M n_a^{r_{2a-1} + r_{2a}}$, which equals $(n/M)^R(1 + O(1/n))$. Multiplying by $(p_1 p_2)^R$ yields $(n p_1 p_2 / M)^R(1 + o(1)) \to \mu_M^R$.
- *Overlapping tuples:* The subgraph of $R$ edges decomposes into $c < R$ vertex-disjoint paths of lengths $\ell_1, \dots, \ell_c \ge 1$ with $\sum \ell_j = R$ and at least one $\ell_j \ge 2$. Along a path of $\ell$ edges, colors must alternate $1, 2, 1, \dots$ or $2, 1, 2, \dots$, so its probability is at most $q(\ell)$ where $q(1) = p_1 p_2$, $q(2) = p_1 p_2(p_1 + p_2)$, and $q(\ell) \le (p_1 p_2)^2$ for $\ell \ge 3$. Summing over the finitely many partitions gives at most $R! \sum \prod_{j=1}^c (n q(\ell_j)) = o(1)$, since $n q(1) = O(1)$ and $n q(\ell) = o(1)$ for $\ell \ge 2$.

Fix $k = (k_1, \dots, k_{2M}) \in \mathbb{Z}_{\ge 0}^{2M}$. For every $z \in \mathbb{Z}_{\ge 0}^{2M}$ and every integer $R \ge 0$, define
$$
S_R(z; k) := \sum_{r=0}^R (-1)^r \sum_{\substack{r_1, \dots, r_{2M} \ge 0 \\ r_1 + \dots + r_{2M} = r}} \prod_{t=1}^{2M} \binom{k_t + r_t}{k_t}\binom{z_t}{k_t + r_t}
= \sum_{r=0}^R (-1)^r \sum_{\substack{r_1, \dots, r_{2M} \ge 0 \\ r_1 + \dots + r_{2M} = r}} \prod_{t=1}^{2M} \frac{(z_t)_{k_t + r_t}}{k_t!\, r_t!}.
$$
If $z_t < k_t$ for some $t$, then $(z_t)_{k_t + r_t} = 0$ for all $r_t \ge 0$, so $S_R(z; k) = 0 = \mathbf{1}_{\{z = k\}}$ for every $R \ge 0$. If $z_t \ge k_t$ for all $t$, then using $\binom{k_t + r_t}{k_t}\binom{z_t}{k_t + r_t} = \binom{z_t}{k_t}\binom{z_t - k_t}{r_t}$ and Vandermonde's identity gives $S_R(z; k) = \bigl(\prod_{t=1}^{2M} \binom{z_t}{k_t}\bigr) \sum_{r=0}^R (-1)^r \binom{s}{r}$ with $s := \sum_{t=1}^{2M}(z_t - k_t) \ge 0$, where $s = 0$ holds if and only if $z = k$ (in which case $\prod_{t=1}^{2M} \binom{z_t}{k_t} = 1$). Since $\sum_{r=0}^{2T+1}(-1)^r\binom{s}{r} \le \mathbf{1}_{\{s = 0\}} \le \sum_{r=0}^{2T}(-1)^r\binom{s}{r}$ for all integers $s, T \ge 0$, multiplying by the nonnegative weight $\prod_{t=1}^{2M}\binom{z_t}{k_t}$ yields $S_{2T+1}(z; k) \le \mathbf{1}_{\{z = k\}} \le S_{2T}(z; k)$ for every $z \in \mathbb{Z}_{\ge 0}^{2M}$ and $T \ge 0$. Substituting $z = Z_n$, taking expectations, and applying the falling-factorial moment convergence $\mathbb{E}[\prod_{t=1}^{2M}(Z_{n, t})_{k_t + r_t}] \to \mu_M^{\sum (k_t + r_t)}$ together with the multinomial theorem gives, for every fixed $R \ge 0$,
$$
\lim_{n \to \infty} \mathbb{E}\bigl[S_R(Z_n; k)\bigr]
= \left(\prod_{t=1}^{2M} \frac{\mu_M^{k_t}}{k_t!}\right) \sum_{r=0}^R \frac{(-2M \mu_M)^r}{r!}.
$$
Passing to $n \to \infty$ in $\mathbb{E}[S_{2T+1}(Z_n; k)] \le \mathbb{P}(Z_n = k) \le \mathbb{E}[S_{2T}(Z_n; k)]$ and then letting $T \to \infty$ yields $\mathbb{P}(Z_n = k) \to \bigl(\prod_{t=1}^{2M} \frac{\mu_M^{k_t}}{k_t!}\bigr) e^{-2M\mu_M} = \mathbb{P}(Z = k)$ for every $k \in \mathbb{Z}_{\ge 0}^{2M}$, hence $d_{\mathrm{TV}}(Z_n, Z) \to 0$ by Scheffé's lemma.

*Conclusion.* Let $A_M \subset \mathbb{Z}_{\ge 0}^{2M}$ be the set of vectors $z = (n_1^+, n_1^-, \dots, n_M^+, n_M^-)$ with $(n_a^+ + n_a^-) + (n_{a+1}^+ + n_{a+1}^-) \le 1$ for all $a \in \mathbb{Z}/M\mathbb{Z}$. Define $g_M : \mathbb{Z}_{\ge 0}^{2M} \to [0, 1]$ by applying the spike-free mark rule to the points $(a - 1)/M$ when $z \in A_M$, and setting $g_M(z) := 0$ when $z \notin A_M$. We have $\mathbb{P}(Z \notin A_M) \le M \cdot \frac{(4\lambda/M)^2}{2} = \frac{8\lambda^2}{M}$. On $\{Z_n \in A_M\}$, for large $n$ we have $E_2(1/(2M))$ and $|\Delta_{\max}(X)/n - g_M(Z_n)| \le 1/M$; similarly $|L_{\lambda, 0} - g_M(Z)| \le 1/M$ on $\{Z \in A_M\}$. Taking $\varepsilon = 1/(10 M)$ and using Theorem 1 and (6.1), on $E_1 \cap E_3(\varepsilon) \cap \{Z_n \in A_M\}$ we have $|Y_n - g_M(Z_n)| \le 2/M$ for all large $n$. Thus for every $x \in \mathbb{R}$, letting $n \to \infty$ gives
$$
\mathbb{P}(L_{\lambda, 0} \le x - 3/M) - \frac{16\lambda^2}{M} \le \liminf_{n \to \infty} \mathbb{P}(Y_n \le x) \le \limsup_{n \to \infty} \mathbb{P}(Y_n \le x) \le \mathbb{P}(L_{\lambda, 0} \le x + 3/M) + \frac{16\lambda^2}{M}.
$$
Letting $M \to \infty$ yields $\mathbb{P}(Y_n \le x) \to \mathbb{P}(L_{\lambda, 0} \le x)$ at every continuity point $x$ of $L_{\lambda, 0}$. $\square$

### 6.2 Two-dense-color step-and-spike regime: $p_0 \to q_0 > 0$, $p_1 \to q_1 > 0$, $n p_2 \to c_2 \in [0, \infty)$

**Proposition 6.2.** *Suppose $p_{n,0} \to q_0 \in (0, 1)$, $p_{n,1} \to q_1 \in (0, 1)$ (with $q_0 + q_1 = 1$), and $n p_{n,2} \to c_2 \in [0, \infty)$. Put $\lambda := q_0 q_1 c_2 \in [0, \infty)$ and $\mu := q_1^2 c_2 \in [0, \infty)$. Then $Y_n \Longrightarrow L_{\lambda, \mu}$.*

*Proof.* Let $S_2 := \{i \in \mathbb{Z}/n\mathbb{Z} : X_i = 2\}$ and $N_2 := |S_2| \sim \operatorname{Binomial}(n, p_2)$. Note that $p_2 \to 0$, so $N_2 \Longrightarrow \operatorname{Poisson}(c_2)$ in total variation. For $\delta \in (0, 1/4)$ and $\varepsilon \in (0, 1/2)$, define two reflection-invariant events on $\Omega_n$:
- $\mathcal{S}_n(\delta)$: every two distinct sites $i, j \in S_2$ satisfy circular distance $d_{\mathrm{circ}}(i, j) > \delta n$ (in particular $> 3$ for $\delta n > 3$).
- $\mathcal{D}_n(\varepsilon)$: every cyclic arc of $\lfloor \varepsilon n \rfloor$ consecutive sites contains at least one site of color $0$ and at least one site of color $1$.

Set $\mathcal{E}_n(\delta, \varepsilon) := \mathcal{S}_n(\delta) \cap \mathcal{D}_n(\varepsilon)$.

*Case $c_2 = 0$ ($\lambda = \mu = 0$).* Then $\mathbb{P}(N_2 = 0) = (1 - p_2)^n \to 1$. On $\{N_2 = 0\}$, only colors $0$ and $1$ appear, so $W(X) = 0$ and up to an additive constant every $0$ has height $0$ and every $1$ has height $+1$. For any fixed $\varepsilon \in (0, 1/2)$ and $n \ge 2/\varepsilon$, Lemma 0.1 gives $\mathbb{P}(\mathcal{D}_n(\varepsilon)^c) \le K((1 - p_0)^L + (1 - p_1)^L) \to 0$ (since $p_0 \to q_0 > 0, p_1 \to q_1 > 0$). On $\{N_2 = 0\} \cap \mathcal{D}_n(\varepsilon)$, the global maxima of $h$ (the sites of color $1$) have consecutive gaps at most $\varepsilon n$, so $Y_n \le \varepsilon$ by Theorem 1. Hence $Y_n \xrightarrow{p} 0 = L_{0, 0}$.

*Case $c_2 > 0$.* On the event $\mathcal{S}_n(\delta)$ (with $\delta n > 3$), every site $m \in S_2$ has neighbors $X_{m-1}, X_{m+1} \in \{0, 1\}$ and carries one of four local patterns:
- $(1, 2, 0)$: $+1$ mark (height increments $+1, +1$, lifting plateau level by $+3$);
- $(0, 2, 1)$: $-1$ mark (height increments $-1, -1$, lowering plateau level by $-3$);
- $(1, 2, 1)$: $*$ spike (height increments $+1, -1$, net plateau change $0$, local peak $3M + 2$);
- $(0, 2, 0)$: dip (height increments $-1, +1$, net plateau change $0$, local valley $3M - 1$).

Let $L_{\mathrm{mark}}(X) \in [0, 1]$ be the exact step-and-spike functional of `target.md` applied to the finite marked point set $\{(m/n, \mathrm{type}(m)) : m \in S_2,\; \mathrm{type}(m) \in \{+1, -1, *\}\} \subset \mathbb{T} \times \{+1, -1, *\}$ whenever all sites of $S_2$ have pairwise circular distance $\ge 3$ (and set $L_{\mathrm{mark}}(X) := 0$ otherwise).

*Deterministic sandwich on $\mathcal{E}_n(\delta, \varepsilon)$.* Assume $0 < \delta < 1/4$, $0 < \varepsilon < \delta/4$, and $n > 10/\varepsilon$, and suppose $X \in \mathcal{E}_n(\delta, \varepsilon)$. Under spatial reflection $(RX)_i = x_{-i \bmod n}$, $(1, 2, 0)$ and $(0, 2, 1)$ swap while $(1, 2, 1)$ and $(0, 2, 0)$ are invariant, $\mathcal{E}_n(\delta, \varepsilon)$ is preserved, and the winding number $W(X) = 3(K_+ - K_-)$ negates while $L_{\mathrm{mark}}(X)$ is unchanged. Thus we may replace $X$ by $\tilde{X}$ and assume $W(\tilde{X}) \ge 0$. Shift $h$ by a constant so that on each plateau (between consecutive sites of $S_2$) of macro-level $M \in \mathbb{Z}$, every $0$ has height $3M$ and every $1$ has height $3M + 1$.
- *Lower bound:* If $L_{\mathrm{mark}}(X) = 0$, $D(h) \ge 0$ trivially. If $L_{\mathrm{mark}}(X)$ is achieved by a $-1$ mark $m$ ($021$ at level $M \to M - 1$) stopping at a $+1$ mark $m^*$ ($120$ at level $M - 1 \to M$) at clockwise distance $\Delta$, then $h(m - 1) = 3M$, $d_{m-1} = -1$, $h(j) \le 3(M - 1) + 2 = 3M - 1 < 3M$ for all $m \le j \le m^*$ (even at spikes on level $M - 1$), and $h(m^* + 1) = 3M$, so $k(m - 1) = \Delta + 2 > \Delta$. If $L_{\mathrm{mark}}(X)$ is achieved by a $*$ spike $m$ ($121$ at level $M$) stopping at another $*$ spike $m^*$ (level $M$), at a $+1$ mark $m^*$ (level $M \to M + 1$, where $h(m^*) = 3M + 2$), or at $m + n$ (when $W = 0$), at clockwise distance $\Delta$, then $h(m) = 3M + 2$, $d_m = -1$, $h(j) \le 3M + 1$ for $m < j < m + \Delta$, and $h(m + \Delta) = 3M + 2$, so $k(m) = \Delta$. Thus $D(h) \ge n L_{\mathrm{mark}}(X)$ in all cases.
- *Upper bound:* Consider any down-step $d_i = -1$ at plateau level $M$:
  1. If $i$ is a $*$ spike ($121$), then $k(i) = \Delta(i) \le n L_{\mathrm{mark}}(X)$ as above.
  2. If $i \in \{m - 1, m\}$ for a $-1$ mark $m$ ($021$) stopping at $m^* = m + \Delta(m)$, then $k(m - 1) = \Delta(m) + 2$ and $k(m) \le \Delta(m)$ (since $h(m) = h(m^*) = 3M - 1$).
  3. If $i = m - 1$ for a dip $m$ ($020$), then $h(m - 1) = h(m + 1) = 3M$, so $k(i) = 2$.
  4. Otherwise $i$ is an interior plateau down-step $(X_i, X_{i+1}) = (1, 0)$ with $h(i) = 3M + 1$. Let $m_a > i$ be the first site of $S_2 + n\mathbb{Z}$ strictly after $i$ (if $S_2 \ne \emptyset$). If none exists or $m_a - i > \lfloor \varepsilon n \rfloor + 1$, $\mathcal{D}_n(\varepsilon)$ yields a $1$ in $[i + 1, i + \lfloor \varepsilon n \rfloor]$ at level $M$, giving $k(i) \le \varepsilon n$. If $m_a - i \le \lfloor \varepsilon n \rfloor + 1$:
     - if $m_a$ is a $+1$ mark ($120$) or $*$ spike ($121$), then $X_{m_a - 1} = 1$ (and $m_a - 1 > i + 1 > i$ since $X_{i+1} = 0$), giving $h(m_a - 1) = 3M + 1$ and $k(i) \le \varepsilon n$;
     - if $m_a$ is a dip ($020$), then since $0 < \delta < 1/4$ and $\lfloor \varepsilon n \rfloor < \delta n < n/4$, the next site of $S_2 + n\mathbb{Z}$ strictly after $m_a$ lies at distance $> \delta n > \lfloor \varepsilon n \rfloor$ (including $m_a + n$ when $|S_2| = 1$), so $[m_a + 1, m_a + \lfloor \varepsilon n \rfloor]$ avoids $S_2 + n\mathbb{Z}$ and stays on the plateau at level $M$, where $\mathcal{D}_n(\varepsilon)$ yields a $1$, giving $k(i) \le 2\varepsilon n + 1$;
     - if $m_a$ is a $-1$ mark ($021$) stopping at $m_a^* = m_a + \Delta(m_a)$, then likewise $[m_a^* + 1, m_a^* + \lfloor \varepsilon n \rfloor]$ avoids $S_2 + n\mathbb{Z}$ and stays on the plateau after $m_a^*$ at level $M$, where $\mathcal{D}_n(\varepsilon)$ yields a $1$ at height $3M + 1$, giving $k(i) \le (m_a - i) + \Delta(m_a) + \varepsilon n \le n L_{\mathrm{mark}}(X) + 2\varepsilon n + 1$.

Combining both bounds with Theorem 1 ($D(h)/n - 2/n \le Y_n \le \min(1, D(h)/n)$) yields, on $\mathcal{E}_n(\delta, \varepsilon)$,
$$
L_{\mathrm{mark}}(X) - \frac{2}{n} \le Y_n \le \min\!\left(1,\; L_{\mathrm{mark}}(X) + 2\varepsilon + \frac{2}{n}\right). \tag{6.2}
$$

*Coupling $L_{\mathrm{mark}}(X)$ to $L_{\lambda, \mu}$.* Since $p_2 \to 0$ and $n p_2 \to c_2 > 0$, we have $0 < p_2 < 1$ for all sufficiently large $n$ (say $n \ge N_1$); restrict to this tail $n \ge N_1$ below, so that $(q_0^{(n)}, q_1^{(n)}) := \bigl(\frac{p_0}{1 - p_2}, \frac{p_1}{1 - p_2}\bigr)$ is well-defined with $q_0^{(n)} + q_1^{(n)} = 1$ and $(q_0^{(n)}, q_1^{(n)}) \to (q_0, q_1)$. For every integer $k \ge 0$ with $3k \le n$ (which holds for all large $n$ at any fixed $k$), the event that $N_2 = k$ and $S_2$ has all pairwise circular distances $\ge 3$ has positive probability; conditioned on this event, the $n - k$ sites outside $S_2$ are i.i.d. in $\{0, 1\}$ with probabilities $(q_0^{(n)}, q_1^{(n)})$. Hence the $2k$ neighbor sites $\{m - 1, m + 1 : m \in S_2\}$ are pairwise distinct and i.i.d. $\operatorname{Bernoulli}(q_1^{(n)})$ in $\{0, 1\}$, so the $k$ neighbor pairs $(X_{m-1}, X_{m+1})$ ($m \in S_2$) are mutually independent and assign marks $+1, -1, *, \mathrm{dip}$ with probabilities $(q_0^{(n)} q_1^{(n)},\, q_0^{(n)} q_1^{(n)},\, (q_1^{(n)})^2,\, (q_0^{(n)})^2) \to (q_0 q_1,\, q_0 q_1,\, q_1^2,\, q_0^2)$.

By Poisson thinning, the limiting triple $(\Pi_+, \Pi_-, \Pi_*)$ of intensities $(\lambda, \lambda, \mu) = (q_0 q_1 c_2, q_0 q_1 c_2, q_1^2 c_2)$ is obtained by generating $N \sim \operatorname{Poisson}(c_2)$ i.i.d. uniform points $U_1, \dots, U_N$ on $\mathbb{T}$, independently generating for each $1 \le r \le N$ an i.i.d. pair $(Y_{r,-}, Y_{r,+})$ of $\operatorname{Bernoulli}(q_1)$ variables in $\{0, 1\}$ to assign marks $(1, 0) \mapsto +1$, $(0, 1) \mapsto -1$, $(1, 1) \mapsto *$, $(0, 0) \mapsto \mathrm{dip}$ (with probabilities $(q_0 q_1, q_0 q_1, q_1^2, q_0^2)$), and discarding dips. For $n \ge N_1$, couple $N_2$ with $N$ so $\mathbb{P}(N_2 \ne N) \to 0$. On $\{N_2 = N = k\}$ (for $0 \le k \le \lfloor n/3 \rfloor$), let $B_{n, k}$ be the event that the snapped sites $\lfloor n U_1 \rfloor, \dots, \lfloor n U_k \rfloor \in \mathbb{Z}/n\mathbb{Z}$ are pairwise at circular distance $\ge 3$; for every fixed $k \ge 0$, $\mathbb{P}(B_{n, k}) \ge 1 - \frac{5}{n}\binom{k}{2} \to 1$ as $n \to \infty$. Writing $M_{n, k}$ for the number of $k$-subsets of $\mathbb{Z}/n\mathbb{Z}$ with pairwise circular distance $\ge 3$, the unconditional probability that $S_2$ has pairwise circular distance $\ge 3$ given $N_2 = k$ is $M_{n, k}/\binom{n}{k} \ge k!\, M_{n, k}/n^k = \mathbb{P}(B_{n, k})$, and conditioned on pairwise distance $\ge 3$ both $S_2$ and $\{\lfloor n U_1 \rfloor, \dots, \lfloor n U_k \rfloor\}$ are uniform over these $M_{n, k}$ subsets. Hence we couple $S_2$ with $\{\lfloor n U_1 \rfloor, \dots, \lfloor n U_k \rfloor\}$ on $\{N_2 = N = k\}$ so that $S_2 = \{\lfloor n U_1 \rfloor, \dots, \lfloor n U_k \rfloor\}$ on the entire event $B_{n, k}$. On $\{N_2 = N = k\} \cap B_{n, k}$, couple each of the $2k$ independent neighbor coordinates $(X_{\lfloor n U_r \rfloor - 1}, X_{\lfloor n U_r \rfloor + 1})$ independently with $(Y_{r,-}, Y_{r,+})$ via the maximal Bernoulli coupling (each single neighbor agrees with probability $1 - |q_1^{(n)} - q_1| = 1 - |q_0^{(n)} - q_0| \in [0, 1]$), so that all $2k$ neighbors—and hence all $k$ labels—agree with conditional probability $(1 - |q_0^{(n)} - q_0|)^{2k} \to 1$ as $n \to \infty$ (and generate the remaining $n - 3k$ sites independently in $\{0, 1\}$ with probabilities $(q_0^{(n)}, q_1^{(n)})$). On this event (which has probability $\to 1$ as $n \to \infty$ by summing over $k \le K$ and letting $K \to \infty$), snapping $U_r \mapsto \lfloor n U_r \rfloor/n$ preserves the exact cyclic order of all marks, the sign of $W$, and every stopping pairing (including full-turn returns of length $1$), while perturbing every non-unit arc length by at most $1/n$. Hence $|L_{\mathrm{mark}}(X) - L_{\lambda, \mu}| \xrightarrow{p} 0$, so $L_{\mathrm{mark}}(X) \Longrightarrow L_{\lambda, \mu}$.

*Conclusion.* For any fixed $\delta \in (0, 1/4)$ and $\varepsilon = \delta/10$:
- $\mathbb{P}(\mathcal{D}_n(\varepsilon)^c) \to 0$ by Lemma 0.1 (since $p_0 \to q_0 > 0, p_1 \to q_1 > 0$).
- $\mathbb{P}(\mathcal{S}_n(\delta)^c) \le \delta n^2 p_2^2 = \delta (n p_2)^2 \to \delta c_2^2$ (since each of the at most $n \lfloor \delta n \rfloor \le \delta n^2$ unordered pairs $\{i, j\} \subset \mathbb{Z}/n\mathbb{Z}$ with $1 \le d_{\mathrm{circ}}(i, j) \le \delta n$ satisfies $X_i = X_j = 2$ with probability $p_2^2$).

Fix any continuity point $x$ of $L_{\lambda, \mu}$ (by Theorem 3(1), every $x \in \mathbb{R} \setminus \{0, 1\}$). For $x < 0$ or $x > 1$, $\mathbb{P}(Y_n \le x) = \mathbb{P}(L_{\lambda, \mu} \le x)$ trivially. For $x \in (0, 1)$, choose $\delta > 0$ small enough that $3\varepsilon < \min(x, 1 - x)$. By (6.2), for all large $n$,
$$
\mathbb{P}(L_{\mathrm{mark}}(X) \le x - 3\varepsilon) - \mathbb{P}(\mathcal{E}_n(\delta, \varepsilon)^c) \le \mathbb{P}(Y_n \le x) \le \mathbb{P}(L_{\mathrm{mark}}(X) \le x + \varepsilon) + \mathbb{P}(\mathcal{E}_n(\delta, \varepsilon)^c).
$$
Letting $n \to \infty$ (via $L_{\mathrm{mark}}(X) \Longrightarrow L_{\lambda, \mu}$) and then $\delta \downarrow 0$ (using continuity of $L_{\lambda, \mu}$ at $x \in (0, 1)$) gives $\mathbb{P}(Y_n \le x) \to \mathbb{P}(L_{\lambda, \mu} \le x)$. Thus $Y_n \Longrightarrow L_{\lambda, \mu}$. $\square$

### 6.3 Single-dominant-color zero-winding boundary regimes: $p_0 \to 1$, $p_1 \to 0$, $p_2 \to 0$ with $\min(n p_1, n p_2)$ bounded

**Proposition 6.3.** *Suppose $p_{n,0} \to 1$, $p_{n,1} \to 0$, and $p_{n,2} \to 0$.*
1. *If $n p_{n,1} \to \infty$ and $n p_{n,2} \to c_2 \in [0, \infty)$, then $Y_n \xrightarrow{p} 0 = L_{0, 0}$.*
2. *If $n p_{n,1} \to c_1 \in [0, \infty)$ (with no restriction on $n p_{n,2}$ beyond $p_{n,2} \to 0$), then $Y_n \Longrightarrow L_{0, c_1}$.*

*Proof.* In both parts, $n p_1 p_2 \to 0$ (in (1) because $p_1 \to 0$ and $n p_2 \to c_2$; in (2) because $n p_1 \to c_1$ and $p_2 \to 0$). Let $E_{\mathrm{no}}$ be the event that no $(1, 2)$ or $(2, 1)$ edge occurs anywhere on $\mathbb{Z}/n\mathbb{Z}$. By a union bound, $\mathbb{P}(E_{\mathrm{no}}^c) \le 2 n p_1 p_2 \to 0$. On $E_{\mathrm{no}}$, the macro-height decomposition $d_i(X) = \phi(X_{i+1}) - \phi(X_i)$ holds everywhere, so $W(X) = 0$ and (up to an additive constant) $h(i) = \phi(X_i) \in \{-1, 0, 1\}$, where color $1$ has height $+1$, color $0$ has height $0$, and color $2$ has height $-1$.

Let $S_1 := \{i \in \mathbb{Z}/n\mathbb{Z} : X_i = 1\}$ and $N_1 := |S_1| \sim \operatorname{Binomial}(n, p_1)$.
1. Suppose $n p_1 \to \infty$ and $n p_2 \to c_2 < \infty$. Fix $\varepsilon \in (0, 1/2)$ and $n \ge 2/\varepsilon$. By Lemma 0.1 (with $L = \lfloor \varepsilon n/2 \rfloor$ and $K = \lceil n/L \rceil \le 4/\varepsilon + 1$), the event $A_n$ that every block $B_r$ contains a site of color $1$ satisfies $\mathbb{P}(A_n^c) \le K(1 - p_1)^L \le K e^{-p_1 L} \to 0$. On $E_{\mathrm{no}} \cap A_n$, $S_1$ is nonempty, $\mathcal{R}(h) = \{i \in \mathbb{Z} : X_{i \bmod n} = 1\}$, and every consecutive gap of $S_1$ is at most $\varepsilon n$, so $Y_n \le G(h)/n \le \varepsilon$ by Theorem 1. Hence $Y_n \xrightarrow{p} 0 = L_{0, 0}$.

2. Suppose $n p_1 \to c_1 \in [0, \infty)$ and $p_2 \to 0$. Then $N_1 \Longrightarrow \operatorname{Poisson}(c_1)$ in total variation, and since $p_0 \to 1$, we have $p_0 + p_2 > 0$ for all sufficiently large $n$ (restrict to this tail below). On $E_{\mathrm{no}}$:
   - If $N_1 = 0$, only colors $0$ and $2$ appear. When $X$ is identically $2$ (no color $0$ exists), $h$ is constant, so $G(h) = 1$, $\tau(X) = 0$, and $Y_n = 0$. Whenever at least one site has color $0$, the global maxima of $h$ are precisely the sites of color $0$ (height $0$). Fix $\varepsilon \in (0, 1/2)$ and $n \ge 2/\varepsilon$ with $p_0 + p_2 > 0$. Applying Lemma 0.1 (with $L = \lfloor \varepsilon n/2 \rfloor$ and $K = \lceil n/L \rceil \le 4/\varepsilon + 1$), the event that $N_1 = 0$ and some block $B_r$ contains no site of color $0$ requires that $B_r$ consists entirely of color $2$, which has probability at most $K p_2^L \to 0$ (equivalently, conditioned on $N_1 = 0$, the sites are i.i.d. with $\mathbb{P}(X_i = 0 \mid N_1 = 0) = \frac{p_0}{p_0 + p_2} \to 1$, giving conditional probability at most $K(\frac{p_2}{p_0 + p_2})^L \to 0$). On $E_{\mathrm{no}} \cap \{N_1 = 0\}$, either $X$ is identically $2$ (giving $Y_n = 0 \le \varepsilon$) or, whenever every $B_r$ contains a $0$, at least one $0$ exists and consecutive sites of color $0$ have gap at most $\varepsilon n$ (giving $Y_n \le G(h)/n \le \varepsilon$ by Theorem 1). Since $\mathbb{P}(E_{\mathrm{no}}^c) \to 0$, we obtain $Y_n \mathbf{1}_{\{N_1 = 0\}} \xrightarrow{p} 0$.
   - If $N_1 \ge 1$, the global maxima of $h$ are precisely $S_1$, so $G(h)$ is the maximum cyclic gap between consecutive points of $S_1$ (equal to $n$ if $N_1 = 1$), and $Y_n = \frac{2}{n}\lfloor G(h)/2 \rfloor \in [G(h)/n - 1/n,\, G(h)/n]$.

   To couple unconditionally (without conditioning on $E_{\mathrm{no}}$ in advance, which would disturb subset uniformity), first couple $N_1$ with $N_* := |\Pi_*| \sim \operatorname{Poisson}(c_1)$ so $\mathbb{P}(N_1 \ne N_*) \to 0$. Given $N_1 = N_* = k \ge 1$, let $U_1, \dots, U_k$ be the i.i.d. uniform locations of $\Pi_*$ on $\mathbb{T}$, and let $D_{n, k}$ be the event that the snapped sites $\lfloor n U_1 \rfloor, \dots, \lfloor n U_k \rfloor \in \mathbb{Z}/n\mathbb{Z}$ are pairwise distinct; note $\mathbb{P}(D_{n, k}) \ge 1 - \binom{k}{2}/n \to 1$ as $n \to \infty$ for each fixed $k \ge 1$. Conditioned on $D_{n, k}$, $\{\lfloor n U_1 \rfloor, \dots, \lfloor n U_k \rfloor\}$ is uniformly distributed over all $k$-subsets of $\mathbb{Z}/n\mathbb{Z}$, matching the exact unconditional distribution of $S_1$ given $N_1 = k$. Hence we couple $S_1$ with $\{\lfloor n U_1 \rfloor, \dots, \lfloor n U_k \rfloor\}$ so that $S_1 = \{\lfloor n U_1 \rfloor, \dots, \lfloor n U_k \rfloor\}$ on $\{N_1 = N_* = k\} \cap D_{n, k}$, and then generate the remaining sites $(X_i)_{i \notin S_1}$ independently with $\mathbb{P}(X_i = a) = \frac{p_a}{p_0 + p_2}$ ($a \in \{0, 2\}$). Let $G_{\mathrm{coup}} := \{N_1 = N_* = 0\} \cup \bigcup_{k=1}^\infty (\{N_1 = N_* = k\} \cap D_{n, k} \cap \{S_1 = \{\lfloor n U_1 \rfloor, \dots, \lfloor n U_k \rfloor\}\})$, so $\mathbb{P}(G_{\mathrm{coup}}^c) \to 0$ by dominated convergence. Now intersect $G_{\mathrm{coup}}$ with $E_{\mathrm{no}}$ (charging $\mathbb{P}(E_{\mathrm{no}}^c) \le 2 n p_1 p_2 \to 0$): on $G_{\mathrm{coup}} \cap E_{\mathrm{no}} \cap \{N_1 \ge 1\}$, the weak-record set is $S_1 + n\mathbb{Z}$ and snapping $U_r \mapsto \lfloor n U_r \rfloor / n$ preserves cyclic order while moving each point by less than $1/n$, so $|G(h)/n - L_{0, c_1}| \le 1/n$ (and both equal $1$ when $k = 1$), giving $|Y_n - L_{0, c_1}| \le 2/n$. On $G_{\mathrm{coup}} \cap \{N_1 = 0\}$, $N_* = 0$ gives $L_{0, c_1} = 0$, while $Y_n \mathbf{1}_{\{N_1 = 0\}} \xrightarrow{p} 0$. Combining both pieces with $\mathbb{P}(G_{\mathrm{coup}}^c) + \mathbb{P}(E_{\mathrm{no}}^c) \to 0$ yields $|Y_n - L_{0, c_1}| \xrightarrow{p} 0$, hence $Y_n \Longrightarrow L_{0, c_1}$. $\square$

---

## 7. Unconditional Convergence Law, Complete Realization, and Sharp Dichotomies (Proof of Theorem 2(2)–(3))

### 7.1 Asymptotic vanishing of the $1/2$-threshold jump in $Z_n$ and the Key Engine

**Lemma 7.1 (Key Engine).** *For every sequence of probability triples $(p^{(n)})_{n \ge 3}$ on $\{0, 1, 2\}$ and every $z \in \overline{\mathbb{D}^2}$, if $Z_n \to z$ in $\overline{\mathbb{D}^2}$, then $Y_n \Longrightarrow L(z)$.*

*Proof.* Since $Y_n \in [0, 1]$ is tight, it suffices to show that every subsequence of $(n)$ has a further subsequence along which $Y_n \Longrightarrow L(z)$. Fix any subsequence of $(n)$. Passing to a further subsequence (still denoted $n$), by compactness of $\Delta_2 \times [0, \infty]^4$ we may assume that
$$
\lambda_n \longrightarrow \lambda \in [0, \infty], \qquad p_{n,a} \longrightarrow q_a \in [0, 1], \qquad n p_{n,a} \longrightarrow c_a \in [0, \infty] \qquad (a \in \{0, 1, 2\}).
$$
Notice that $Z_n$ is invariant under cyclic permutation of $(p_{n,0}, p_{n,1}, p_{n,2})$ (as are $\lambda_n$, $Y_n$, and the definition of $L$). We examine all possible limit types of $(\lambda, q_0, q_1, q_2, c_0, c_1, c_2)$:

- **Type 0: $\lambda = \infty$.** Then $|Z_n| = \frac{1}{1 + \lambda_n} \to 0$, so $z = 0$ and $L(z) = \operatorname{Law}(L_\infty)$. By Corollary 3.6 and Proposition 4.3(2), $Y_n \Longrightarrow L_\infty = L(z)$.

- **Type 1: $\lambda < \infty$ and $q_0, q_1, q_2 > 0$.** Impossible, since then $\lambda_n = n p_{n,0} p_{n,1} p_{n,2} \sim n q_0 q_1 q_2 \to \infty$.

- **Type 2: $\lambda < \infty$ and exactly two of $q_0, q_1, q_2$ are strictly positive.** By cyclic symmetry (which leaves $Z_n$ and $Y_n$ unchanged), relabel colors so $q_0 > 0$, $q_1 > 0$, and $q_2 = 0$ (with $q_0 + q_1 = 1$). Since $n p_{n,2} = \lambda_n / (p_{n,0} p_{n,1}) \to \lambda/(q_0 q_1) < \infty$, we have $c_2 = \lambda/(q_0 q_1) \in [0, \infty)$. Put $\mu := q_1^2 c_2 \in [0, \infty)$, and examine the three cyclic spike intensities $u_a(n) = n p_{n,a}^2 p_{n,a+1} \mathbf{1}_{\{p_{n,a+1} \le 1/2\}}$:
  - Since $p_{n,2} \to 0$, eventually $p_{n,2} \le 1/2$, so $u_1(n) = n p_{n,1}^2 p_{n,2} \to q_1^2 c_2 = \mu$ and $\frac{u_1(n)}{1 + u_1(n)} \to \frac{\mu}{1 + \mu}$.
  - $0 \le u_2(n) \le n p_{n,2}^2 p_{n,0} = O(1/n) \to 0$, so $\frac{u_2(n)}{1 + u_2(n)} \to 0$.
  - For $u_0(n)$: whenever $p_{n,1} > 1/2$ we have $\frac{u_0(n)}{1 + u_0(n)} = 0$; whenever $p_{n,1} \le 1/2$ we have $u_0(n) = n p_{n,0}^2 p_{n,1} \sim n q_0^2 q_1 \to \infty$, so $\frac{u_0(n)}{1 + u_0(n)} = 1 - O(1/n)$. In both cases $e^{2\pi i u_0(n)/(1 + u_0(n))} \to 1$: although $Z_n$ can jump across $p_{n,1} = 1/2$ at fixed finite $n$, the threshold jump vanishes asymptotically as $n \to \infty$ even if $q_1 = 1/2$ and $p_{n,1}$ oscillates across $1/2$.

  Therefore $Z_n \to \frac{1}{1 + \lambda} e^{2\pi i \mu/(1 + \mu)}$, which equals $z$, so $\lambda(z) = \lambda$, $\mu(z) = \mu$, and $L(z) = \operatorname{Law}(L_{\lambda, \mu})$. By Proposition 6.2, $Y_n \Longrightarrow L_{\lambda, \mu} = L(z)$.

- **Type 3: $\lambda < \infty$ and exactly one of $q_0, q_1, q_2$ is strictly positive.** By cyclic symmetry, relabel colors so $q_0 = 1$, $q_1 = 0$, $q_2 = 0$. For all sufficiently large $n$, we have $p_{n,0} > 1/2$, $p_{n,1} \le 1/2$, and $p_{n,2} \le 1/2$, so:
  - $u_2(n) = 0$;
  - $u_1(n) = n p_{n,1}^2 p_{n,2} = \lambda_n \frac{p_{n,1}}{p_{n,0}} \to 0$;
  - $u_0(n) = n p_{n,0}^2 p_{n,1} \to c_1 \in [0, \infty]$.

  Three subcases arise:
  - *Type 3a: $c_1 = \infty$ and $c_2 = \infty$.* Then $n \min_i p_{n,i} \to \infty$ and $\frac{u_0(n)}{1 + u_0(n)} \to 1 \equiv 0 \pmod{1}$, so $Z_n \to \frac{1}{1 + \lambda}$, giving $L(z) = \operatorname{Law}(L_{\lambda, 0})$. By Proposition 6.1, $Y_n \Longrightarrow L_{\lambda, 0} = L(z)$.
  - *Type 3b: $c_1 = \infty$ and $c_2 < \infty$.* Then $\lambda_n = p_{n,0} p_{n,1} (n p_{n,2}) \to 0$ (so $\lambda = 0$) and $\frac{u_0(n)}{1 + u_0(n)} \to 1 \equiv 0 \pmod{1}$, so $Z_n \to 1$, giving $L(z) = \operatorname{Law}(L_{0, 0}) = \delta_0$. By Proposition 6.3(1), $Y_n \Longrightarrow L_{0, 0} = L(z)$.
  - *Type 3c: $c_1 < \infty$ (with $c_2 \in [0, \infty]$ arbitrary).* Then $\lambda_n = p_{n,0} (n p_{n,1}) p_{n,2} \to 0$ (so $\lambda = 0$) and $\frac{u_0(n)}{1 + u_0(n)} \to \frac{c_1}{1 + c_1}$, so $Z_n \to e^{2\pi i c_1/(1 + c_1)}$, giving $L(z) = \operatorname{Law}(L_{0, c_1})$. By Proposition 6.3(2), $Y_n \Longrightarrow L_{0, c_1} = L(z)$.

In every case $Y_n \Longrightarrow L(z)$ along the subsequence, completing the proof. $\square$

### 7.2 Proof of Theorem 2(2) (Complete realization)
Given any $z \in \overline{\mathbb{D}^2}$, we construct an explicit sequence $(p^{(n)})_{n \ge 3}$ with $Z_n \to z$, whence $Y_n \Longrightarrow L(z)$ by Lemma 7.1:
1. **$z = 0$ ($L_\infty$):** Put $p^{(n)} = (1/3, 1/3, 1/3)$ for all $n \ge 3$. Then $\lambda_n = n/27 \to \infty$, so $Z_n \to 0$.
2. **$z \in (0, 1)$ ($\lambda = \lambda(z) > 0$, $\mu = 0$):** Put $p^{(n)} = (1 - 2\sqrt{\lambda/n},\, \sqrt{\lambda/n},\, \sqrt{\lambda/n})$ for $n \ge \max(3, \lceil 9\lambda \rceil)$ (and $(1/3, 1/3, 1/3)$ for smaller $n$). Then $p_{n,0} \to 1$, $n p_{n,1} = n p_{n,2} = \sqrt{\lambda n} \to \infty$, and $\lambda_n \to \lambda$, so $Z_n \to \frac{1}{1 + \lambda} = z$ (Type 3a).
3. **$z \in \overline{\mathbb{D}^2} \setminus \{0\}$ with $\lambda = \lambda(z) > 0$ and $\mu = \mu(z) > 0$:** Put $q_0 = \frac{\lambda}{\lambda + \mu} \in (0, 1)$, $q_1 = \frac{\mu}{\lambda + \mu} \in (0, 1)$, and $c_2 = \frac{(\lambda + \mu)^2}{\mu} > 0$, so $q_0 q_1 c_2 = \lambda$ and $q_1^2 c_2 = \mu$. Define $p^{(n)} = (q_0,\, q_1 - c_2/n,\, c_2/n)$ for all $n \ge \max(3, \lceil 2 c_2/q_1 \rceil)$ (and $(1/3, 1/3, 1/3)$ for smaller $n$). Then $p_{n,0}, p_{n,1}, p_{n,2} > 0$ sum to $1$, and by Type 2 above, $Z_n \to \frac{1}{1 + \lambda} e^{2\pi i \mu/(1 + \mu)} = z$.
4. **$z \in \partial\mathbb{D}^2$ ($\lambda = 0$, $\mu = \mu(z) \in [0, \infty)$):** If $\mu = 0$ ($z = 1$), put $p^{(n)} = (1, 0, 0)$ for all $n \ge 3$ (giving $Z_n = 1$ and $Y_n = 0$). If $\mu > 0$, put $p^{(n)} = (1 - \mu/n,\, \mu/n,\, 0)$ for $n \ge \max(3, \lceil 2\mu \rceil)$ (and $(1, 0, 0)$ for smaller $n$), which gives $\lambda_n = 0$, $u_0(n) \to \mu$, $u_1(n) = u_2(n) = 0$, and $Z_n \to e^{2\pi i \mu/(1 + \mu)} = z$.

This proves Theorem 2(2). $\square$

### 7.3 Proof of Theorem 2(3) (Unconditional equivalence and sharp dichotomies)
Let $(p^{(n)})_{n \ge 3}$ be an arbitrary sequence of probability triples and $\nu \in \mathcal{P}([0, 1])$.

- **($\Leftarrow$)** If $Z_n \to z$ in $\overline{\mathbb{D}^2}$ and $\nu = L(z)$, then $Y_n \Longrightarrow \nu$ by Lemma 7.1.
- **($\Rightarrow$)** Suppose $Y_n \Longrightarrow \nu$. Since $\overline{\mathbb{D}^2}$ is compact, the sequence $(Z_n)$ has at least one limit point in $\overline{\mathbb{D}^2}$. For *every* limit point $z \in \overline{\mathbb{D}^2}$ of $(Z_n)$, choosing a subsequence $Z_{n_k} \to z$ yields $Y_{n_k} \Longrightarrow L(z)$ by Lemma 7.1, whence $L(z) = \nu$ by uniqueness of weak limits. Since $L : \overline{\mathbb{D}^2} \to \mathcal{L}$ is injective (Lemma 5.1), $z = L^{-1}(\nu)$ is the unique limit point of $(Z_n)$ in the compact space $\overline{\mathbb{D}^2}$. Therefore $Z_n \to z$ and $\nu = L(z)$.

In particular, for any sequence $(p^{(n)})$ and any subsequential weak limit $\nu$ of $(Y_n)$, applying the $(\Rightarrow)$ direction to that subsequence shows $\nu \in \mathcal{L}$. We now deduce the three itemized characterizations:

1. **Infinite-winding characterization:** $Y_n \Longrightarrow L_\infty = L(0) \iff Z_n \to 0 \iff |Z_n| = \frac{1}{1 + \lambda_n} \to 0 \iff \lambda_n \to \infty$.

2. **Exact dichotomy for $L_{\lambda, 0}$ ($\lambda \in (0, \infty)$):** Set $z_\lambda := \frac{1}{1 + \lambda} \in (0, 1)$, so $L(z_\lambda) = \operatorname{Law}(L_{\lambda, 0})$. By the main equivalence, $Y_n \Longrightarrow L_{\lambda, 0} \iff Z_n \to z_\lambda \iff \lambda_n \to \lambda$ and $\theta_n \to 0 \pmod{1}$.
   - If $\lambda_n \to \lambda \in (0, \infty)$ and $n \min_i p_{n, i} \to \infty$, then Proposition 6.1 gives $Y_n \Longrightarrow L_{\lambda, 0}$.
   - Conversely, suppose $Y_n \Longrightarrow L_{\lambda, 0}$ (so $\lambda_n \to \lambda > 0$ and $\theta_n \to 0 \pmod{1}$), and suppose for contradiction that $n \min_i p_{n, i} \not\to \infty$. Pass to a subsequence with $n \min_i p_{n, i} \le C < \infty$. After cyclic color rotation (preserving $Z_n$ and $\lambda_n$) and passing to a further subsequence, assume $p_{n, 2} = \min_i p_{n, i}$, $p_{n, a} \to q_a$, and $n p_{n, 2} \to c_2 \in [0, C]$. Because $\lambda_n = (p_{n, 0} p_{n, 1})(n p_{n, 2}) \to \lambda > 0$, we must have $c_2 > 0$ and $q_0 q_1 = \lambda / c_2 > 0$, so $q_0 > 0, q_1 > 0, q_2 = 0$. This places the subsequence in Type 2 with $\mu = q_1^2 c_2 > 0$, whence $\theta_n \to \frac{\mu}{1 + \mu} \in (0, 1)$, contradicting $\theta_n \to 0 \pmod{1}$. Thus $n \min_i p_{n, i} \to \infty$.

3. **Chiral zero-winding boundary ($\lambda = 0$):** Since $L(1) = \operatorname{Law}(L_{0, 0}) = \delta_0$, the main equivalence gives $Y_n \Longrightarrow \delta_0 \iff Z_n \to 1 \iff \lambda_n \to 0$ and $\theta_n \to 0 \pmod{1}$. If $\lambda_n \to 0$ and $n \min_i p_{n, i} \to \infty$, Proposition 6.1 gives $Y_n \Longrightarrow L_{0, 0} = \delta_0$. To see that $n \min_i p_{n, i} \to \infty$ is not necessary, fix any $c > 0$ and consider for $n \ge \max(3, \lceil c \rceil)$:
   - $p^{(n)} = (1 - c/n,\, 0,\, c/n)$: here $\lambda_n = 0$, $u_0(n) = u_1(n) = 0$, and for $n > 2c$ we have $p_{n, 0} = 1 - c/n > 1/2$ so $u_2(n) = 0$. Thus $Z_n = 1$ for all $n > 2c$, whence $Y_n \Longrightarrow L(1) = \delta_0$.
   - $\widetilde{p}^{(n)} = (1 - c/n,\, c/n,\, 0)$: here $\lambda_n = 0$, $u_1(n) = u_2(n) = 0$, and for $n \ge 2c$ we have $p_{n, 1} = c/n \le 1/2$ so $u_0(n) = n(1 - c/n)^2(c/n) \to c$. Thus $Z_n \to e^{2\pi i c/(1 + c)} \ne 1$, whence $Y_n \Longrightarrow L_{0, c} \ne \delta_0$ (with $\mathbb{P}(L_{0, c} = 1) = c e^{-c} > 0$).

This completes the proof of Theorem 2 and of all main theorems. $\square$

*Computational diagnostics.* No theorem above relies on numerical computation.
