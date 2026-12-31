"""Standalone exact arithmetic checks for the 3-color cyclic CA phase diagram.

Uses only the Python standard library. Copy into any folder and run
`python3 compute.py` to reproduce every deterministic check and exact
combinatorial identity cited in the paper.
"""

from fractions import Fraction as Q
from math import comb, exp, factorial, floor, pi, sqrt


def step_ca(cfg):
    n = len(cfg)
    return tuple(
        (cfg[i] + 1) % 3
        if cfg[(i - 1) % n] == (cfg[i] + 1) % 3
        or cfg[(i + 1) % n] == (cfg[i] + 1) % 3
        else cfg[i]
        for i in range(n)
    )


def tau_direct(cfg):
    seen, cur, t = {}, tuple(cfg), 0
    while cur not in seen:
        seen[cur] = t
        cur = step_ca(cur)
        t += 1
    return seen[cur]


def height_stats(cfg):
    n = len(cfg)
    d = [((cfg[(i + 1) % n] - cfg[i]) % 3) for i in range(n)]
    d = [-1 if v == 2 else v for v in d]
    w = sum(d)
    if w < 0:
        cfg = tuple(cfg[(-i) % n] for i in range(n))
        d = [((cfg[(i + 1) % n] - cfg[i]) % 3) for i in range(n)]
        d = [-1 if v == 2 else v for v in d]
        w = -w
    h = [0] * (2 * n + 1)
    for i in range(2 * n):
        h[i + 1] = h[i] + d[i % n]
    m0 = max(range(n), key=lambda i: h[i] * n - w * i)
    hs = [0] * (n + 1)
    for k in range(n):
        hs[k + 1] = hs[k] + d[(m0 + k) % n]
    rmax = hs[0]
    recs = []
    for k in range(n + 1):
        if hs[k] >= rmax:
            rmax = hs[k]
            recs.append(k)
    gap = max(recs[j + 1] - recs[j] for j in range(len(recs) - 1))
    d_ret = 0
    for i in range(n):
        if d[i] == -1:
            target = h[i]
            for r in range(1, n + 1):
                if h[i + r] == target:
                    if r > d_ret:
                        d_ret = r
                    break
            else:
                raise AssertionError("Down-step failed to return within n")
    return gap // 2, d_ret // 2, gap, d_ret, w


def check_witness_ring():
    """Concrete n = 11 ring example featured in Section 1."""
    cfg = (0, 2, 1, 0, 0, 1, 2, 0, 2, 0, 0)
    t_dir = tau_direct(cfg)
    t_g, t_d, gap, d_ret, w = height_stats(cfg)
    assert len(cfg) == 11
    assert t_dir == t_g == t_d == 3
    assert gap == d_ret == 7
    assert w == 0
    print(f"Witness ring n=11: tau={t_dir}, G={gap}, D={d_ret}, W={w}")
    return t_dir, gap, d_ret


def check_exhaustive_theorem1():
    """Check both transient formulas and the bound 2*tau <= n in Theorem 1 on all 3^(n-1) words with x_0=0 for n=3..10."""
    total = 0
    hist_10 = [0] * 6
    for n in range(3, 11):
        count_n = 3 ** (n - 1)
        for idx in range(count_n):
            cfg = [0] * n
            v = idx
            for j in range(1, n):
                cfg[j] = v % 3
                v //= 3
            t_dir = tau_direct(cfg)
            t_g, t_d, _, _, _ = height_stats(cfg)
            assert t_dir == t_g == t_d, f"Mismatch at n={n}, cfg={cfg}"
            assert 2 * t_dir <= n
            if n == 10:
                hist_10[t_dir] += 1
            total += 1
    assert total == sum(3 ** (n - 1) for n in range(3, 11)) == 29520
    assert sum(hist_10) == 3 ** 9 == 19683
    print(f"Exhaustive Theorem 1 check n=3..10: {total} words, n=10 hist={hist_10}")
    return total, hist_10


def check_dyck_and_ballot():
    """Exact rational verification of Dyck return counts D(k, j) and Beta cancellation."""
    checked = 0
    for k in range(1, 8):
        counts = {j: 0 for j in range(1, k + 1)}

        def gen(pos, cur, rets):
            if pos == 2 * k:
                if cur == 0:
                    counts[rets] += 1
                return
            if cur + 1 <= 2 * k - pos - 1:
                gen(pos + 1, cur + 1, rets)
            if cur - 1 >= 0:
                gen(pos + 1, cur - 1, rets + (1 if cur - 1 == 0 else 0))

        gen(0, 0, 0)
        for j in range(1, k + 1):
            expected = (j * comb(2 * k - j - 1, k - 1)) // k
            assert counts[j] == expected
            checked += 1

        for x in (Q(1, 5), Q(3, 7), Q(4, 9)):
            lhs = Q(0)
            for j in range(1, k + 1):
                ballot = Q(j * comb(2 * k - j - 1, k - 1), k * comb(2 * k, k))
                beta_d = (
                    Q(factorial(2 * k), factorial(j) * factorial(2 * k - j - 1))
                    * (x ** j)
                    * ((1 - x) ** (2 * k - j - 1))
                )
                lhs += ballot * beta_d
            rhs = k * x * ((1 - x) ** (k - 1))
            assert lhs == rhs
    print(f"Exact Dyck/Beta rational checks passed for k=1..7 ({checked} (k,j) pairs)")
    return checked


def check_beta_stick_moments():
    """Exact rational check of the stick-breaking moment telescoping identity."""
    for k in range(1, 8):
        # E[sum_{j>=1} P_j^k] = (1/2)_{k-1} / (k-1)!
        # Compare the closed form of the telescoped sum with the Beta(1/2, 1/2)
        # moment in exact fractions, using E[P_j^k] = 4^k * ((1/2)_k)^2 / (j)_{2k}
        rf = Q(1)
        for i in range(k):
            rf *= Q(1, 2) + i
        num = (4 ** k) * (rf ** 2)
        # Telescoping sum_{j=1}^\infty 1/(j)_{2k} = 1 / ((2k-1) * (2k-1)!)
        total = num / ((2 * k - 1) * factorial(2 * k - 1))
        # The other side is E[sum P_j^k] = E[P_tilde^(k-1)] where P_tilde ~ Beta(1/2, 1/2):
        # E[B^(k-1)] = prod_{r=0}^{k-2} (1/2 + r) / (1 + r) = (1/2)_{k-1} / (k-1)!
        rf_prev = Q(1)
        for i in range(k - 1):
            rf_prev *= Q(1, 2) + i
        beta_mom = rf_prev / factorial(k - 1)
        assert total == beta_mom, f"Moment mismatch at k={k}: {total} vs {beta_mom}"
    print("Exact Beta(1/2, j/2) stick-breaking moment identity verified for k=1..7")


def check_words_and_pools(top=12):
    """Exact check of the forest count and the pool identities for m <= top."""
    def catalan(j):
        return comb(2 * j, j) // (j + 1)

    # lists[m][w]: number of lists of w blocks with total length m
    lists = [{0: 1}]
    for m in range(1, top + 1):
        row = {}
        for j in range((m + 1) // 2):
            for w, number in lists[m - 2 * j - 1].items():
                row[w + 1] = row.get(w + 1, 0) + number * catalan(j)
        lists.append(row)

    def fac(k, w):
        if k == 0:
            return Q(1, w)
        value = Q(1)
        for i in range(1, k):
            value *= w + i
        return value

    def pool(k, m):
        return sum(number * fac(k, w) for w, number in lists[m].items())

    for m in range(1, top + 1):
        positive = sum(comb(m, up) for up in range(m // 2 + 1, m + 1))
        rooted = sum(
            (2 * j + 1) * catalan(j) * sum(lists[m - 2 * j - 1].values())
            for j in range((m + 1) // 2)
        )
        assert positive == rooted == m * pool(0, m)
        r = (m - 1) // 2
        one = Q(comb(2 * r, r)) if m % 2 else Q(comb(m, m // 2), 2)
        assert pool(1, m) == one
        for k in range(4):
            assert m * pool(k, m) == sum(
                (2 * j + 1) * catalan(j) * pool(k + 1, m - 2 * j - 1)
                for j in range((m + 1) // 2)
            )
        for k in range(1, 5):
            assert pool(k + 1, m) == k * sum(
                pool(k, i) * pool(1, m - i) for i in range(m + 1)
            )
    print(f"Exact word count and pool identities verified for m=1..{top}")


def bessel_i1(w, terms=40):
    return sum(((w / 2.0) ** (2 * k + 1)) / (factorial(k) * factorial(k + 1)) for k in range(terms))


def exact_p0(lam, mu):
    return exp(-mu) * (2.0 * exp(-lam) - exp(-2.0 * lam))


def exact_p1(lam, mu, terms=40):
    # Approximate integral_0^1 x e^{-mu x} I_1(2 lam sqrt(1-x))/sqrt(1-x) dx.
    # Only I_1 is evaluated by a truncated power series.
    # Note integral_0^1 x (1-x)^k e^{-mu x} dx = sum_{m>=0} (-mu)^m / m! * (m+1)! k! / (m+k+2)!
    # Use the composite Simpson rule on [0, 1] with 2000 subintervals.
    n_grid = 2000
    h = 1.0 / n_grid
    def integrand(x):
        if x >= 1.0:
            return exp(-mu) * lam
        r = sqrt(1.0 - x)
        return x * exp(-mu * x) * bessel_i1(2.0 * lam * r, terms=terms) / r
    s = integrand(0.0) + integrand(1.0)
    for i in range(1, n_grid):
        s += (4.0 if i % 2 == 1 else 2.0) * integrand(i * h)
    integral = s * h / 3.0
    return exp(-2.0 * lam) * (mu * exp(-mu) + lam * mu * integral)


def exact_f1(lam, mu):
    return lam * exp(-2.0 * lam) * bessel_i1(2.0 * lam) + (2.0 * lam + mu) * exact_p1(lam, mu)


def check_numerical_table():
    """Evaluate benchmark distributional invariants at representative disk points."""
    p0_10 = exact_p0(1.0, 0.0)
    p0_11 = exact_p0(1.0, 1.0)
    p1_11 = exact_p1(1.0, 1.0)
    f1_11 = exact_f1(1.0, 1.0)
    p0_01 = exact_p0(0.0, 1.0)
    p1_01 = exact_p1(0.0, 1.0)
    tail_half = 2.0 / pi
    tail_four_fifths = 1.0 / pi
    assert abs(p0_01 - exp(-1.0)) < 1e-12
    assert abs(p1_01 - exp(-1.0)) < 1e-12
    assert abs(p0_10 - (2.0 * exp(-1.0) - exp(-2.0))) < 1e-12
    assert abs((2.0 / pi) * sqrt((1.0 - 0.8) / 0.8) - tail_four_fifths) < 1e-12
    print(
        f"Benchmark invariants: P(L_{{1,0}}=0)={p0_10:.6f}, "
        f"P(L_{{1,1}}=0)={p0_11:.6f}, P(L_{{1,1}}=1)={p1_11:.6f}, "
        f"f_{{1,1}}(1-)={f1_11:.6f}"
    )
    return {
        "p0_10": p0_10,
        "p0_11": p0_11,
        "p1_11": p1_11,
        "f1_11": f1_11,
        "p0_01": p0_01,
        "p1_01": p1_01,
        "tail_half": tail_half,
        "tail_four_fifths": tail_four_fifths,
    }


def save_results(t_dir, gap, d_ret, total_words, hist_10, dyck_pairs, bench):
    try:
        from ouropen_emit import Emitter
    except ModuleNotFoundError as error:
        if error.name != "ouropen_emit":
            raise
        return
    em = Emitter()
    em.emit("witnesstau", t_dir, note="Exact transient of the n=11 example configuration")
    em.emit("witnessgap", gap, note="Maximal weak-record gap G(h) of the n=11 example")
    em.emit("witnessreturn", d_ret, note="Longest down-step return D(h) of the n=11 example")
    em.emit("exhaustivewords", total_words, note="Total 3^(n-1) words with x_0=0 checked for n=3..10")
    em.emit("n10count", sum(hist_10), note="Number of x_0=0 configurations at n=10")
    em.emit("n10tau0", hist_10[0], note="Count of n=10 (x_0=0) configurations with tau=0")
    em.emit("n10tau5", hist_10[5], note="Count of n=10 (x_0=0) configurations with tau=5")
    em.emit("dyckpairs", dyck_pairs, note="Number of exact (k,j) Dyck return identities verified for k=1..7")
    em.emit("p010", f"{bench['p0_10']:.4f}", note="Atom mass P(L_{1,0}=0) = 2e^{-1} - e^{-2}")
    em.emit("p011", f"{bench['p0_11']:.4f}", note="Atom mass P(L_{1,1}=0) = e^{-1}(2e^{-1} - e^{-2})")
    em.emit("p111", f"{bench['p1_11']:.4f}", note="Atom mass P(L_{1,1}=1) from the Bessel integral")
    em.emit("f111", f"{bench['f1_11']:.4f}", note="Left-limit density f_{1,1}(1-)")
    em.check("theorem1_exhaustive", total_words == 29520)
    em.save()


if __name__ == "__main__":
    t_dir, gap, d_ret = check_witness_ring()
    total_words, hist_10 = check_exhaustive_theorem1()
    dyck_pairs = check_dyck_and_ballot()
    check_beta_stick_moments()
    check_words_and_pools()
    bench = check_numerical_table()
    save_results(t_dir, gap, d_ret, total_words, hist_10, dyck_pairs, bench)
