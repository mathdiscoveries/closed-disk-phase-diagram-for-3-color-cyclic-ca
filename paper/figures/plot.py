"""Generate print-ready figures for the 3-color cyclic CA closed-disk paper.

Produces:
  - figures/hero_closed_disk_limit_laws.png (wide 3-panel page-1 banner, ~3.9:1 aspect ratio, 300 DPI)
  - figures/atoms_and_chiral.png (2-panel body figure: endpoint atoms at 1; chiral and uniform CA simulations, 300 DPI)
"""

import os
from math import exp, factorial, lgamma, log, pi, sqrt
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch
from scipy.integrate import quad
from scipy.special import iv


NAVY = "#1B365D"
GOLD = "#B8860B"
TEAL = "#0E7C7B"
CRIMSON = "#B22222"
SLATE = "#4A5568"
LIGHT_BG = "#F7F9FC"


def exact_p0(lam, mu):
    return exp(-mu) * (2.0 * exp(-lam) - exp(-2.0 * lam))


def exact_p1(lam, mu):
    if lam == 0.0:
        return mu * exp(-mu)
    val, _ = quad(
        lambda x: x * exp(-mu * x) * iv(1, 2.0 * lam * sqrt(1.0 - x)) / sqrt(1.0 - x),
        0.0,
        1.0,
    )
    return exp(-2.0 * lam) * (mu * exp(-mu) + lam * mu * val)


def exact_f1(lam, mu):
    return lam * exp(-2.0 * lam) * iv(1, 2.0 * lam) + (2.0 * lam + mu) * exact_p1(lam, mu)


def cdf_L0_mu(mu, x):
    if mu <= 0.0:
        return 1.0
    total = 1.0
    log_mu = log(mu)
    j = 1
    while j * x < 1.0:
        rem = 1.0 - j * x
        if rem <= 0.0:
            break
        log_term = j * log_mu + (j - 1) * log(rem) - lgamma(j + 1) - mu * j * x
        if log_term > -700.0:
            term = exp(log_term)
            total += (-term if j % 2 == 1 else term)
        j += 1
    return max(0.0, min(1.0, total))


def sim_L_lambda_mu(lam, mu, trials, rng):
    res = np.zeros(trials)
    kps = rng.poisson(lam, size=trials)
    kms = rng.poisson(lam, size=trials)
    kss = rng.poisson(mu, size=trials)
    for t in range(trials):
        kp, km, ks = int(kps[t]), int(kms[t]), int(kss[t])
        if kp < km:
            kp, km = km, kp
        if km == 0 and ks == 0:
            res[t] = 0.0
            continue
        pos = np.concatenate([rng.random(kp), rng.random(km), rng.random(ks)])
        kind = np.concatenate([
            np.ones(kp, dtype=np.int8),
            -np.ones(km, dtype=np.int8),
            np.zeros(ks, dtype=np.int8),
        ])
        order = np.argsort(pos)
        pos, kind = pos[order], kind[order]
        ntot = len(pos)
        max_len = 0.0
        for i in range(ntot):
            if kind[i] == -1:
                s = -1
                j = (i + 1) % ntot
                while s < 0:
                    s += int(kind[j])
                    if s == 0:
                        dist = (pos[j] - pos[i]) % 1.0
                        if dist > max_len:
                            max_len = dist
                        break
                    j = (j + 1) % ntot
            elif kind[i] == 0:
                s = 0
                stopped = False
                for step in range(1, ntot):
                    j = (i + step) % ntot
                    if kind[j] == 0:
                        if s == 0:
                            dist = (pos[j] - pos[i]) % 1.0
                            if dist > max_len:
                                max_len = dist
                            stopped = True
                            break
                    else:
                        s += int(kind[j])
                        if s == 1:
                            dist = (pos[j] - pos[i]) % 1.0
                            if dist > max_len:
                                max_len = dist
                            stopped = True
                            break
                if not stopped:
                    max_len = 1.0
        res[t] = max_len
    return res


def sim_L_infty(trials, rng):
    max_stick = np.zeros(trials)
    rem = np.ones(trials)
    for j in range(1, 90):
        vj = rng.beta(0.5, j / 2.0, size=trials)
        max_stick = np.maximum(max_stick, rem * vj)
        rem *= 1.0 - vj
    return max_stick


def fast_Yn(x):
    n = len(x)
    d = (np.roll(x, -1) - x) % 3
    d = np.where(d == 2, -1, d)
    w = int(np.sum(d))
    if w < 0:
        x = x[::-1]
        d = (np.roll(x, -1) - x) % 3
        d = np.where(d == 2, -1, d)
        w = -w
    h = np.empty(n, dtype=np.int64)
    h[0] = 0
    h[1:] = np.cumsum(d[:-1])
    m0 = int(np.argmax(h * n - w * np.arange(n, dtype=np.int64)))
    d_rot = np.roll(d, -m0)
    hs = np.empty(n + 1, dtype=np.int64)
    hs[0] = 0
    hs[1:] = np.cumsum(d_rot)
    rm = np.maximum.accumulate(hs)
    recs = np.flatnonzero(hs == rm)
    gap = int(np.max(np.diff(recs)))
    return 2.0 * (gap // 2) / n


def make_hero(out_path, rng):
    fig = plt.figure(figsize=(11.2, 2.85), dpi=300, facecolor="white")
    gs = fig.add_gridspec(1, 3, width_ratios=[1.08, 1.18, 1.24], wspace=0.28,
                          left=0.02, right=0.985, top=0.86, bottom=0.16)

    # --- Panel A: Closed-Disk Phase Diagram ---
    ax = fig.add_subplot(gs[0])
    ax.set_aspect("equal")
    ax.set_xlim(-1.32, 1.38)
    ax.set_ylim(-1.22, 1.22)
    ax.axis("off")

    disk = Circle((0, 0), 1.0, facecolor="#EDF3FA", edgecolor=TEAL, linewidth=2.2, zorder=1)
    ax.add_patch(disk)
    for lam, ls in [(0.5, ":"), (1.0, "--"), (2.0, ":")]:
        r = 1.0 / (1.0 + lam)
        ax.add_patch(Circle((0, 0), r, facecolor="none", edgecolor="#9FB3C8",
                            linewidth=0.85, linestyle=ls, zorder=2))
    for mu in [0.5, 1.0, 2.0]:
        ang = 2.0 * pi * (mu / (1.0 + mu))
        ax.plot([0, np.cos(ang)], [0, np.sin(ang)], color="#BCCCDC",
                linewidth=0.75, zorder=2)

    # Spike-free positive real seam (0, 1]
    ax.plot([0.03, 1.0], [0.0, 0.0], color=GOLD, linewidth=2.6, zorder=4)
    # Center z = 0
    ax.scatter([0], [0], s=48, color=CRIMSON, zorder=6)
    # Point z = 1 (delta_0)
    ax.scatter([1], [0], s=42, color=NAVY, zorder=6)
    # Sample interior point (lam=1, mu=1 -> r=0.5, ang=pi)
    ax.scatter([-0.5], [0.0], s=38, color="#2B6CB0", zorder=6)

    ax.text(0.0, 1.11, r"$\partial\mathbb{D}^2$: $\lambda=0$ ($L_{0,\mu}$)",
            ha="center", va="bottom", fontsize=7.8, color=TEAL, fontweight="bold")
    ax.text(0.03, -0.22, r"$z=0$" + "\n" + r"$L_\infty$",
            ha="center", va="top", fontsize=7.5, color=CRIMSON, fontweight="bold")
    ax.text(1.06, 0.03, r"$z=1$" + "\n" + r"$\delta_0$",
            ha="left", va="center", fontsize=7.5, color=NAVY, fontweight="bold")
    ax.text(0.55, 0.13, r"$\mu=0$ ($L_{\lambda,0}$)",
            ha="center", va="bottom", fontsize=7.1, color="#8A6200", fontweight="bold")
    ax.text(-0.52, -0.19, r"$L_{1,1}$", ha="center", va="top",
            fontsize=7.3, color="#2B6CB0", fontweight="bold")
    ax.text(-0.66, 0.50, r"$L_{\lambda,\mu}$", ha="center", va="center",
            fontsize=8.2, color=NAVY, fontweight="bold")
    ax.set_title(r"(a) Closed-disk phase diagram $\overline{\mathbb{D}^2}$",
                 fontsize=8.8, fontweight="bold", color=NAVY, pad=6)

    # --- Panel B: Concrete n=11 Height Lift & Weak Records ---
    ax2 = fig.add_subplot(gs[1])
    cfg = (0, 2, 1, 0, 0, 1, 2, 0, 2, 0, 0)
    n = len(cfg)
    d = [((cfg[(i + 1) % n] - cfg[i]) % 3) for i in range(n)]
    d = [-1 if v == 2 else v for v in d]
    # Lift from site 0 at height 0, the first maximum (site 2 has height -2)
    h = [0] * (n + 1)
    for i in range(n):
        h[i + 1] = h[i] + d[i]
    # Start at the first maximum m0 (here m0 = 0)
    m0 = max(range(n), key=lambda i: h[i])
    d_rot = [d[(m0 + k) % n] for k in range(n)]
    hs = [0] * (n + 1)
    for k in range(n):
        hs[k + 1] = hs[k] + d_rot[k]
    rm = np.maximum.accumulate(hs)
    ks = np.arange(n + 1)
    recs = np.flatnonzero(np.array(hs) == rm)

    ax2.set_facecolor(LIGHT_BG)
    ax2.step(ks, rm, where="post", color=GOLD, linewidth=1.6, linestyle="--",
             label=r"Running max $R(k)$", zorder=2)
    ax2.plot(ks, hs, color=NAVY, linewidth=2.0, marker="o", markersize=4.2,
             label=r"Height lift $h(k)$", zorder=4)
    ax2.scatter(recs, [hs[k] for k in recs], s=46, facecolor="white",
                edgecolor=CRIMSON, linewidth=1.7, zorder=6, label=r"Records $\mathcal{R}(h)$")
    # Highlight the maximal gap G(h) = 7
    gap_idx = int(np.argmax(np.diff(recs)))
    a, b = int(recs[gap_idx]), int(recs[gap_idx + 1])
    ax2.axvspan(a, b, color="#FDE8E8", alpha=0.55, zorder=1)
    ax2.annotate("", xy=(b, 0.42), xytext=(a, 0.42),
                 arrowprops=dict(arrowstyle="<->", color=CRIMSON, lw=1.3))
    ax2.text((a + b) / 2, 0.50, r"$G(h)=7 \;\Rightarrow\; \tau=\lfloor 7/2\rfloor=3$",
             ha="center", va="bottom", fontsize=7.4, color=CRIMSON, fontweight="bold")
    ax2.set_xlim(-0.35, n + 0.35)
    ax2.set_ylim(-3.35, 1.05)
    ax2.set_xticks([0, 2, 4, 6, 8, 10, 11])
    ax2.set_yticks([-3, -2, -1, 0])
    ax2.set_xlabel(r"Site index $k$ along one period ($n=11$)", fontsize=7.8, color=SLATE)
    ax2.set_ylabel(r"Height $h(k)$", fontsize=7.8, color=SLATE)
    ax2.tick_params(labelsize=7.3)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="lower right", fontsize=6.5, frameon=True, facecolor="white", framealpha=0.92)
    ax2.set_title(r"(b) Height lift & record-gap identity (Thm. 1)",
                  fontsize=8.8, fontweight="bold", color=NAVY, pad=6)

    # --- Panel C: Representative Limit CDFs ---
    ax3 = fig.add_subplot(gs[2])
    ax3.set_facecolor(LIGHT_BG)
    xs = np.linspace(0.002, 0.998, 260)

    # L_infty (Monte Carlo for x < 0.5, exact analytic for x >= 0.5)
    s_inf = sim_L_infty(50000, rng)
    cdf_inf = np.array([
        np.mean(s_inf <= x) if x < 0.5 else 1.0 - (2.0 / pi) * sqrt((1.0 - x) / x)
        for x in xs
    ])
    # L_{0, 1.5} exact Poisson mixture of the Stevens formula
    cdf_0_15 = np.array([cdf_L0_mu(1.5, x) for x in xs])
    # L_{1, 0} and L_{1, 1} by Monte Carlo (50,000 samples each)
    s_10 = sim_L_lambda_mu(1.0, 0.0, 50000, rng)
    s_11 = sim_L_lambda_mu(1.0, 1.0, 50000, rng)
    cdf_10 = np.array([np.mean(s_10 <= x) for x in xs])
    cdf_11 = np.array([np.mean(s_11 <= x) for x in xs])

    ax3.plot(xs, cdf_inf, color=CRIMSON, lw=1.9, label=r"$L_\infty$ (center, atomless)")
    ax3.plot(xs, cdf_0_15, color=TEAL, lw=1.8, label=r"$L_{0,\,1.5}$ (boundary)")
    ax3.plot(xs, cdf_10, color=GOLD, lw=1.8, linestyle="--", label=r"$L_{1,0}$ (seam, atom at $0$)")
    ax3.plot(xs, cdf_11, color="#2B6CB0", lw=1.8, linestyle="-.", label=r"$L_{1,1}$ (interior, dual atoms)")

    # Show atom jumps at 0 and 1
    ax3.scatter([0, 0, 0], [exact_p0(0, 1.5), exact_p0(1, 0), exact_p0(1, 1)],
                s=22, color=[TEAL, GOLD, "#2B6CB0"], zorder=6)
    ax3.scatter([1, 1], [1.0 - exact_p1(0, 1.5), 1.0 - exact_p1(1, 1)],
                s=22, facecolor="white", edgecolor=[TEAL, "#2B6CB0"], lw=1.3, zorder=6)

    ax3.set_xlim(-0.02, 1.02)
    ax3.set_ylim(-0.02, 1.04)
    ax3.set_xlabel(r"Rescaled transient $x = 2\tau/n$", fontsize=7.8, color=SLATE)
    ax3.set_ylabel(r"CDF $F(x)$", fontsize=7.8, color=SLATE)
    ax3.tick_params(labelsize=7.3)
    ax3.grid(True, linestyle=":", alpha=0.45)
    ax3.legend(loc="lower right", fontsize=6.6, frameon=True, facecolor="white", framealpha=0.92)
    ax3.set_title("(c) Limit laws across $\\overline{\\mathbb{D}^2}$",
                  fontsize=8.8, fontweight="bold", color=NAVY, pad=6)

    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f"Saved {out_path}")


def make_body_figure(out_path, rng):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.65), dpi=300, facecolor="white")
    fig.subplots_adjust(left=0.075, right=0.98, top=0.88, bottom=0.16, wspace=0.26)

    # --- Panel A: Exact Atom at 1 ---
    ax1.set_facecolor(LIGHT_BG)
    mus = np.linspace(0.0, 5.0, 80)
    colors = [(0.0, TEAL, r"$\lambda=0$"), (0.5, "#2B6CB0", r"$\lambda=0.5$"),
              (1.0, NAVY, r"$\lambda=1$"), (2.0, CRIMSON, r"$\lambda=2$")]
    for lam, col, lbl in colors:
        p1s = [exact_p1(lam, m) for m in mus]
        ax1.plot(mus, p1s, color=col, lw=1.9, label=lbl)
    ax1.set_xlabel(r"Spike rate $\mu$", fontsize=9.0, color=SLATE)
    ax1.set_ylabel(r"Endpoint atom $\mathbb{P}(L_{\lambda,\mu}=1)$", fontsize=9.0, color=SLATE)
    ax1.set_xlim(0, 5.0)
    ax1.set_ylim(0, 0.42)
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="upper right", fontsize=8.0, frameon=True, facecolor="white")
    ax1.set_title(r"(a) Exact Bessel atom at $1$ (vanishes as $\mu\downarrow 0$ and $\mu\to\infty$)",
                  fontsize=9.2, fontweight="bold", color=NAVY, pad=7)

    # --- Panel B: Finite-n CA Simulation vs Exact Limits (incl. Chiral Pair) ---
    ax2.set_facecolor(LIGHT_BG)
    n = 2000
    c = 1.5
    trials = 1500
    xs_emp = np.linspace(0.005, 0.995, 200)

    # Chiral pair
    y_c2 = np.array([fast_Yn(rng.choice(3, size=n, p=(1.0 - c / n, 0.0, c / n))) for _ in range(trials)])
    y_c1 = np.array([fast_Yn(rng.choice(3, size=n, p=(1.0 - c / n, c / n, 0.0))) for _ in range(trials)])
    # Uniform (L_infty)
    y_unif = np.array([fast_Yn(rng.choice(3, size=n)) for _ in range(trials)])

    ax2.plot(xs_emp, [np.mean(y_c2 <= x) for x in xs_emp], color=NAVY, lw=1.9,
             label=r"$p^{(n)}=(1-c/n,0,c/n) \Rightarrow \delta_0$")
    ax2.plot(xs_emp, [cdf_L0_mu(c, x) for x in xs_emp], color=TEAL, lw=2.0,
             label="Exact $L_{0,\\,1.5}$")
    ax2.plot(xs_emp, [np.mean(y_c1 <= x) for x in xs_emp], color=GOLD, lw=1.6, linestyle="--",
             label=r"$\tilde{p}^{(n)}=(1-c/n,c/n,0)$ ($n=2000$)")
    ax2.plot(xs_emp[xs_emp >= 0.5], [1.0 - (2.0 / pi) * sqrt((1.0 - x) / x) for x in xs_emp[xs_emp >= 0.5]],
             color=CRIMSON, lw=2.0, label=r"Exact $L_\infty$ on $[1/2,1]$")
    ax2.plot(xs_emp, [np.mean(y_unif <= x) for x in xs_emp], color="#8B1A1A", lw=1.4, linestyle=":",
             label=r"Uniform $(1/3,1/3,1/3)$ ($n=2000$)")

    ax2.set_xlabel(r"Rescaled transient $x = 2\tau/n$", fontsize=9.0, color=SLATE)
    ax2.set_ylabel(r"CDF $F(x)$", fontsize=9.0, color=SLATE)
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(-0.02, 1.05)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="lower right", fontsize=7.0, frameon=True, facecolor="white", framealpha=0.92)
    ax2.set_title(r"(b) Chiral pair ($c=1.5$) & uniform ring ($n=2000$)",
                  fontsize=9.0, fontweight="bold", color=NAVY, pad=7)

    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    rng = np.random.default_rng(20261229)
    make_hero(os.path.join(here, "hero_closed_disk_limit_laws.png"), rng)
    make_body_figure(os.path.join(here, "atoms_and_chiral.png"), rng)
