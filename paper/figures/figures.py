"""Figures 1 to 6 of the crystals paper. Usage: python figures.py [output folder] [png or pdf]

Figures 4 and 5 read figure_data.npz, which figure_data.py writes. The others are drawn from closed formulas or by hand.
"""
import sys
from pathlib import Path
import numpy as np
import matplotlib
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Circle, Rectangle, FancyArrowPatch

HERE = Path(__file__).parent
BLUE, RED, GREY, PALE, SAND, BROWN, BLACK = "#1F5A93", "#B5472F", "#6B6B6B", "#DCE8F4", "#F3EAD7", "#7A5C2E", "#222222"
STYLE = {"font.family": "sans-serif", "font.sans-serif": ["Arial", "Liberation Sans", "DejaVu Sans"],
         "mathtext.fontset": "stixsans", "font.size": 9, "axes.titlesize": 9, "axes.labelsize": 9,
         "legend.fontsize": 8, "xtick.labelsize": 7.5, "ytick.labelsize": 7.5, "axes.spines.top": False,
         "axes.spines.right": False, "axes.titlelocation": "left", "axes.titlepad": 7, "axes.linewidth": 0.7,
         "xtick.major.width": 0.7, "ytick.major.width": 0.7, "legend.frameon": False,
         "savefig.dpi": 400, "savefig.bbox": "tight", "pdf.fonttype": 42}


def letter(ax, s, dx=0.0, dy=1.0, pad=(-2, 7)):
    ax.annotate(s, (dx, dy), xycoords="axes fraction", xytext=pad, textcoords="offset points",
                fontweight="bold", fontsize=10, ha="right", va="baseline")


def arrow(ax, p, q, color="#333333", lw=1.1, **kw):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=9, color=color, lw=lw,
                                 shrinkA=0, shrinkB=0, **kw))


def figure1():
    """What the theorems say: pieces of the crystal, their common density, the potential."""
    fig = plt.figure(figsize=(6.9, 3.0))
    g = fig.add_gridspec(2, 2, width_ratios=[2.0, 1], wspace=0.14, hspace=0.42)
    a = fig.add_subplot(g[:, 0])
    b = fig.add_subplot(g[0, 1])
    c = fig.add_subplot(g[1, 1], sharex=b)
    rng = np.random.default_rng(4)
    a.set(xlim=(-0.05, 7.35), ylim=(-0.6, 3.05), aspect="equal", anchor="W")
    a.axis("off")
    for l, x0 in ((1, 0.0), (2, 1.45), (3, 3.9)):
        a.add_patch(Rectangle((x0, 0), l, l, fc="white", ec="#222222", lw=1))
        for i in range(1, l):
            a.plot([x0 + i] * 2, [0, l], color="#BBBBBB", lw=0.5)
            a.plot([x0, x0 + l], [i] * 2, color="#BBBBBB", lw=0.5)
        for i in range(l):
            for j in range(l):
                a.plot(x0 + i + 0.3, j + 0.5, "o", ms=5, color="#222222")
                a.plot(x0 + i + 0.76, j + 0.5, "o", ms=3.2, color="#222222")
        kept = []
        while len(kept) < 3 * l * l:                     # electrons that keep their distance
            p = rng.uniform(0.1, l - 0.1, 2)
            nuclei = [np.hypot((p[0] % 1) - 0.3, (p[1] % 1) - 0.5) < 0.25, np.hypot((p[0] % 1) - 0.76, (p[1] % 1) - 0.5) < 0.2]
            if all(np.hypot(*(p - k)) > 0.3 for k in kept) and not any(nuclei):
                kept.append(p)
        k = np.array(kept)
        a.plot(x0 + k[:, 0], k[:, 1], "o", ms=2.8, mfc="white", mec=BLUE, mew=0.9)
        a.text(x0 + l / 2, -0.13, r"$l=%d$" % l, ha="center", va="top", fontsize=8)
    a.text(7.17, 1.5, r"$\cdots$", ha="center", va="center", fontsize=12)
    x = np.linspace(0, 1, 6001)
    per = lambda c: np.abs((x - c + 0.5) % 1 - 0.5)
    n = 0.16 + 0.95 * np.exp(-14 * per(0.3)) + 0.42 * np.exp(-8 * per(0.76))
    b.fill_between(x, 0, n, color=PALE, lw=0)
    b.axhline(n.min(), color=BLUE, lw=0.9, ls=(0, (4, 3)))
    b.plot(x, n, color=BLUE, lw=1.6)
    b.text(0.985, 0.5 * n.min(), r"$\min n>0$", color=BLUE, fontsize=8, ha="right", va="center")
    b.text(0.345, 1.08, "a cusp at each nucleus", color=BLUE, fontsize=8, ha="left", va="center")
    b.set(xlim=(0, 1), ylim=(0, 1.32), yticks=[0], xticks=[0.3, 0.76])
    b.tick_params(labelbottom=False)
    b.set_title(r"A density limit $n$")
    v = -0.055 / np.maximum(per(0.3), 1e-4) - 0.030 / np.maximum(per(0.76), 1e-4) + 0.62
    fermi = 0.43
    for lo, hi in ((-0.96, -0.92), (-0.42, -0.30), (0.08, fermi)):
        c.axhspan(lo, hi, color="#A9C6E2", lw=0)
    c.axhspan(fermi, 0.70, color="#E8E8E8", lw=0)
    c.axhline(fermi, color="#222222", lw=0.8, ls=(0, (4, 3)))
    c.plot(x, np.where(v > -1.3, v, np.nan), color=RED, lw=1.6)
    c.text(1.02, -0.36, "filled\nbands", color=BLUE, fontsize=8, ha="left", va="center", linespacing=1.0)
    c.text(1.02, fermi, "Fermi\nlevel", fontsize=8, ha="left", va="center", linespacing=1.0)
    c.set(ylim=(-1.3, 0.9), yticks=[])
    c.set_xticklabels([r"$R_1$", r"$R_2$"])
    c.set_title(r"Its Kohn–Sham potential $v$")
    left, top = g[:, 0].get_position(fig).x0, g[0, 1].get_position(fig).y1      # the heading of panel a is level with that of panel b
    for text, dx, look in (("Larger and larger pieces", 0, {}), ("a", -2, dict(fontweight="bold", fontsize=10, ha="right"))):
        a.annotate(text, (left, top), xycoords=fig.transFigure, xytext=(dx, 7), textcoords="offset points", **look)
    letter(b, "b"); letter(c, "c")
    return fig


def figure2():
    """Map of the proof."""
    fig, a = plt.subplots(figsize=(6.6, 2.95))
    a.set(xlim=(0, 100), ylim=(0, 47))
    a.axis("off")

    def box(x, y, w, h, title, text, tag, face, edge):
        a.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0,rounding_size=1", fc=face, ec=edge, lw=1))
        a.text(x + 1.4, y + h - 1.8, title, va="top", fontweight="bold")
        a.text(x + 1.4, y + h - 6.3, text, va="top", fontsize=8, linespacing=1.4)
        a.text(x + 1.4, y + 1.5, tag, va="bottom", fontsize=7.5, color=GREY)

    box(0.4, 25.5, 32, 21, "Two derivatives", "Theorem 4, Section 5\nCompare energies when\none electron moves", "Appendices B and C", SAND, BROWN)
    box(0.4, 0.5, 32, 21, "No zeros", "Theorems 5 and 6\nBy thermal motion, Section 6\nBy the other nuclei, Section 7", "Appendices D to H", SAND, BROWN)
    box(46.5, 8.5, 25.5, 21, "A potential exists", "Theorem 3, Section 4\nNo interaction,\nno nuclei, no limit", "Appendix A", PALE, BLUE)
    box(78.3, 8.5, 21.5, 21, "The crystal", "Theorems 1 and 2,\nSection 8\n$v+V\\in L^3$", "", "white", "#222222")
    arrow(a, (32.4, 33), (46.5, 23)); arrow(a, (32.4, 11), (46.5, 15)); arrow(a, (72, 19), (78.3, 19))
    a.plot([32.4, 89], [41, 41], color="#333333", lw=1.1, solid_joinstyle="miter")
    arrow(a, (89, 41), (89, 29.5))
    a.text(43.2, 29.6, r"$\Delta n\in L^2$", ha="center", fontsize=8)
    a.text(40.5, 9.0, r"$\min n>0$", ha="center", fontsize=8)
    a.text(60.7, 42.2, r"the cusp condition, $\Delta n+4Vn\in L^3$", ha="center", va="bottom", fontsize=8)
    return fig


def cube(ax, plane):
    """A small cube in the corner of a panel, with the point or the plane where the orbital has its corner."""
    q = ax.inset_axes([0.80, 0.70, 0.22, 0.34])
    q.set(xlim=(-0.95, 0.95), ylim=(-0.95, 0.95), aspect="equal")
    q.axis("off")
    flat = lambda p: (p[0] + 0.45 * p[1] - 0.225, p[2] + 0.35 * p[1] - 0.175)          # x to the right, y into the page
    corners = [(i, j, k) for i in (-0.5, 0.5) for j in (0, 1) for k in (-0.5, 0.5)]
    if plane:
        q.fill(*zip(*[flat((0, j, k)) for j, k in ((0, -0.5), (1, -0.5), (1, 0.5), (0, 0.5))]), color=BLUE, alpha=0.55, lw=0)
    else:
        q.plot(*flat((0, 0.5, 0)), "o", ms=3.4, color=BLUE)
    for p in corners:
        for r in corners:
            if p < r and sum(u != w for u, w in zip(p, r)) == 1:
                q.plot(*zip(flat(p), flat(r)), color=GREY, lw=0.6, solid_capstyle="round")


def figure3():
    """One electron: a cusp, a zero and a crease in the orbital, and the potential each one forces."""
    x = np.linspace(-3, 3, 3001)
    r = np.maximum(np.abs(x), 1e-3)
    k = 0.45
    psi = [np.exp(-r), r * np.exp(-r) * np.e / 1.25, (k + r) * np.exp(-r)]
    pot = [0.5 - 1 / r, 0.5 - 2 / r + 1 / r ** 2, 0.5 * (r - 2 + k) / (r + k)]
    fig, ax = plt.subplots(2, 3, figsize=(6.6, 3.5), sharex=True,
                           gridspec_kw=dict(hspace=0.12, wspace=0.12, height_ratios=[1, 1.25]))
    names = ["A cusp gives a nucleus", "A zero gives a barrier", "A crease gives a spike"]
    where = ["distance from the nucleus", "distance from the zero", "distance from the plane"]
    marks = [(0.55, -3.0, r"$-1/r$"), (0.62, 2.6, r"$1/r^2$"), (0.22, 2.6, r"$\delta(x_1)$")]
    for j in range(3):
        a, b = ax[:, j]
        a.plot(x, psi[j], color=BLUE, lw=1.7)
        a.set(ylim=(0, 1.12), xlim=(-3.1, 3.1), yticks=[0, 1], title=names[j])
        letter(a, "abc"[j], pad=(-2, 7))
        cube(a, plane=j == 2)
        b.axhline(0, color="#AAAAAA", lw=0.6)
        b.plot(x, np.where(np.abs(pot[j]) < 4.2, pot[j], np.nan), color=RED, lw=1.7)
        b.set(ylim=(-4.2, 4.2), yticks=[-4, 0, 4], xticks=[-2, 0, 2], xlabel=where[j])
        b.text(*marks[j], color=RED)
        if j:
            a.tick_params(labelleft=False); b.tick_params(labelleft=False)
    arrow(ax[1, 2], (0, pot[2][1500]), (0, 4.0), RED, 1.7)
    ax[0, 0].set_ylabel(r"orbital $\sqrt{n}$")
    ax[1, 0].set_ylabel(r"potential $v-e$")
    fig.align_ylabels(ax[:, 0])
    return fig


def figure4(D):
    """Cooling the noninteracting electrons at fixed density."""
    x, n, kt, v, e = (D["cool_" + s] for s in ("x", "n", "kt", "v", "e"))
    X = np.r_[x, 1.0]
    wrap = lambda y: np.r_[y, y[0]]
    col, wid, dash = ["#E2A33B", "#C9632E", "#8C3B5E", "#1F3A6B"], [1.3, 1.3, 1.3, 2.0], ["-", "--", "-.", "-"]
    fig, ax = plt.subplots(1, 3, figsize=(6.6, 2.3), gridspec_kw=dict(wspace=0.42, width_ratios=[1, 1, 1.05]))
    a, b, c = ax
    a.fill_between(X, 0, wrap(n), color=PALE, lw=0)
    a.plot(X, wrap(n), color=BLUE, lw=1.7)
    a.set(xlim=(0, 1), ylim=(0, 7.4), xticks=[0, 0.5, 1], yticks=[0, 3, 6], xlabel="position in the cell",
          ylabel=r"density $n$", title="The density is held fixed")
    for j in range(4):
        b.plot(X, wrap(v[j]), color=col[j], lw=wid[j], ls=dash[j])
        E = np.linspace(-80, 80, 800)
        c.plot(E, 2 / (1 + np.exp(np.clip(E / kt[j], -500, 500))), color=col[j], lw=wid[j], ls=dash[j], label="%g" % kt[j])
    b.set(xlim=(0, 1), ylim=(-82, 42), xticks=[0, 0.5, 1], yticks=[-80, -40, 0, 40], xlabel="position in the cell",
          ylabel=r"potential $v$", title="The potentials settle")
    c.set(xlim=(-80, 80), ylim=(-0.05, 2.12), xticks=[-60, 0, 60], yticks=[0, 1, 2], xlabel="orbital energy",
          ylabel=r"occupation $f$", title="The levels fill or empty")
    c.legend(title="temperature", title_fontsize=8, loc="upper right", bbox_to_anchor=(1.06, 1.04), handlelength=1.9,
             labelspacing=0.25, borderpad=0)
    for q, s in zip(ax, "abc"):
        letter(q, s)
    return fig


def figure5(D):
    """The helium atom near its nucleus."""
    r, n, lap4, v = (D["he_" + s] for s in ("r", "n", "lap4", "v"))
    V = 2 / r
    fig, ax = plt.subplots(1, 3, figsize=(6.6, 2.4), gridspec_kw=dict(wspace=0.36))
    a, b, c = ax
    a.plot(np.r_[0, r], np.r_[D["he_n0"], n], color=BLUE, lw=1.7)
    t = np.linspace(0, 0.25, 10)
    a.plot(t, D["he_n0"] * (1 - 4 * t), color=GREY, lw=1, ls="--")
    a.text(0.30, 2.05, "Kato: the slope\nat the nucleus\n" + r"is $-2Z\,n(0)$", color=GREY, fontsize=8, va="center")
    a.set(xlim=(0, 1.5), ylim=(0, 3.9), xticks=[0, 0.5, 1, 1.5], yticks=[0, 1, 2, 3], ylabel=r"density $n$", title="The density of helium")
    b.plot(r, lap4, color=BLUE, lw=1.4)
    b.plot(r, V, color=GREY, lw=1.4, ls="--")
    b.plot(r, lap4 + V, color=BLACK, lw=2.1)
    b.set_title("Its second derivatives")
    b.text(0.34, 9.0, r"$V=Z/r$", color=GREY, fontsize=8)
    b.text(0.80, 4.6, r"$\Delta n/(4n)+V$", color=BLACK, fontsize=8)
    b.text(0.36, -7.6, r"$\Delta n/(4n)$", color=BLUE, fontsize=8)
    c.plot(r, v, color=RED, lw=1.4)
    c.plot(r, V, color=GREY, lw=1.4, ls="--")
    c.plot(r, v + V, color=BLACK, lw=2.1)
    c.set_title("Its potential")
    c.text(0.34, 9.0, r"$V=Z/r$", color=GREY, fontsize=8)
    c.text(0.03, 3.0, r"$v+V$", color=BLACK, fontsize=8)
    c.text(0.30, -9.0, r"$v$", color=RED, fontsize=8)
    for q in (b, c):
        q.axhline(0, color="#AAAAAA", lw=0.6, zorder=0)
        q.set(xlim=(0, 1.5), ylim=(-20, 20), xticks=[0, 0.5, 1, 1.5], yticks=[-20, -10, 0, 10, 20])
    for q, s in zip(ax, "abc"):
        letter(q, s)
        q.set_xlabel("distance from the nucleus")
    b.set_ylabel("hartree", labelpad=1)
    return fig


def figure6():
    """The contradiction of Section 7 in three pictures, with a graph of the main idea of each step."""
    fig, ax = plt.subplots(2, 3, figsize=(6.8, 4.3), gridspec_kw=dict(hspace=0.12, wspace=0.34, height_ratios=[1.35, 1]))
    G = np.linspace(-2.55, 2.55, 420)
    XX, YY = np.meshgrid(G, G)
    nuclei = [(i, j) for i in range(-2, 3) for j in range(-2, 3) if (i, j) != (0, 0)]
    dist = lambda p: np.hypot(XX - p[0], YY - p[1])
    away = 1 - np.exp(-(dist((0, 0)) / 0.42) ** 2)                       # the others stay away from c
    cloud = [sum(np.exp(-dist(p) / 0.24) for p in nuclei) * away + 0.10 * away]
    cloud.append((0.16 + 0.55 * sum(np.exp(-((dist(p) - 0.33) / 0.15) ** 2) for p in nuclei)) * away
                 * np.prod([1 - np.exp(-(dist(p) / 0.17) ** 2) for p in nuclei], axis=0))
    cmap = matplotlib.colors.LinearSegmentedColormap.from_list("w", ["#FFFFFF", "#A9C6E2", "#5A8DBF"])
    zoom = 9.5                                                           # panel c shows many cells
    titles = ["A zero leaves a state behind", "It avoids every other nucleus", "That costs energy"]
    for j in range(3):
        a = ax[0, j]
        if j < 2:
            a.imshow(cloud[j], extent=(-2.55, 2.55) * 2, origin="lower", cmap=cmap, vmin=0, vmax=0.85, interpolation="bilinear")
            a.plot(*np.array(nuclei).T, "o", ms=3.6, color="#222222")
            a.add_patch(Circle((0, 0), 0.13, fc="white", ec="#222222", lw=1))
        side = 2.55 if j < 2 else zoom
        a.set(xlim=(-side, side), ylim=(-side, side), aspect="equal", xticks=[], yticks=[], title=titles[j])
        for s in a.spines.values():
            s.set_visible(True); s.set_lw(0.6); s.set_color("#888888")
        letter(a, "abc"[j])
    a, b, c = ax[0]
    a.plot(0.40, 0.40, "o", ms=6, color=BLUE, mec="white", mew=0.8)
    arrow(a, (0.34, 0.34), (0.11, 0.11), BLUE, 1.2)
    a.text(-0.17, -0.12, r"$c$", ha="right", va="top")
    b.text(-0.17, -0.12, r"$c$", ha="right", va="top")
    b.text(1.5, 1.5, r"$R$", ha="center", va="center")
    b.plot([1.08, 1.38], [1.08, 1.38], color="#222222", lw=0.7)
    c.set_facecolor("#D5E3F0")
    c.add_patch(Circle((0, 0), 0.9, fc="white", ec="none"))
    for p in ((i, j) for i in range(-9, 10) for j in range(-9, 10) if (i, j) != (0, 0)):
        c.add_patch(Circle(p, 0.24, fc="white", ec="none"))
        c.plot(*p, "o", ms=1.3, mew=0, color="#222222")
    c.add_patch(Circle((0, 0), 0.34, fc="white", ec="#222222", lw=1, zorder=4))
    c.text(-0.45, -0.35, r"$c$", ha="right", va="top", zorder=5)
    for radius in (3.9, 8.7):
        c.add_patch(Circle((0, 0), radius, fc="none", ec="#222222", lw=0.8, ls=(0, (4, 3)), zorder=3))
    for th in np.arange(8) * np.pi / 4 + 0.3:
        p = 6.3 * np.array([np.cos(th), np.sin(th)])
        c.add_patch(Circle(p, 1.95, fc="none", ec=BLUE, lw=1.2, zorder=3))
        q = np.linspace(-0.5, 3.6, 40)
        c.plot(p[0] + 1.1 * np.cos(q), p[1] + 1.1 * np.sin(q), color=BLUE, lw=1.1, zorder=3)
        arrow(c, p + 1.1 * np.array([np.cos(q[-1]), np.sin(q[-1])]), p + 1.1 * np.array([np.cos(4.3), np.sin(4.3)]), BLUE, 0, zorder=3)
    # the main idea of each step
    a, b, c = ax[1]
    t = np.linspace(-1, 1, 801)
    a.plot(t, t, color=BLACK, lw=1.8)
    a.plot(t, t ** 2, color=GREY, lw=1.1, ls="--")
    a.plot(t, t ** 3, color=GREY, lw=1.1, ls=":")
    a.set(xlabel=r"position of the held electron", ylabel=r"$\langle z, F\rangle$")
    a.text(-0.60, -0.93, r"$m=1$", color=BLACK, fontsize=8, ha="left")
    a.text(-0.62, 0.62, r"$m=2$", color=GREY, fontsize=8)
    a.text(0.42, -0.07, r"$m=3$", color=GREY, fontsize=8, va="top")
    b.plot(t, t * np.abs(t) ** 5, color=BLACK, lw=1.8)
    b.plot(t, t ** 6, color=GREY, lw=1.3, ls="--")
    b.text(0.08, -0.42, "the cusp\ngives $t\\;|\\,t\\,|^5$", color=BLACK, fontsize=8, va="top")
    b.text(-0.80, 0.62, r"the rest: $t^6$", color=GREY, fontsize=8)
    b.set(xlabel=r"position $t$ on a line through $R$")
    for q in (a, b):
        q.axhline(0, color="#AAAAAA", lw=0.6, zorder=0); q.axvline(0, color="#AAAAAA", lw=0.6, zorder=0)
        q.set(xlim=(-1, 1), ylim=(-1.1, 1.1), xticks=[0], yticks=[0])
    a.set_xticklabels([r"$c$"]); b.set_xticklabels([r"$R$"])
    h = np.linspace(-1.5, 1.5, 3001)                                     # a line through three nuclei of charge 1, one per unit volume
    s = 0.27
    gain = 2 * np.pi * s ** 2 / 3
    change = gain - sum(np.maximum(1 / np.maximum(np.abs(h - k), 1e-3) - 1 / s, 0) for k in (-1, 0, 1))      # equation (17)
    c.axhline(0, color="#AAAAAA", lw=0.6, zorder=0)
    for k in (-1, 0, 1):
        c.axvspan(k - s, k + s, color="#EEEEEE", lw=0, zorder=-1)
    c.fill_between(h, 0, change, color="#F1D3CA", lw=0)
    c.plot(h, change, color=RED, lw=1.6)
    c.set(xlim=(-1.5, 1.5), ylim=(-1.2, 0.6), xticks=[-1, 0, 1], yticks=[0], xlabel="position along a line",
          ylabel="change in attraction")
    c.set_xticklabels([r"$R$"] * 3)
    return fig


if __name__ == "__main__":
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE
    kind = sys.argv[2] if len(sys.argv) > 2 else "png"
    plt.rcParams.update(STYLE)
    data = np.load(HERE / "figure_data.npz")
    for name, f in {"fig1-theorems": figure1, "fig2-map": figure2, "fig3-one-electron": figure3,
                    "fig4-cooling": lambda: figure4(data), "fig5-helium": lambda: figure5(data),
                    "fig6-contradiction": figure6}.items():
        f().savefig(out / f"{name}.{kind}")
