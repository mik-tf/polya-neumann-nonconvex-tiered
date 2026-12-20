#!/usr/bin/env python3
"""Generate all 5 publication vector PDF figures for the paper and companion intro.

Figures are drawn at exact 1:1 print width (6.15 in, placed at 0.98\\linewidth ~ 6.14 in
on a 451 pt text block) with >= 9.2 pt matplotlib typography so every label, tick, legend,
and annotation prints at >= 9.0 pt with zero downscaling and zero collisions.
"""
from pathlib import Path
import math
import re
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
INTRO_FIG_DIR = ROOT / "intro" / "figures"
RES_DIR = ROOT / "results"
FIG_DIR.mkdir(parents=True, exist_ok=True)
INTRO_FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10.0,
    "axes.titlesize": 10.4,
    "axes.labelsize": 10.0,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "legend.fontsize": 9.2,
    "axes.linewidth": 0.85,
    "grid.linewidth": 0.45,
    "grid.alpha": 0.35,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "mathtext.fontset": "cm",
})

NAVY = "#1B365D"
TEAL = "#0E7C7B"
CRIMSON = "#B83A4B"
AMBER = "#D97706"
SLATE = "#64748B"
LIGHT_CORAL = "#FCA5A5"
LIGHT_TEAL = "#99F6E4"
LIGHT_AMBER = "#FDE68A"
LIGHT_BLUE = "#BFDBFE"


def p2_fl_rat(x):
    t = 2.0 * np.pi * x
    return (28.0 / 125.0) * (1.0 - np.cos(t)) + (13.0 / 125.0) * (1.0 - np.cos(2.0 * t)) - (24.0 / 125.0) * np.sin(t)


def p3_plus_rat(x):
    t = 2.0 * np.pi * x
    r2 = (12.0 / 25.0 + (7.0 / 25.0) * np.cos(t) + (1.0 / 25.0) * np.cos(2.0 * t)
          - (23.0 / 100.0) * np.sin(t) - (9.0 / 100.0) * np.sin(2.0 * t))
    return (1.0 - np.cos(t)) * r2


def p3_vaaler(x):
    t = 2.0 * np.pi * x
    p0 = 1.0 / (4.0 * np.pi)
    return ((3.0 / 16.0) * (1.0 - np.cos(t)) + (1.0 / 8.0) * (1.0 - np.cos(2.0 * t))
            + (1.0 / 16.0) * (1.0 - np.cos(3.0 * t))
            - (p0 + 3.0 / 16.0) * np.sin(t) - p0 * np.sin(2.0 * t)
            - (p0 - 1.0 / 16.0) * np.sin(3.0 * t))


def parse_c99_results():
    txt = (RES_DIR / "certify_rays_c99.txt").read_text(encoding="utf-8")
    rows = []
    for ln in txt.splitlines():
        m = re.match(r"^([^|]+?)\s+\|\s+grid=.*\|\s+rho1>=([0-9.]+).*4\*L2\(P2fl\)>=([0-9.]+)", ln)
        if m:
            rows.append((m.group(1).strip(), float(m.group(2)), float(m.group(3))))
    return rows


def parse_mc_results():
    txt = (RES_DIR / "verify_rays_tiered.txt").read_text(encoding="utf-8")
    out = {}
    for ln in txt.splitlines():
        m = re.match(r"^([23]D [A-Za-z0-9 .=/-]+?)\s+([0-9.]+)\s+([0-9.]+)\s+([0-9.]+)\s+([0-9.]+)\s+([0-9.]+)\s+\|\s+([0-9.]+)\s+([0-9.]+)\s+([0-9.]+)", ln)
        if m:
            out[m.group(1).strip()] = (float(m.group(7)), float(m.group(8)), float(m.group(9)))
    return out


def parse_bem_results():
    txt = (RES_DIR / "verify_neumann_bem.txt").read_text(encoding="utf-8")
    k60 = []
    ladder = {"Peanut 0.45": [], "4-star 0.25": [], "5-star 0.25": []}
    in_ladder = False
    for ln in txt.splitlines():
        if "BOUNDARY-DISCRETIZATION CONVERGENCE ORDER LADDER" in ln:
            in_ladder = True
            continue
        if not in_ladder:
            m = re.match(
                r"^(Disk|Peanut 0\.30|Peanut 0\.45|4-star 0\.25|5-star 0\.25)\s+60\.300\s+.*?"
                r"([+-]?[0-9.]+e[+-]\d+)\s+([0-9.]+)\s+([0-9.]+)\s+([0-9.]+)\s+",
                ln,
            )
            if m:
                k60.append((m.group(1), float(m.group(3)), float(m.group(4)), float(m.group(5))))
        else:
            m = re.match(r"^(Peanut 0\.45|4-star 0\.25|5-star 0\.25)\s+40\.30\s+(\d+)\s+\d+\s+([0-9.e+-]+)\s+([0-9.e+-]+)\s+(\S+)", ln)
            if m:
                ladder[m.group(1)].append((int(m.group(2)), float(m.group(3)), float(m.group(4)), m.group(5)))
    return k60, ladder


def make_fig1_minorants_and_gaps():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.15, 3.05))
    x = np.linspace(0.0, 0.9995, 1800)
    y_saw = x
    y_p2fl = p2_fl_rat(x)
    y_p3p = p3_plus_rat(x)
    y_v3 = p3_vaaler(x)

    ax1.axhline(0.0, color="#334155", lw=0.8, zorder=3)
    ax1.fill_between(x, 0.0, y_v3, where=(y_v3 < 0.0), color=LIGHT_CORAL, alpha=0.25, zorder=1)
    ax1.fill_between(x, 0.0, y_p3p, color=LIGHT_TEAL, alpha=0.22, zorder=1)
    ax1.plot(x, y_saw, color=NAVY, lw=1.6, zorder=4, label=r"$\{x\}$")
    ax1.plot(x, y_v3, color=CRIMSON, lw=1.4, ls="--", zorder=4, label=r"$P_3^{\mathrm{V}}$ ($3/8$)")
    ax1.plot(x, y_p3p, color=TEAL, lw=1.9, zorder=5, label=r"$P_3^+$ ($17/50$)")
    ax1.plot(x, y_p2fl, color=AMBER, lw=1.55, ls="-.", zorder=5, label=r"$P_2^{\mathrm{fl}}$ ($41/125$)")

    idx_min_v3 = int(np.argmin(y_v3))
    ax1.annotate(r"$\min > -9/100$", xy=(x[idx_min_v3], y_v3[idx_min_v3]),
                 xytext=(0.28, -0.18), fontsize=9.6, color=CRIMSON,
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.95))
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.24, 1.24)
    ax1.set_xlabel(r"$x = \theta/(2\pi)$")
    ax1.set_ylabel("Value")
    ax1.set_title(r"(a) Minorants vs. $\{x\}$")
    ax1.grid(True)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=9.2, handlelength=1.4, labelspacing=0.25)

    t = np.linspace(0.0, 2.0 * np.pi, 1800)
    g3 = t / (2.0 * np.pi) - p3_plus_rat(t / (2.0 * np.pi))
    g2 = t / (2.0 * np.pi) - p2_fl_rat(t / (2.0 * np.pi))

    ax2.axhline(0.0, color="#334155", lw=0.8, zorder=3)
    ax2.fill_between(t, 0.0, g3, color=LIGHT_TEAL, alpha=0.18, zorder=1)
    ax2.plot(t, g3, color=TEAL, lw=1.85, zorder=4, label=r"$g_3$ ($P_3^+$)")
    ax2.plot(t, g2, color=AMBER, lw=1.55, ls="-.", zorder=4, label=r"$g_2$ ($P_2^{\mathrm{fl}}$)")

    a3 = [21.0 / 25.0, 68.0 / 25.0, 17.0 / 4.0]
    a2 = [37.0 / 20.0, 4.0]
    g3_a = [v / (2.0 * np.pi) - p3_plus_rat(v / (2.0 * np.pi)) for v in a3]
    g2_a = [v / (2.0 * np.pi) - p2_fl_rat(v / (2.0 * np.pi)) for v in a2]

    ax2.scatter(a3, g3_a, color=TEAL, s=34, zorder=6, edgecolor="white", linewidth=0.6)
    ax2.scatter(a2, g2_a, color=AMBER, marker="s", s=34, zorder=6, edgecolor="white", linewidth=0.6)

    ax2.annotate(r"$t_1$", xy=(a3[0], g3_a[0] - 0.01), xytext=(0.58, -0.19),
                 fontsize=9.8, color=TEAL, ha="center", arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.95))
    ax2.annotate(r"$s_1$", xy=(a2[0], g2_a[0] - 0.01), xytext=(1.78, -0.19),
                 fontsize=9.8, color=AMBER, ha="center", arrowprops=dict(arrowstyle="->", color=AMBER, lw=0.95))
    ax2.annotate(r"$t_2$", xy=(a3[1], g3_a[1] - 0.01), xytext=(2.85, -0.19),
                 fontsize=9.8, color=TEAL, ha="center", arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.95))
    ax2.annotate(r"$s_2$", xy=(a2[1], g2_a[1] - 0.01), xytext=(3.88, -0.19),
                 fontsize=9.8, color=AMBER, ha="center", arrowprops=dict(arrowstyle="->", color=AMBER, lw=0.95))
    ax2.annotate(r"$t_3$", xy=(a3[2], g3_a[2] - 0.01), xytext=(4.85, -0.19),
                 fontsize=9.8, color=TEAL, ha="center", arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.95))

    ax2.set_xlim(0.0, 2.0 * np.pi)
    ax2.set_ylim(-0.26, 1.15)
    ax2.set_xticks([0, np.pi / 2, np.pi, 3 * np.pi / 2, 2 * np.pi])
    ax2.set_xticklabels([r"$0$", r"$\pi/2$", r"$\pi$", r"$3\pi/2$", r"$2\pi$"])
    ax2.set_xlabel(r"$t = 2\pi x$")
    ax2.set_ylabel(r"Gap $g(t)$")
    ax2.set_title(r"(b) Gaps and anchors")
    ax2.grid(True)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=9.2, handlelength=1.4, labelspacing=0.25)

    fig.tight_layout(pad=0.6)
    fig.savefig(FIG_DIR / "fig1_minorants_and_gaps.pdf")
    plt.close(fig)


def make_fig2_bem_spectrum_convergence():
    k60, ladder = parse_bem_results()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.15, 3.2))

    names = ["Disk", "Pnt 0.30", "Pnt 0.45", "4-star", "5-star"]
    q3p = [r[1] for r in k60]
    p2fl = [r[2] for r in k60]
    v3 = [r[3] for r in k60]
    x = np.arange(len(names))
    w = 0.25

    ax1.axhline(1.0, color=CRIMSON, lw=1.4, ls="--", zorder=4, label="Break-even")
    ax1.bar(x - w, p2fl, width=w, color=AMBER, alpha=0.78, edgecolor=NAVY, linewidth=0.5, zorder=3, label=r"$P_2^{\mathrm{fl}}/B_2$")
    ax1.bar(x, q3p, width=w, color=TEAL, alpha=0.82, edgecolor=NAVY, linewidth=0.5, zorder=3, label=r"$Q_3^+/B_2$")
    ax1.bar(x + w, v3, width=w, color=NAVY, alpha=0.78, edgecolor=NAVY, linewidth=0.5, zorder=3, label=r"$P_3^{\mathrm{V}}/B_2$")
    ax1.set_xticks(x)
    ax1.set_xticklabels(names, fontsize=9.4, rotation=20, ha="right")
    ax1.set_ylim(0.85, 1.72)
    ax1.set_ylabel(r"Trace $/ B_2$")
    ax1.set_title(r"(a) BEM traces ($k = 60.3$)")
    ax1.grid(True, axis="y")
    ax1.legend(loc="upper right", ncol=2, frameon=True, framealpha=0.95, fontsize=9.2, columnspacing=0.6, handlelength=1.2)

    styles = [
        ("Peanut 0.45", TEAL, "o", "-"),
        ("4-star 0.25", AMBER, "s", "--"),
        ("5-star 0.25", NAVY, "^", "-."),
    ]
    for label, col, mk, ls in styles:
        pts = ladder[label]
        ns = [p[0] for p in pts]
        errs = [max(p[1], 1e-16) for p in pts]
        ax2.semilogy(ns, errs, color=col, marker=mk, ls=ls, lw=1.65, ms=4.8, label=label)

    ax2.axhline(1e-14, color=SLATE, lw=0.95, ls=":", zorder=2)
    ax2.text(154, 3.2e-14, "floor", fontsize=9.5, color=SLATE, ha="left")
    ax2.annotate(r"$p = 46.7$", xy=(280, 2.604e-11), xytext=(154, 3.5e-10),
                 fontsize=9.5, color=AMBER, arrowprops=dict(arrowstyle="->", color=AMBER, lw=0.95))
    ax2.annotate(r"$p = 40.6$", xy=(310, 1.938e-9), xytext=(375, 1.2e-7),
                 fontsize=9.5, color=NAVY, arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.95))

    ax2.set_xlim(145, 500)
    ax2.set_ylim(3e-16, 6.0e-2)
    ax2.set_xlabel(r"Nodes $N$ ($k = 40.3$)")
    ax2.set_ylabel(r"$|Q_3^+/B_2 - \mathrm{ref}|$")
    ax2.set_title("(b) Five-level ladder")
    ax2.grid(True, which="major")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=9.2, handlelength=1.4, labelspacing=0.25)

    fig.tight_layout(pad=0.6)
    fig.savefig(FIG_DIR / "fig2_bem_spectrum_convergence.pdf")
    plt.close(fig)


def peanut3d_r(th, eps=0.85):
    return 1.0 + eps * np.cos(2.0 * th)


def starP4_r(th, eps=0.45):
    c = np.cos(th)
    p4 = 0.125 * (35.0 * c**4 - 30.0 * c**2 + 3.0)
    return 1.0 + eps * p4


def make_fig3_certified_nonconvex_shapes():
    c99_rows = parse_c99_results()
    mc_map = parse_mc_results()

    fig, (ax1, ax2, ax3) = plt.subplots(
        1, 3, figsize=(6.15, 3.45), gridspec_kw={"width_ratios": [0.95, 0.85, 1.75]}
    )

    th = np.linspace(0.0, 2.0 * np.pi, 800)

    # Panel (a): 3D Peanut eps = 0.85 alone
    r_p = peanut3d_r(th, 0.85)
    xp, zp = r_p * np.sin(th), r_p * np.cos(th)
    ax1.fill(xp, zp, color=LIGHT_TEAL, alpha=0.25, zorder=1)
    ax1.plot(xp, zp, color=TEAL, lw=1.8, zorder=3)

    t0 = 0.52
    r0 = float(peanut3d_r(t0, 0.85))
    dr0 = -1.70 * math.sin(2.0 * t0)
    px, pz = r0 * math.sin(t0), r0 * math.cos(t0)
    tx = dr0 * math.sin(t0) + r0 * math.cos(t0)
    tz = dr0 * math.cos(t0) - r0 * math.sin(t0)
    tn = math.hypot(tx, tz)
    tx, tz = tx / tn, tz / tn
    nx, nz = tz, -tx
    if nx * px + nz * pz < 0:
        nx, nz = -nx, -nz
    ang = math.radians(36.0)
    vpx = math.cos(ang) * nx + math.sin(ang) * tx
    vpz = math.cos(ang) * nz + math.sin(ang) * tz
    vmx = math.cos(ang) * nx - math.sin(ang) * tx
    vmz = math.cos(ang) * nz - math.sin(ang) * tz
    ax1.scatter([px], [pz], color=NAVY, s=24, zorder=6)
    ax1.annotate("", xy=(px + 0.82 * vpx, pz + 0.82 * vpz), xytext=(px, pz),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.35))
    ax1.annotate("", xy=(px + 0.82 * vmx, pz + 0.82 * vmz), xytext=(px, pz),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.35))
    ax1.text(px + 0.84 * vpx + 0.05, pz + 0.84 * vpz - 0.16, r"$v_+$", fontsize=9.8, color=NAVY)
    ax1.text(px + 0.84 * vmx - 0.42, pz + 0.84 * vmz + 0.05, r"$v_-$", fontsize=9.8, color=NAVY)

    ax1.annotate(r"$0.15$", xy=(0.18, 0.0), xytext=(0.78, 0.0), va="center",
                 fontsize=9.5, color=TEAL, arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.95))
    ax1.set_aspect("equal", "box")
    ax1.set_xlim(-1.25, 2.25)
    ax1.set_ylim(-2.15, 2.28)
    ax1.set_xticks([-1, 0, 1])
    ax1.set_xlabel(r"$\rho$")
    ax1.set_ylabel(r"Axis $z$")
    ax1.set_title("(a) Peanut", fontsize=10.0)
    ax1.grid(True)

    # Panel (b): 3D Star P4 eps = 0.45 alone
    r_s = starP4_r(th, 0.45)
    xs, zs = r_s * np.sin(th), r_s * np.cos(th)
    ax2.fill(xs, zs, color=LIGHT_AMBER, alpha=0.24, zorder=1)
    ax2.plot(xs, zs, color=AMBER, lw=1.8, zorder=3)
    ax2.set_aspect("equal", "box")
    ax2.set_xlim(-1.55, 1.55)
    ax2.set_ylim(-2.15, 2.28)
    ax2.set_xticks([-1, 0, 1])
    ax2.set_yticklabels([])
    ax2.set_xlabel(r"$\rho$")
    ax2.set_title(r"(b) Star $P_4$", fontsize=10.0)
    ax2.grid(True)

    # Panel (c): C99 certified 4*L2(P2fl) lower bounds vs break-even 1.0 and corroborating estimates
    display_labels = [
        "3D Star",
        "3D Pnt",
        "2D 4-star",
        "2D Cass.",
        "2D Pnt",
    ]
    key_order = [
        ("3D Star P4 eps=0.45", "3D Star P4 0.45"),
        ("3D Peanut eps=0.85", "3D Peanut 0.85"),
        ("2D 4-star eps=0.25", "2D 4-star 0.25"),
        ("2D Cassini b/a=1.01", "2D Cassini b/a=1.01"),
        ("2D Peanut eps=0.75", "2D Peanut 0.75"),
    ]
    c99_dict = {r[0]: r[2] for r in c99_rows}
    cert_vals = [c99_dict[k[0]] for k in key_order]
    mc_vals = [mc_map[k[1]][0] for k in key_order]
    y_pos = np.arange(len(display_labels))
    bar_colors = [TEAL, TEAL, SLATE, SLATE, SLATE]

    ax3.axvline(1.0, color=CRIMSON, lw=1.45, ls="--", zorder=4, label="Break-even")
    ax3.barh(y_pos, cert_vals, height=0.52, color=bar_colors, alpha=0.74, edgecolor=NAVY, linewidth=0.6,
             zorder=3, label="C99 bound")
    ax3.scatter(mc_vals, y_pos, color=AMBER, edgecolor=NAVY, linewidth=0.75, s=42, zorder=5,
                label="Estimate")

    for yi, cv in zip(y_pos, cert_vals):
        ax3.text(cv + 0.008, yi - 0.30, f"{cv:.3f}", fontsize=9.2, color=NAVY, va="center")

    ax3.set_yticks(y_pos)
    ax3.set_yticklabels(display_labels, fontsize=9.4)
    ax3.set_ylim(7.15, -0.62)
    ax3.set_xlim(0.94, 1.28)
    ax3.set_xticks([1.0, 1.1, 1.2])
    ax3.set_xticklabels(["1.0", "1.1", "1.2"], fontsize=9.4)
    ax3.set_xlabel(r"Certified $4L_2$", fontsize=9.8)
    ax3.set_title("(c) C99 bounds (>1)", fontsize=10.0)
    ax3.grid(True, axis="x")
    ax3.legend(loc="lower right", frameon=True, framealpha=0.96, fontsize=9.2, handlelength=1.3, labelspacing=0.22)

    fig.tight_layout(pad=0.5)
    fig.savefig(FIG_DIR / "fig3_certified_nonconvex_shapes.pdf")
    plt.close(fig)


# Exact 2D peanut ray tracer for physically authentic specular reflections in Intro Fig 1
def _peanut2d_F(x, y, eps=0.65):
    rad = math.hypot(x, y)
    if rad < 1e-12:
        return -1.0
    cx = x / rad
    return rad - (1.0 + eps * (2.0 * cx * cx - 1.0))


def _peanut2d_normal(x, y, eps=0.65):
    t = math.atan2(y, x)
    rv = 1.0 + eps * math.cos(2.0 * t)
    drv = -2.0 * eps * math.sin(2.0 * t)
    ct, st = math.cos(t), math.sin(t)
    tx = drv * ct - rv * st
    ty = drv * st + rv * ct
    nrm = math.hypot(tx, ty)
    nx, ny = ty / nrm, -tx / nrm
    if nx * x + ny * y < 0:
        nx, ny = -nx, -ny
    return (nx, ny)


def _trace_peanut2d(p0, v0, eps=0.65, max_bounces=6):
    pts = [p0]
    p, v = p0, v0
    for _ in range(max_bounces):
        s_hit = None
        s_min, s_max, steps = 1e-4, 4.5, 2000
        ds = (s_max - s_min) / steps
        sp = s_min
        fp = _peanut2d_F(p[0] + v[0] * sp, p[1] + v[1] * sp, eps)
        for i in range(1, steps + 1):
            sc = s_min + i * ds
            fc = _peanut2d_F(p[0] + v[0] * sc, p[1] + v[1] * sc, eps)
            if fp > 0.0 and fc <= 0.0:
                a, b = sp, sc
                for _it in range(48):
                    m = 0.5 * (a + b)
                    if _peanut2d_F(p[0] + v[0] * m, p[1] + v[1] * m, eps) > 0.0:
                        a = m
                    else:
                        b = m
                s_hit = 0.5 * (a + b)
                break
            sp, fp = sc, fc
        if s_hit is None:
            pts.append((p[0] + v[0] * 0.65, p[1] + v[1] * 0.65))
            break
        p = (p[0] + v[0] * s_hit, p[1] + v[1] * s_hit)
        pts.append(p)
        nx, ny = _peanut2d_normal(p[0], p[1], eps)
        dot = v[0] * nx + v[1] * ny
        v = (v[0] - 2.0 * dot * nx, v[1] - 2.0 * dot * ny)
    return pts


def make_intro_fig1_exterior_neumann_mirror():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.15, 3.15))

    th = np.linspace(0.0, 2.0 * np.pi, 700)
    eps = 0.65
    r = 1.0 + eps * np.cos(2.0 * th)
    x, y = r * np.cos(th), r * np.sin(th)
    ax1.fill(x, y, color=LIGHT_BLUE, alpha=0.25, zorder=1)
    ax1.plot(x, y, color=NAVY, lw=1.85, zorder=3)

    # Exact 1-bounce escaping specular ray on upper-right lobe
    t0 = 0.42
    r0 = 1.0 + eps * math.cos(2.0 * t0)
    px, py = r0 * math.cos(t0), r0 * math.sin(t0)
    nx, ny = _peanut2d_normal(px, py, eps)
    tx, ty = -ny, nx
    ang = math.radians(36.0)
    d1x = math.cos(ang) * nx + math.sin(ang) * tx
    d1y = math.cos(ang) * ny + math.sin(ang) * ty
    d2x = math.cos(ang) * nx - math.sin(ang) * tx
    d2y = math.cos(ang) * ny - math.sin(ang) * ty
    ax1.annotate("", xy=(px, py), xytext=(px + 0.80 * d1x, py + 0.80 * d1y),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.75))
    ax1.annotate("", xy=(px + 0.80 * d2x, py + 0.80 * d2y), xytext=(px, py),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.75))
    ax1.scatter([px], [py], color=TEAL, s=28, zorder=6)
    ax1.text(0.82, 1.38, "Clean 1-bounce\n(both escape)", fontsize=9.6, color=TEAL, ha="right")

    # Exact physically ray-traced 2-bounce specular trajectory inside the lower concave waist
    ang_in = math.radians(60.0)
    v_in = (math.cos(ang_in), math.sin(ang_in))
    p_start = (-0.70, -1.20)
    pts = _trace_peanut2d(p_start, v_in, eps=eps)
    assert len(pts) == 4, f"expected 2 bounces (4 points), got {len(pts)}"
    ax1.annotate("", xy=pts[1], xytext=pts[0], arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.6))
    for i in range(1, len(pts) - 2):
        ax1.plot([pts[i][0], pts[i + 1][0]], [pts[i][1], pts[i + 1][1]], color=AMBER, lw=1.6, zorder=5)
    ax1.annotate("", xy=pts[-1], xytext=pts[-2], arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.6))
    bpts = pts[1:-1]
    ax1.scatter([b[0] for b in bpts], [b[1] for b in bpts], color=AMBER, s=22, zorder=6)
    ax1.text(0.0, -1.80, "Exact 2-bounce ray\n(floor bounded)", fontsize=9.5, color=AMBER, ha="center")

    ax1.set_aspect("equal", "box")
    ax1.set_xlim(-2.05, 2.30)
    ax1.set_ylim(-2.12, 1.92)
    ax1.set_xticks([])
    ax1.set_yticks([])
    ax1.set_title("(a) Pinched drum", fontsize=10.2)

    # Right: punctured smooth non-circular convex domain
    a, b = 1.65, 1.12
    t_c = np.linspace(0.0, 2.0 * np.pi, 500)
    ox = a * np.cos(t_c) + 0.12 * np.cos(2.0 * t_c)
    oy = b * np.sin(t_c)
    ax2.fill(ox, oy, color=LIGHT_TEAL, alpha=0.24, zorder=1)
    ax2.plot(ox, oy, color=TEAL, lw=1.85, zorder=3)

    h1 = Circle((-0.56, 0.12), 0.34, facecolor="white", edgecolor=CRIMSON, lw=1.65, zorder=4)
    h2 = Circle((0.54, -0.18), 0.30, facecolor="white", edgecolor=CRIMSON, lw=1.65, zorder=4)
    ax2.add_patch(h1)
    ax2.add_patch(h2)
    ax2.text(-0.56, 0.12, "H1", fontsize=10.2, color=CRIMSON, ha="center", va="center", zorder=5)
    ax2.text(0.54, -0.18, "H2", fontsize=10.2, color=CRIMSON, ha="center", va="center", zorder=5)
    ax2.text(0.0, 1.50, "Outer surplus > 0", fontsize=10.0, color=TEAL, ha="center")
    ax2.text(0.0, -1.58, "Small holes (net > 0)", fontsize=10.0, color=CRIMSON, ha="center")

    ax2.set_aspect("equal", "box")
    ax2.set_xlim(-2.05, 2.05)
    ax2.set_ylim(-1.95, 1.90)
    ax2.set_xticks([])
    ax2.set_yticks([])
    ax2.set_title("(b) Punctured drum", fontsize=10.2)

    fig.tight_layout(pad=0.9)
    fig.savefig(INTRO_FIG_DIR / "fig1_exterior_neumann_mirror.pdf", bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)


def make_intro_fig2_tiered_minorant_surplus():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.15, 3.05), gridspec_kw={"width_ratios": [1.0, 1.15]})
    x = np.linspace(0.0, 0.9995, 1400)
    ax1.axhline(0.0, color="#334155", lw=0.85, zorder=3)
    ax1.fill_between(x, 0.0, p3_plus_rat(x), color=LIGHT_TEAL, alpha=0.22, zorder=1)
    ax1.plot(x, x, color=NAVY, lw=1.6, label=r"$\{x\}$")
    ax1.plot(x, p3_vaaler(x), color=CRIMSON, lw=1.4, ls="--", label=r"$P_3^{\mathrm{V}}$ (3/8)")
    ax1.plot(x, p3_plus_rat(x), color=TEAL, lw=1.9, label=r"$P_3^+$ (17/50)")
    ax1.plot(x, p2_fl_rat(x), color=AMBER, lw=1.55, ls="-.", label=r"$P_2^{\mathrm{fl}}$ (41/125)")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.16, 1.24)
    ax1.set_xlabel(r"Phase $x = \theta/(2\pi)$")
    ax1.set_ylabel("Filter value")
    ax1.set_title("(a) Smooth filters", fontsize=10.2)
    ax1.grid(True)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=9.2, handlelength=1.4, labelspacing=0.25)

    labels = [
        "3D Peanut",
        "3D Star",
        "Convex (0-PO)",
        "Convex (pos.)",
        "Convex (all d)",
        "Convex (2D)",
    ]
    surpluses = [0.0798, 0.1035, 39.0 / 125.0, 9.0 / 25.0, 0.50, 0.60]
    val_labels = ["+0.080", "+0.104", "+0.312", "+0.360", "+0.500", "+0.600"]
    cols = [AMBER, AMBER, TEAL, TEAL, NAVY, NAVY]
    yp = np.arange(len(labels))
    ax2.barh(yp, surpluses, height=0.58, color=cols, alpha=0.78, edgecolor=NAVY, linewidth=0.55)
    for yi, sv, vl in zip(yp, surpluses, val_labels):
        ax2.text(sv + 0.018, yi, vl, fontsize=9.5, color=NAVY, va="center")
    ax2.set_yticks(yp)
    ax2.set_yticklabels(labels, fontsize=9.5)
    ax2.invert_yaxis()
    ax2.set_xlim(0.0, 0.84)
    ax2.set_xlabel(r"Surplus $c(\Omega)$")
    ax2.set_title("(b) Surpluses (c > 0)", fontsize=10.2)
    ax2.grid(True, axis="x")

    fig.tight_layout(pad=0.55)
    fig.savefig(INTRO_FIG_DIR / "fig2_tiered_minorant_surplus.pdf")
    plt.close(fig)


def main():
    make_fig1_minorants_and_gaps()
    make_fig2_bem_spectrum_convergence()
    make_fig3_certified_nonconvex_shapes()
    make_intro_fig1_exterior_neumann_mirror()
    make_intro_fig2_tiered_minorant_surplus()
    print("Generated all 5 publication vector PDF figures at 1:1 print scale.")


if __name__ == "__main__":
    main()
