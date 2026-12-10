import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import eval_genlaguerre, gammaincc, gamma

BASE = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(BASE, "witness_data_cycle10.json")) as fh:
    wdata = json.load(fh)
with open(os.path.join(BASE, "cycle10_certificates.json")) as fh:
    cdata = json.load(fh)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 7.8,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.9,
})

fig, axes = plt.subplots(2, 2, figsize=(11.8, 8.8), dpi=300)
fig.subplots_adjust(hspace=0.34, wspace=0.28, left=0.08, right=0.97, top=0.93, bottom=0.08)

# ---- Panel A: 2D Physical Coulomb Jellium (d=2, s=1, V=1/r) Log-Error Collapse to A_2 ----
ax = axes[0, 0]
e_a2 = float(cdata["C01_2D_Physical_Coulomb"]["A2_Crystal"][0])
m0_2 = float(cdata["C01_2D_Physical_Coulomb"]["M0_Ewald"][0])
b2_k2 = float(cdata["C01_2D_Physical_Coulomb"]["cases"]["d2_K2"]["bound"][0])
b2_k8 = float(cdata["C01_2D_Physical_Coulomb"]["cases"]["d2_K8"]["bound"][0])
b2_k10 = float(cdata["C01_2D_Physical_Coulomb"]["cases"]["d2_K10"]["bound"][0])

# Include intermediate sweep points + exact certified points
K_vals = [0, 1, 2, 4, 6, 8, 10]
gaps_2d = [
    e_a2 - m0_2,
    e_a2 - (-1.9966206),
    e_a2 - b2_k2,
    e_a2 - (-1.9606342),
    e_a2 - (-1.9605515),
    e_a2 - b2_k8,
    e_a2 - b2_k10,
]
ax.semilogy(K_vals, gaps_2d, "o-", color="#1d4ed8", lw=2.0, ms=5.5, label=r"Self-dual gap $e_{A_2}^{(2,1)} - e_{\mathrm{dual}}^{(2,1,K)}$")
cert_K = [0, 2, 8, 10]
cert_g = [e_a2 - m0_2, e_a2 - b2_k2, e_a2 - b2_k8, e_a2 - b2_k10]
ax.semilogy(cert_K, cert_g, "s", color="#15803d", ms=8.0, zorder=5, label="60-digit certified bounds (C01)")
ax.annotate(r"$K=0$ ($-2.0000$)", xy=(0, cert_g[0]), xytext=(1.1, cert_g[0] * 1.15),
            fontsize=8, arrowprops=dict(arrowstyle="->", lw=0.8, color="#374151"))
ax.annotate(r"$K=2$ (2 rationals, 96.9%)", xy=(2, cert_g[1]), xytext=(3.1, cert_g[1] * 2.2),
            fontsize=8, arrowprops=dict(arrowstyle="->", lw=0.8, color="#15803d"))
ax.annotate(r"$K=10$: $-1.96051696$" "\n" r"($1.17\times 10^{-6}$, 99.997%)",
            xy=(10, cert_g[3]), xytext=(5.2, 1.3e-4),
            fontsize=8, color="#14532d", fontweight="bold",
            arrowprops=dict(arrowstyle="->", lw=0.9, color="#15803d"))
ax.set_xlabel(r"Number of odd Laguerre modes $K$ (max degree $2K-1$)")
ax.set_ylabel(r"Gap to $A_2$ Wigner crystal $e_{A_2}^{(2,1)} - e_{\mathrm{dual}}$")
ax.set_title(r"(A) 2D Physical $1/r$ Electron Gas ($d=2, s=1$): 4.5-Decade Collapse")
ax.set_xlim(-0.5, 10.7)
ax.set_ylim(4e-7, 2e-1)
ax.grid(True, which="both", alpha=0.25)
ax.legend(loc="lower left", framealpha=0.95)

# ---- Panel B: Universal-Optimality Dichotomy Across Self-Dual Dimensions (s = d/2) ----
ax = axes[0, 1]
dims_labels = [
    r"$d=1$" "\n" r"($\mathbb{Z},\; s=\frac{1}{2}$)",
    r"$d=2$" "\n" r"($A_2,\; s=1$)",
    r"$d=8$" "\n" r"($E_8,\; s=4$)",
    r"$d=24$" "\n" r"($\Lambda_{24},\; s=12$)",
    r"$d=3$" "\n" r"(BCC$\equiv$FCC, $\frac{3}{2}$)",
]
pocket_pct = [
    float(cdata["C02_1D_SelfDual_Riesz"]["cases"]["d1_K2"]["gap_closed_pct"][0]),
    float(cdata["C01_2D_Physical_Coulomb"]["cases"]["d2_K2"]["gap_closed_pct"][0]),
    float(cdata["C03_8D_PurePoly_E8"]["cases"]["d8_K2"]["gap_closed_pct"][0]),
    float(cdata["C04_24D_PurePoly_Leech"]["cases"]["d24_K4"]["gap_closed_pct"][0]),
    float(cdata["C05_3D_SelfDual_Transition_and_NoGo"]["dual"]["cases"]["d3_K2"]["gap_closed_pct"][0]),
]
sharp_pct = [
    float(cdata["C02_1D_SelfDual_Riesz"]["cases"]["d1_K6"]["gap_closed_pct"][0]),
    float(cdata["C01_2D_Physical_Coulomb"]["cases"]["d2_K10"]["gap_closed_pct"][0]),
    float(cdata["C03_8D_PurePoly_E8"]["cases"]["d8_K10"]["gap_closed_pct"][0]),
    float(cdata["C04_24D_PurePoly_Leech"]["cases"]["d24_K12"]["gap_closed_pct"][0]),
    float(cdata["C05_3D_SelfDual_Transition_and_NoGo"]["dual"]["cases"]["d3_K10"]["gap_closed_pct"][0]),
]
x_pos = np.arange(len(dims_labels))
w_bar = 0.36
bars1 = ax.bar(x_pos - w_bar / 2, pocket_pct, w_bar, color="#93c5fd", edgecolor="#1e40af", lw=0.9, label="Pocket cert. ($K=2$ or $4$)")
colors_sharp = ["#15803d", "#15803d", "#0f766e", "#0f766e", "#dc2626"]
bars2 = ax.bar(x_pos + w_bar / 2, sharp_pct, w_bar, color=colors_sharp, edgecolor="#111827", lw=0.9, label="Sharp cert. ($K=6$--$12$)")
ax.axhline(100.0, color="#111827", ls="--", lw=1.0, alpha=0.7)
for i, v in enumerate(sharp_pct):
    txt = f"{v:.3f}%" if v > 99.9 else f"{v:.2f}%"
    ax.text(x_pos[i] + w_bar / 2, v + 0.6, txt, ha="center", va="bottom", fontsize=7.6, fontweight="bold",
            color="#991b1b" if i == 4 else "#14532d")
ax.set_xticks(x_pos)
ax.set_xticklabels(dims_labels, fontsize=8.0)
ax.set_ylabel(r"Certified $M=0 \to$ Crystal gap closed (\%)")
ax.set_title(r"(B) Self-Dual Universality Dichotomy ($d\in\{1,2,8,24\}$ vs $d=3$)")
ax.set_ylim(80.0, 104.5)
ax.grid(True, axis="y", alpha=0.25)
ax.legend(loc="lower left", framealpha=0.95)

# ---- Panel C: Exact 3D Riesz BCC <-> FCC Phase Transition at s* = 3/2 ----
ax = axes[1, 0]
def ewald3_diff(s_val):
    a = 1.0 / (4.0 * math.pi)
    rng = np.arange(-5, 6)
    g = np.stack(np.meshgrid(rng, rng, rng, indexing="ij"), axis=-1).reshape(-1, 3)
    g = g[np.any(g != 0, axis=1)]
    bcc_m = g[((g[:, 0] - g[:, 1]) % 2 == 0) & ((g[:, 1] - g[:, 2]) % 2 == 0)]
    fcc_m = g[(g[:, 0] + g[:, 1] + g[:, 2]) % 2 == 0]
    r_b = np.linalg.norm(bcc_m, axis=1) * (2.0 ** (-2.0 / 3.0))
    r_f = np.linalg.norm(fcc_m, axis=1) * (2.0 ** (-1.0 / 3.0))
    # E_BCC - E_FCC = 1/2 * [ sum_{BCC} r^{-s} Q(s/2, pi r^2) - sum_{FCC} r^{-s} Q(s/2, pi r^2)
    #                       + pi^{s-3/2} Gamma((3-s)/2)/Gamma(s/2) * (sum_{FCC} r^{-(3-s)} Q((3-s)/2, pi r^2) - sum_{BCC} ...) ]
    d_real = np.sum((r_b ** (-s_val)) * gammaincc(s_val / 2.0, math.pi * r_b ** 2)) - np.sum((r_f ** (-s_val)) * gammaincc(s_val / 2.0, math.pi * r_f ** 2))
    pref = (math.pi ** (s_val - 1.5)) * gamma((3.0 - s_val) / 2.0) / gamma(s_val / 2.0)
    d_rec = np.sum((r_f ** (-(3.0 - s_val))) * gammaincc((3.0 - s_val) / 2.0, math.pi * r_f ** 2)) - np.sum((r_b ** (-(3.0 - s_val))) * gammaincc((3.0 - s_val) / 2.0, math.pi * r_b ** 2))
    return 0.5 * (d_real + pref * d_rec)

s_grid = np.linspace(0.6, 2.5, 45)
diffs = np.array([ewald3_diff(sv) for sv in s_grid]) * 1e4  # in units of 10^{-4}
ax.axhline(0.0, color="#374151", ls="-", lw=1.0)
ax.axvline(1.5, color="#dc2626", ls="--", lw=1.3, label=r"Exact self-dual transition $s_* = 3/2$")
ax.fill_between(s_grid, diffs, 0, where=(s_grid <= 1.5), color="#dbeafe", alpha=0.65, label=r"BCC lower ($s < 3/2$)")
ax.fill_between(s_grid, diffs, 0, where=(s_grid >= 1.5), color="#fef3c7", alpha=0.75, label=r"FCC lower ($s > 3/2$)")
ax.plot(s_grid, diffs, "-", color="#1e3a8a", lw=2.0)
ax.plot([1.0, 1.5, 2.0], [ewald3_diff(1.0)*1e4, 0.0, ewald3_diff(2.0)*1e4], "o", color="#b91c1c", ms=6.5, zorder=5)
ax.annotate(r"3D Coulomb ($s=1$)" "\n" r"BCC wins ($-0.90\times 10^{-4}$)", xy=(1.0, ewald3_diff(1.0)*1e4),
            xytext=(0.63, 2.3), fontsize=7.8, arrowprops=dict(arrowstyle="->", lw=0.8))
ax.annotate(r"$s_* = 3/2$: $e_{\mathrm{BCC}} \equiv e_{\mathrm{FCC}}$" "\n" r"$= -2.46030081$",
            xy=(1.5, 0.0), xytext=(1.56, -4.3), fontsize=7.8, color="#991b1b", fontweight="bold",
            arrowprops=dict(arrowstyle="->", lw=0.9, color="#b91c1c"))
ax.annotate(r"$s=2$ (C06): FCC wins" "\n" r"($+2.82\times 10^{-4}$)", xy=(2.0, ewald3_diff(2.0)*1e4),
            xytext=(1.55, 5.6), fontsize=7.8, arrowprops=dict(arrowstyle="->", lw=0.8))
ax.set_xlabel(r"3D Riesz exponent $s$ in $V_s(r) = |x|^{-s}$")
ax.set_ylabel(r"$(e_{\mathrm{BCC}}^{(3,s)} - e_{\mathrm{FCC}}^{(3,s)}) \times 10^{4}$")
ax.set_title(r"(C) Exact 3D BCC $\leftrightarrow$ FCC Self-Dual Phase Transition ($s_* = 3/2$)")
ax.set_xlim(0.58, 2.52)
ax.set_ylim(-6.0, 9.2)
ax.grid(True, alpha=0.25)
ax.legend(loc="upper left", framealpha=0.95)

# ---- Panel D: 3D s=3/2 48-Shell Primal No-Go Structure Factor S_mix(k) > 0 ----
ax = axes[1, 1]
pw = wdata["primal_3d_s32"]
R = pw["R"][0] / pw["R"][1]
sig0 = pw["sig0"][0] / pw["sig0"][1]
sig = pw["sigma"][0] / pw["sigma"][1]
lam = pw["lam"][0] / pw["lam"][1]
R0 = (3.0 / (4.0 * math.pi)) ** (1.0 / 3.0)
r_sh = np.array([n / d for n, d in pw["r_shells"]])
w_pre = [n / d for n, d in pw["w_prefix"]]
w_last = (4.0 * math.pi / 3.0) * (R ** 3) - 1.0 - sum(w_pre)
w_sh = np.array(w_pre + [w_last])

k = np.linspace(0.01, 28.0, 3500)
uR = k * R
bg = 4.0 * math.pi * (np.sin(uR) - uR * np.cos(uR)) / (k ** 3) * np.exp(-0.5 * (sig0 ** 2) * (k ** 2))
u0 = k * R0
hole = 4.0 * math.pi * (np.sin(u0) - u0 * np.cos(u0)) / (k ** 3)
sh = np.zeros_like(k)
es = np.exp(-0.5 * (sig ** 2) * (k ** 2))
for wj, rj in zip(w_sh, r_sh):
    sh += wj * np.sin(k * rj) / (k * rj)
sh *= es
S_mix = (1.0 - lam) * (1.0 - bg + sh) + lam * (1.0 - hole)

ax.plot(k, S_mix, color="#1d4ed8", lw=1.4, label=r"48-shell primal $S_{\mathrm{mix}}(k)$ ($> 0$ on $(0,\infty)$)")
ax.axhline(0.0, color="#dc2626", ls="--", lw=1.1, label=r"Positivity floor $S(k) = 0$")
ax.axhline(1.0, color="#6b7280", ls=":", lw=1.0, alpha=0.8)
# Mark first Bragg peaks of BCC and FCC
k1_bcc = 2.0 * math.pi * math.sqrt(2.0) / (2.0 ** (1.0 / 3.0))  # 7.053
k1_fcc = 2.0 * math.pi * math.sqrt(3.0) / (4.0 ** (1.0 / 3.0))  # 6.854
ax.axvline(k1_fcc, color="#d97706", ls="-.", lw=1.0, alpha=0.75, label=r"First FCC/BCC Bragg shells ($k \approx 6.85, 7.05$)")
ax.axvline(k1_bcc, color="#d97706", ls="-.", lw=1.0, alpha=0.75)
e_mix = float(cdata["C05_3D_SelfDual_Transition_and_NoGo"]["primal_nogo"]["E_mix"][1])
e_cr = float(cdata["C05_3D_SelfDual_Transition_and_NoGo"]["dual"]["BCC_Crystal"][0])
b3_k10 = float(cdata["C05_3D_SelfDual_Transition_and_NoGo"]["dual"]["cases"]["d3_K10"]["bound"][0])
ax.text(10.8, 2.25,
        f"Certified 3D $s=3/2$ No-Go Window:\n"
        f"$e_{{\\mathrm{{dual}}}}^{{(K=10)}} = {b3_k10:.6f}$\n"
        f"$E_{{\\mathrm{{mix}}}} \\leq {e_mix:.6f}$\n"
        f"$e_{{\\mathrm{{BCC}}}} \\equiv e_{{\\mathrm{{FCC}}}} = {e_cr:.6f}$\n"
        f"Gap $\\geq 1.062 \\times 10^{{-3}}$ (24,686 steps)",
        fontsize=7.8, bbox=dict(boxstyle="round,pad=0.4", facecolor="#eff6ff", edgecolor="#1d4ed8", alpha=0.95))
ax.set_xlabel(r"Wavenumber $k$")
ax.set_ylabel(r"Structure factor $S_{\mathrm{mix}}(k)$")
ax.set_title(r"(D) 3D Self-Dual ($s=3/2$) 48-Shell Primal No-Go Structure Factor")
ax.set_xlim(0.0, 28.0)
ax.set_ylim(-0.18, 3.35)
ax.grid(True, alpha=0.25)
ax.legend(loc="lower right", framealpha=0.95)

fig.suptitle("Self-Dual Schwinger–Laguerre Spectral Duality for Fractional Riesz Jellium ($d \\in \\{1,2,3,8,24\\}$)",
             fontsize=12.0, fontweight="bold", y=0.985)
out_png = os.path.join(BASE, "fig_riesz_selfdual.png")
plt.savefig(out_png, dpi=300)
print(f"Saved {out_png}")
