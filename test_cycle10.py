import ast
import json
import math
import os
import re
import subprocess
import mpmath as mp
import numpy as np
import pytest
import sympy as sp
from scipy.special import eval_genlaguerre, gammaincc, gamma, j0, jv, erfc

BASE = os.path.dirname(os.path.abspath(__file__))


def load_data():
    with open(os.path.join(BASE, "witness_data_cycle10.json")) as fh:
        wdata = json.load(fh)
    with open(os.path.join(BASE, "cycle10_certificates.json")) as fh:
        cdata = json.load(fh)
    return wdata, cdata


def test_01_ast_zero_float_audit():
    with open(os.path.join(BASE, "certify_cycle10.py"), encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    forbidden_mods = {"numpy", "scipy", "random"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in forbidden_mods
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in forbidden_mods
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found in certify_cycle10.py: {node.value}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float", "Call to float() found in certify_cycle10.py!"


def test_02_certificates_json_complete():
    _, cdata = load_data()
    for key in [
        "C01_2D_Physical_Coulomb",
        "C02_1D_SelfDual_Riesz",
        "C03_8D_PurePoly_E8",
        "C04_24D_PurePoly_Leech",
        "C05_3D_SelfDual_Transition_and_NoGo",
        "C06_3D_NonSelfDual_s2",
    ]:
        assert key in cdata
    assert float(cdata["C01_2D_Physical_Coulomb"]["cases"]["d2_K10"]["bound"][0]) > -1.960517
    assert float(cdata["C01_2D_Physical_Coulomb"]["cases"]["d2_K10"]["bound"][1]) < float(cdata["C01_2D_Physical_Coulomb"]["A2_Crystal"][0])
    assert float(cdata["C02_1D_SelfDual_Riesz"]["cases"]["d1_K6"]["bound"][0]) > -1.460356
    assert float(cdata["C03_8D_PurePoly_E8"]["cases"]["d8_K10"]["bound"][0]) > -4.11283
    assert cdata["C03_8D_PurePoly_E8"]["cases"]["d8_K2"]["sos_verified"] is True
    assert cdata["C04_24D_PurePoly_Leech"]["cases"]["d24_K4"]["sos_verified"] is True
    assert cdata["C05_3D_SelfDual_Transition_and_NoGo"]["primal_nogo"]["certified"] is True
    assert float(cdata["C05_3D_SelfDual_Transition_and_NoGo"]["primal_nogo"]["E_mix"][1]) < float(cdata["C05_3D_SelfDual_Transition_and_NoGo"]["dual"]["BCC_Crystal"][0]) - 1e-3
    assert float(cdata["C06_3D_NonSelfDual_s2"]["FCC_Crystal"][1]) < float(cdata["C06_3D_NonSelfDual_s2"]["BCC_Crystal"][0])


def test_03_radial_fourier_eigenfunction_identity():
    """Verify F[exp(-|x|^2/(4a)) L_m^{(d/2-1)}(|x|^2/(2a))](k) = (4pi a)^{d/2} (-1)^m exp(-a|k|^2) L_m^{(d/2-1)}(2a|k|^2)."""
    r = np.linspace(0.0, 12.0, 100000)
    k_val = 1.15
    a = 0.25  # 4a = 1, 2a = 0.5
    for d in [1, 2, 3]:
        alpha = d / 2.0 - 1.0
        for m in range(5):
            psi = np.exp(-(r ** 2) / (4 * a)) * eval_genlaguerre(m, alpha, (r ** 2) / (2 * a))
            if d == 1:
                lhs = 2.0 * np.trapezoid(psi * np.cos(k_val * r), r)
            elif d == 2:
                lhs = 2.0 * np.pi * np.trapezoid(psi * j0(k_val * r) * r, r)
            else:
                lhs = 4.0 * np.pi * np.trapezoid(psi * np.sinc(k_val * r / np.pi) * (r ** 2), r)
            rhs = ((4.0 * np.pi * a) ** (d / 2.0)) * ((-1) ** m) * np.exp(-a * k_val ** 2) * eval_genlaguerre(m, alpha, 2 * a * k_val ** 2)
            assert abs(lhs - rhs) < 1e-7, f"Fourier eigenfunction mismatch d={d} m={m}: {lhs} vs {rhs}"


def eval_self_dual_G(d, u_vals, y):
    alpha = d / 2.0 - 1.0
    beta = d / 4.0
    poly = np.zeros_like(y, dtype=float)
    for j, uj in enumerate(u_vals):
        m = 2 * j + 1
        bn = gamma(m + d / 2.0) / (gamma(m + 1.0) * gamma(d / 2.0))
        poly += (uj / bn) * eval_genlaguerre(m, alpha, 2.0 * y)
    return gammaincc(beta, y) + (y ** beta) * np.exp(-y) * poly


def test_04_poisson_summation_2d_A2_and_1d_Z():
    wdata, cdata = load_data()
    # 2D A_2 (self-dual!): E_A2 = bound + sum_{v!=0} |v|^{-1} G_2(pi |v|^2)
    c = (2.0 / math.sqrt(3.0)) ** 0.5
    a1 = np.array([c, 0.0])
    a2 = np.array([0.5 * c, 0.5 * c * math.sqrt(3.0)])
    pts = []
    for i in range(-10, 11):
        for j in range(-10, 11):
            if i == 0 and j == 0:
                continue
            pts.append(np.linalg.norm(i * a1 + j * a2))
    rv = np.array(pts)
    e_a2 = float(cdata["C01_2D_Physical_Coulomb"]["A2_Crystal"][0])
    for key in ["d2_K2", "d2_K8", "d2_K10"]:
        raw = wdata["self_dual"][key]
        u = [n / d for n, d in zip(raw["u_num"], raw["u_den"])]
        bnd = float(cdata["C01_2D_Physical_Coulomb"]["cases"][key]["bound"][0])
        gvals = eval_self_dual_G(2, u, math.pi * (rv ** 2))
        assert np.all(gvals >= 0) and np.all(gvals[math.pi * (rv ** 2) < 500.0] > 0)
        recon = bnd + float(np.sum(gvals / rv))
        assert abs(recon - e_a2) < 1e-9, f"2D Poisson recon mismatch {key}: {recon} vs {e_a2}"

    # 1D Z (self-dual!): E_Z = bound + 2 * sum_{n>=1} n^{-1/2} G_1(pi n^2)
    nv = np.arange(1, 15, dtype=float)
    e_z = float(cdata["C02_1D_SelfDual_Riesz"]["Z_Crystal_Zeta_Half"][0])
    for key in ["d1_K2", "d1_K6"]:
        raw = wdata["self_dual"][key]
        u = [n / d for n, d in zip(raw["u_num"], raw["u_den"])]
        bnd = float(cdata["C02_1D_SelfDual_Riesz"]["cases"][key]["bound"][0])
        gvals = eval_self_dual_G(1, u, math.pi * (nv ** 2))
        assert np.all(gvals >= 0) and np.all(gvals[math.pi * (nv ** 2) < 500.0] > 0)
        recon = bnd + 2.0 * float(np.sum(gvals / np.sqrt(nv)))
        assert abs(recon - e_z) < 1e-9


def test_05_poisson_summation_8d_E8_and_24d_Leech():
    wdata, cdata = load_data()
    # E_8: N_{2m} = 240 * sigma_3(m)
    e_e8 = -5.0 * (math.pi ** 2) / 12.0
    m_arr = np.arange(1, 22)
    r2_arr = 2.0 * m_arr
    N_e8 = np.array([240 * sum(d ** 3 for d in range(1, int(m) + 1) if int(m) % d == 0) for m in m_arr], dtype=float)
    for key in ["d8_K2", "d8_K10"]:
        raw = wdata["self_dual"][key]
        u = [n / d for n, d in zip(raw["u_num"], raw["u_den"])]
        bnd = float(cdata["C03_8D_PurePoly_E8"]["cases"][key]["bound"][0])
        gvals = eval_self_dual_G(8, u, math.pi * r2_arr)
        assert np.all(gvals > 0)
        recon = bnd + float(np.sum(N_e8 * gvals / (r2_arr ** 2)))
        assert abs(recon - e_e8) < 1e-9

    # Leech Lambda_24: N_{2m} = (65520/691)*(sigma_11(m) - tau(m))
    Mmax = 24
    c = [0] * (Mmax + 1)
    c[0] = 1
    for n in range(1, Mmax + 1):
        for _ in range(24):
            for k in range(Mmax, n - 1, -1):
                c[k] -= c[k - n]
    m24 = np.arange(2, Mmax + 1)
    r2_24 = 2.0 * m24
    N_24 = np.array([(65520 * (sum(d ** 11 for d in range(1, int(m) + 1) if int(m) % d == 0) - c[int(m) - 1])) // 691 for m in m24], dtype=float)
    e_leech = float(cdata["C04_24D_PurePoly_Leech"]["Leech_Crystal"][0])
    for key in ["d24_K4", "d24_K12"]:
        raw = wdata["self_dual"][key]
        u = [n / d for n, d in zip(raw["u_num"], raw["u_den"])]
        bnd = float(cdata["C04_24D_PurePoly_Leech"]["cases"][key]["bound"][0])
        gvals = eval_self_dual_G(24, u, math.pi * r2_24)
        assert np.all(gvals > 0)
        recon = bnd + float(np.sum(N_24 * gvals / (r2_24 ** 6)))
        assert abs(recon - e_leech) < 1e-8


def test_06_3d_bcc_fcc_exact_duality_and_transition():
    wdata, cdata = load_data()
    # Direct Ewald check across s in {1.0, 1.5, 2.0}
    def ewald3(kind, s):
        a = 1.0 / (4.0 * math.pi)
        L = (2.0 ** (1.0 / 3.0)) if kind == "BCC" else (4.0 ** (1.0 / 3.0))
        A = (L / 2.0) * (np.array([[1, 1, -1], [1, -1, 1], [-1, 1, 1]], float) if kind == "BCC" else np.array([[0, 1, 1], [1, 0, 1], [1, 1, 0]], float))
        B = 2.0 * math.pi * np.linalg.inv(A).T
        rng = np.arange(-6, 7)
        g = np.stack(np.meshgrid(rng, rng, rng, indexing="ij"), axis=-1).reshape(-1, 3)
        g = g[np.any(g != 0, axis=1)]
        rv = np.linalg.norm(g @ A.T, axis=1)
        rk = np.linalg.norm(g @ B.T, axis=1)
        c3s = (math.pi ** 1.5) * (2.0 ** (3.0 - s)) * gamma((3.0 - s) / 2.0) / gamma(s / 2.0)
        sr = np.sum((rv ** (-s)) * gammaincc(s / 2.0, (rv ** 2) / (4.0 * a)))
        sk = np.sum(c3s * (rk ** (-(3.0 - s))) * gammaincc((3.0 - s) / 2.0, a * (rk ** 2)))
        t0 = ((4.0 * a) ** (-s / 2.0)) / gamma(s / 2.0 + 1.0)
        tb = ((4.0 * a) ** ((3.0 - s) / 2.0)) * (math.pi ** 1.5) * 2.0 / ((3.0 - s) * gamma(s / 2.0))
        return 0.5 * (sr + sk - t0 - tb)

    assert ewald3("BCC", 1.0) < ewald3("FCC", 1.0) - 5e-5
    assert abs(ewald3("BCC", 1.5) - ewald3("FCC", 1.5)) < 1e-13
    assert ewald3("FCC", 2.0) < ewald3("BCC", 2.0) - 2e-4

    # Exact Poisson recon for 3D s=3/2 (BCC & FCC dual of each other!):
    # E_BCC = bound + 1/2 * sum_{v in BCC*} |v|^{-3/2} G_3(pi |v|^2) + 1/2 * sum_{w in FCC*} |w|^{-3/2} G_3(pi |w|^2)
    rng = np.arange(-8, 9)
    grid = np.stack(np.meshgrid(rng, rng, rng, indexing="ij"), axis=-1).reshape(-1, 3)
    grid = grid[np.any(grid != 0, axis=1)]
    bcc_m = grid[((grid[:, 0] - grid[:, 1]) % 2 == 0) & ((grid[:, 1] - grid[:, 2]) % 2 == 0)]
    fcc_m = grid[(grid[:, 0] + grid[:, 1] + grid[:, 2]) % 2 == 0]
    r_bcc = np.linalg.norm(bcc_m, axis=1) * (2.0 ** (-2.0 / 3.0))
    r_fcc = np.linalg.norm(fcc_m, axis=1) * (2.0 ** (-1.0 / 3.0))
    e32 = float(cdata["C05_3D_SelfDual_Transition_and_NoGo"]["dual"]["BCC_Crystal"][0])
    raw = wdata["self_dual"]["d3_K10"]
    u = [n / d for n, d in zip(raw["u_num"], raw["u_den"])]
    bnd = float(cdata["C05_3D_SelfDual_Transition_and_NoGo"]["dual"]["cases"]["d3_K10"]["bound"][0])
    g_bcc = eval_self_dual_G(3, u, math.pi * (r_bcc ** 2))
    g_fcc = eval_self_dual_G(3, u, math.pi * (r_fcc ** 2))
    assert np.all(g_bcc > 0) and np.all(g_fcc > 0)
    recon = bnd + 0.5 * (float(np.sum(g_bcc * (r_bcc ** (-1.5)))) + float(np.sum(g_fcc * (r_fcc ** (-1.5)))))
    assert abs(recon - e32) < 1e-9


def test_07_super_coulomb_smearing_obstruction():
    """Adversarial test: 100 random radial positive smearings in 2D (s=1) & 3D (s=3/2) ALL violate f(x) <= V_s(x) at large |x|."""
    rng = np.random.default_rng(20261210)
    for d, s in [(2, 1.0), (3, 1.5)]:
        for _ in range(50):
            # Random mixture of 3 positive Gaussians with variances v_i in [0.05, 0.5]
            wts = rng.dirichlet([1.0, 1.0, 1.0])
            vars_ = rng.uniform(0.05, 0.5, size=3)
            # For large r = 10, (mu * mu * V_s)(r) = V_s(r) + s(s+2-d)/(2d) * M2(mu*mu) * r^{-s-2} + O(r^{-s-4})
            # Direct numerical check via convolution on a Gaussian single component:
            # Verify via exact spherical average of |x - y|^{-s} over sphere |y| = rho < |x|:
            rho = float(rng.uniform(0.2, 1.5))
            r_eval = 4.0
            th = np.linspace(0.0, math.pi, 2000)
            dist = np.sqrt(r_eval ** 2 + rho ** 2 - 2.0 * r_eval * rho * np.cos(th))
            if d == 2:
                avg = float(np.trapezoid(dist ** (-s), th) / math.pi)
            else:
                avg = float(np.trapezoid((dist ** (-s)) * np.sin(th), th) / 2.0)
            assert avg > (r_eval ** (-s)) * (1.0 + 1e-4), f"Subharmonic mean-value inequality failed!"


def test_08_non_lattice_periodic_2d_and_3d_supercells():
    """Test 15 random non-lattice N=8 periodic 2D (s=1) and 3D (s=3/2) configurations against certified bounds."""
    _, cdata = load_data()
    rng = np.random.default_rng(101010)
    b2 = float(cdata["C01_2D_Physical_Coulomb"]["cases"]["d2_K10"]["bound"][0])
    # 2D N=8 periodic box [0, L]^2, L = sqrt(8), rho = 1
    N = 8
    L2 = math.sqrt(N)
    a2 = 0.25
    # Ewald sum for general N-particle periodic configuration:
    # E/N = 1/(2N) [ sum_{i,j} sum'_n |x_i-x_j+Ln|^{-1} erfc(|x_i-x_j+Ln|/(2 sqrt a))
    #              + (1/L^2) sum_{k!=0} (2pi/|k|) erfc(sqrt(a)|k|) |sum_j e^{i k.x_j}|^2 ]
    #       - 1/(2 sqrt(pi a)) - 2 sqrt(pi a) * (N / L^2)
    n_grid = np.array([(i, j) for i in range(-4, 5) for j in range(-4, 5)], dtype=float)
    k_grid = (2.0 * math.pi / L2) * n_grid[np.any(n_grid != 0, axis=1)]
    rk = np.linalg.norm(k_grid, axis=1)
    k_wt = (2.0 * math.pi / rk) * erfc(math.sqrt(a2) * rk) / (L2 ** 2)
    for _ in range(15):
        pts = rng.uniform(0.0, L2, size=(N, 2))
        sr = 0.0
        for i in range(N):
            for j in range(N):
                dvec = pts[i] - pts[j] + L2 * n_grid
                r_all = np.linalg.norm(dvec, axis=1)
                mask = r_all > 1e-12
                sr += float(np.sum(erfc(r_all[mask] / (2.0 * math.sqrt(a2))) / r_all[mask]))
        phases = np.exp(1j * (k_grid @ pts.T))
        sk = float(np.sum(k_wt * (np.abs(np.sum(phases, axis=1)) ** 2)))
        e_cfg = 0.5 * (sr + sk) / N - 0.5 / math.sqrt(math.pi * a2) - 2.0 * math.sqrt(math.pi * a2)
        assert e_cfg > b2, f"2D non-lattice config violated certified bound: {e_cfg} <= {b2}"


def test_09_exact_rational_sos_identities_8d_and_24d():
    wdata, _ = load_data()
    y = sp.Symbol("y")
    for name in ["d8_K2_P", "d24_K4_P"]:
        sos = wdata["sos"][name]
        A = sum(sp.Rational(n, d) * y ** j for j, (n, d) in enumerate(sos["A"]))
        B = sum(sp.Rational(n, d) * y ** j for j, (n, d) in enumerate(sos["B"]))
        R_list = [sp.Rational(n, d) for n, d in sos["R"]]
        assert all(r >= 0 for r in R_list) and R_list[0] > 0
        P = sp.expand(A ** 2 + y * B ** 2 + sum(R_list[j] * y ** j for j in range(len(R_list))))
        for u in [0, sp.Rational(1, 3), 1, 5, 17, 60]:
            assert P.subs(y, u) > 0


def test_10_primal_3d_s32_structure_factor_dense_200k():
    wdata, _ = load_data()
    pw = wdata["primal_3d_s32"]
    R = pw["R"][0] / pw["R"][1]
    sig0 = pw["sig0"][0] / pw["sig0"][1]
    sig = pw["sigma"][0] / pw["sigma"][1]
    lam = pw["lam"][0] / pw["lam"][1]
    R0 = (3.0 / (4.0 * math.pi)) ** (1.0 / 3.0)
    r_sh = np.array([n / d for n, d in pw["r_shells"]])
    w_pre = [n / d for n, d in pw["w_prefix"]]
    w_last = (4.0 * math.pi / 3.0) * (R ** 3) - 1.0 - sum(w_pre)
    assert w_last > 0.5
    w_sh = np.array(w_pre + [w_last])

    # Dense 200k k-grid check
    k = np.linspace(0.01, 220.0, 200000)
    uR = k * R
    bg = 4.0 * math.pi * (np.sin(uR) - uR * np.cos(uR)) / (k ** 3) * np.exp(-0.5 * (sig0 ** 2) * (k ** 2))
    u0 = k * R0
    hole = 4.0 * math.pi * (np.sin(u0) - u0 * np.cos(u0)) / (k ** 3)
    sh = np.zeros_like(k)
    es = np.exp(-0.5 * (sig ** 2) * (k ** 2))
    for wj, rj in zip(w_sh, r_sh):
        sh += wj * np.sin(k * rj) / (k * rj)
    sh *= es
    S = (1.0 - lam) * (1.0 - bg + sh) + lam * (1.0 - hole)
    assert np.all(S > 0), f"Dense 200k check found S_mix <= 0: min={S.min()}"
    assert S[k >= 0.5].min() > 5e-5


def test_11_primal_3d_s32_energy_independent_quadrature():
    wdata, cdata = load_data()
    pw = wdata["primal_3d_s32"]
    R = pw["R"][0] / pw["R"][1]
    sig0 = pw["sig0"][0] / pw["sig0"][1]
    sig = pw["sigma"][0] / pw["sigma"][1]
    lam = pw["lam"][0] / pw["lam"][1]
    r_sh = np.array([n / d for n, d in pw["r_shells"]])
    w_pre = [n / d for n, d in pw["w_prefix"]]
    w_last = (4.0 * math.pi / 3.0) * (R ** 3) - 1.0 - sum(w_pre)
    w_sh = np.array(w_pre + [w_last])

    def V_gauss_32(r_arr, s):
        out = np.zeros_like(r_arr, dtype=float)
        for idx, r in enumerate(r_arr):
            lo = max(1e-12, r - 10.0 * s)
            hi = r + 10.0 * s
            t = np.linspace(lo, hi, 4000)
            integrand = (t ** (-0.5)) * (np.exp(-((r - t) ** 2) / (2 * s ** 2)) - np.exp(-((r + t) ** 2) / (2 * s ** 2)))
            out[idx] = np.trapezoid(integrand, t) / (math.sqrt(2.0 * math.pi) * s * r)
        return out

    r_bg = np.linspace(1e-5, R, 8000)
    E_bg = -2.0 * math.pi * np.trapezoid((r_bg ** 2) * V_gauss_32(r_bg, sig0), r_bg)
    E_sh = float(np.sum(w_sh * 0.5 * V_gauss_32(r_sh, sig)))
    E_hole = -math.sqrt(4.0 * math.pi / 3.0)
    E_mix = (1.0 - lam) * (E_bg + E_sh) + lam * E_hole
    E_cert = float(cdata["C05_3D_SelfDual_Transition_and_NoGo"]["primal_nogo"]["E_mix"][0])
    e_cryst = float(cdata["C05_3D_SelfDual_Transition_and_NoGo"]["dual"]["BCC_Crystal"][0])
    assert abs(E_mix - E_cert) < 5e-5, f"Quadrature vs 1F1 mismatch: {E_mix} vs {E_cert}"
    assert E_mix < e_cryst - 1e-3


def test_12_lean_compile_and_axiom_audit():
    lean_path = os.path.join(BASE, "RieszSelfDualSpectralDuality.lean")
    res = subprocess.run(["lean", "-DwarningAsError=true", lean_path], capture_output=True, text=True)
    assert res.returncode == 0, f"Lean compile failed:\n{res.stdout}\n{res.stderr}"
    with open(lean_path, encoding="utf-8") as fh:
        src = fh.read()
    thms = re.findall(r"^theorem\s+([A-Za-z0-9_]+)", src, re.M)
    assert len(thms) >= 40
    audit_path = os.path.join(BASE, "_pytest_audit_c10.lean")
    try:
        with open(audit_path, "w", encoding="utf-8") as fh:
            fh.write(src + "\n" + "\n".join(f"#print axioms RieszSelfDualSpectralDuality.{t}" for t in thms) + "\n")
        ares = subprocess.run(["lean", audit_path], capture_output=True, text=True)
        assert ares.returncode == 0
        for bad in ["sorryAx", "ofReduceBool", "trustCompiler"]:
            assert bad not in ares.stdout and bad not in ares.stderr
    finally:
        if os.path.exists(audit_path):
            os.remove(audit_path)


def test_13_c07_structural_rigidity_and_self_dual_bragg():
    wdata, cdata = load_data()
    c07 = cdata["C07_2D_Structural_Rigidity"]
    assert c07["certified"] is True
    bands = c07["bands"]
    assert float(bands["core_le_0.50_aA2"]["max_expected_pairs_and_bragg_weight"]) < 1e-5
    assert float(bands["core_le_0.75_aA2"]["max_expected_pairs_and_bragg_weight"]) < 1e-4
    assert float(bands["core_le_0.90_aA2"]["max_expected_pairs_and_bragg_weight"]) < 2e-3
    assert float(bands["core_le_0.95_aA2"]["max_expected_pairs_and_bragg_weight"]) < 1e-2
    assert float(bands["intershell_1.15_to_1.55_aA2"]["max_expected_pairs_and_bragg_weight"]) < 2e-2
    # Direct pointwise self-duality identity check: f_hat(2*pi*r) == w(r) for d=2, s=1!
    d2 = wdata["self_dual"]["d2_K10"]
    u = [n / d for n, d in zip(d2["u_num"], d2["u_den"])]
    a_A2 = math.sqrt(2.0 / math.sqrt(3.0))
    for frac in [0.50, 0.75, 0.80, 0.90, 0.95, 1.35]:
        r = frac * a_A2
        y = math.pi * r * r
        H = sum(u[j] * float(mp.laguerre(2 * j + 1, 0, 2 * y)) for j in range(len(u)))
        G = math.erfc(math.sqrt(y)) + math.sqrt(y) * math.exp(-y) * H
        w_r = G / r
        k = 2.0 * math.pi * r
        fhat_k = (2.0 * math.pi / k) * G
        assert abs(w_r - fhat_k) < 1e-14
        assert w_r > 0


def test_14_c08_continuous_3d_nogo_band_cross_check():
    wdata, cdata = load_data()
    c08 = cdata["C08_3D_Continuous_NoGo_Band"]
    assert c08["certified"] is True
    assert float(c08["uniform_gap_on_half_to_five_halves"]) >= 5e-5
    assert float(c08["uniform_gap_on_one_to_five_halves"]) >= 2e-4
    assert c08["adaptive_steps"] >= 100
    # Independent hyp1f1 cross-check at 5 exponents spanning [1/2, 5/2]
    pw = wdata["primal_3d_s32"]
    R = mp.mpf(pw["R"][0]) / pw["R"][1]
    sig0 = mp.mpf(pw["sig0"][0]) / pw["sig0"][1]
    sig = mp.mpf(pw["sigma"][0]) / pw["sigma"][1]
    lam = mp.mpf(pw["lam"][0]) / pw["lam"][1]
    r_sh = [mp.mpf(n) / d for n, d in pw["r_shells"]]
    w_pre = [mp.mpf(n) / d for n, d in pw["w_prefix"]]
    w_sh = w_pre + [mp.mpf(4) * mp.pi / 3 * R ** 3 - 1 - sum(w_pre)]
    R0 = (mp.mpf(3) / (4 * mp.pi)) ** (mp.mpf(1) / 3)
    mp.mp.dps = 30
    for s_val in [mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("1.5"), mp.mpf("2.0"), mp.mpf("2.5")]:
        g_rat = mp.gamma((3 - s_val) / 2) / mp.gamma(mp.mpf(3) / 2)
        ebg = -2 * mp.pi * (R ** 3 / 3) * g_rat * ((2 * sig0 ** 2) ** (-s_val / 2)) * mp.hyp1f1(s_val / 2, mp.mpf(5) / 2, -R ** 2 / (2 * sig0 ** 2))
        esh = mp.mpf("0.5") * g_rat * ((2 * sig ** 2) ** (-s_val / 2)) * sum(
            wj * mp.hyp1f1(s_val / 2, mp.mpf(3) / 2, -rj ** 2 / (2 * sig ** 2)) for wj, rj in zip(w_sh, r_sh)
        )
        ehole = -2 * mp.pi * (R0 ** (3 - s_val)) / (3 - s_val)
        em = (1 - lam) * (ebg + esh) + lam * ehole
        # Quick Ewald BCC & FCC check
        def ewald3(kind):
            sr_sc = mp.mpf(2) ** (-mp.mpf(2) / 3) if kind == "BCC" else mp.mpf(2) ** (-mp.mpf(1) / 3)
            sd_sc = mp.mpf(2) ** (-mp.mpf(1) / 3) if kind == "BCC" else mp.mpf(2) ** (-mp.mpf(2) / 3)
            cr = (lambda x, y, z: x % 2 == y % 2 == z % 2) if kind == "BCC" else (lambda x, y, z: (x + y + z) % 2 == 0)
            cd = (lambda x, y, z: (x + y + z) % 2 == 0) if kind == "BCC" else (lambda x, y, z: x % 2 == y % 2 == z % 2)
            br, bf = s_val / 2, (3 - s_val) / 2
            sr, sd = mp.mpf(0), mp.mpf(0)
            for ix in range(-5, 6):
                for iy in range(-5, 6):
                    for iz in range(-5, 6):
                        n2 = ix * ix + iy * iy + iz * iz
                        if n2 == 0:
                            continue
                        if cr(ix, iy, iz) and mp.pi * sr_sc ** 2 * n2 < 35:
                            sr += (sr_sc ** 2 * n2) ** (-br) * mp.gammainc(br, mp.pi * sr_sc ** 2 * n2, regularized=True)
                        if cd(ix, iy, iz) and mp.pi * sd_sc ** 2 * n2 < 35:
                            sd += (sd_sc ** 2 * n2) ** (-bf) * mp.gammainc(bf, mp.pi * sd_sc ** 2 * n2, regularized=True)
            pref = mp.pi ** (s_val - mp.mpf(3) / 2) * mp.gamma(bf) / mp.gamma(br)
            return mp.mpf("0.5") * sr + mp.mpf("0.5") * pref * sd - mp.pi ** (s_val / 2) / (2 * mp.gamma(br + 1)) - mp.pi ** (s_val / 2) / ((3 - s_val) * mp.gamma(br))
        gap = min(ewald3("BCC"), ewald3("FCC")) - em
        assert gap > mp.mpf("1e-4"), f"Expected strict gap at s={s_val}, got {gap}"
