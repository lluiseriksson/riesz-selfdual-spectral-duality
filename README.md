# Self-Dual Schwinger–Laguerre Spectral Duality for Fractional Riesz Jellium

Companion verification repository for **`ARR-2026-3P8GA555VQ9X2BB2`** (*Self-Dual Schwinger–Laguerre Spectral Duality for Fractional Riesz Jellium: Pinning the 2D Physical Electron Gas to Six Digits, Single-Polynomial $E_8$/$\Lambda_{24}$ Certificates, and the 3D Self-Dual BCC–FCC Crystallization Barrier*), published on [`airr.science`](https://airr.science/papers/ARR-2026-3P8GA555VQ9X2BB2/).

## Key Certified Results (`C01`–`C06`)

| Pillar | System $(d, s)$ | $M=0$ Ewald | Pocket Cert. | Sharp Cert. | Gap Closed |
| :--- | :--- | :---: | :---: | :---: | :---: |
| `C01` | 2D Physical $1/r$ Electron Gas $(2, 1)$ / $A_2$ | $-2.00000000$ | $-1.96174011$ ($K=2$) | **$-1.96051696$** ($K=10$) | **99.9970%** |
| `C02` | 1D Self-Dual Riesz $(1, 1/2)$ / $\mathbb{Z}$ | $-1.46881258$ | $-1.46043043$ ($K=2$) | **$-1.46035517$** ($K=6$) | **99.9922%** |
| `C03` | 8D Pure-Polynomial Self-Dual $(8, 4)$ / $E_8$ | $-4.93480220$ | $-4.23951226$ ($K=2$, SOS) | **$-4.11282449$** ($K=10$) | **99.9405%** |
| `C04` | 24D Pure-Polynomial Self-Dual $(24, 12)$ / $\Lambda_{24}$ | $-1.33526277$ | $-0.67683904$ ($K=4$, SOS) | **$-0.59364036$** ($K=12$) | **99.4815%** |
| `C05` | 3D Self-Dual $(3, 3/2)$ / BCC $\equiv$ FCC | $-2.56754075$ | $-2.47318457$ ($K=2$) | **$-2.46782641$** ($K=10$) | **92.9825%** |
| `C06` | 3D Non-Self-Dual FCC-Dominated $(3, 2)$ / FCC | $-4.71238898$ | $-4.55814543$ ($M=5$) | **$-4.54941470$** ($M=15$) | **93.0196%** |

- **3D Self-Dual BCC $\equiv$ FCC Primal No-Go Barrier (`C05`):** An explicit 48-shell Gaussian-blurred primal pair-correlation witness ($R=7$, $\sigma_0 = 3/25$, $\sigma = 9/200$, $\lambda = 1/300$) certifies
  $$-2.4678264136 \le e_{\mathrm{LP}}^{(3,3/2)} \le -2.4613627883 < -2.4603008084 = e_{\mathrm{BCC}}^{(3,3/2)} \equiv e_{\mathrm{FCC}}^{(3,3/2)}$$
  with strict separation $\ge 1.0619 \times 10^{-3}$ and $S_{\mathrm{mix}}(k) > 0$ on all of $(0, \infty)$ ($24{,}686$ adaptive signed Taylor steps).

## Verification Suite

1. **Zero-Float 60-Digit Certifier (`certify_cycle10.py`):** AST-audited for zero `float` literals, zero `float()` calls, and zero `numpy`/`scipy` imports. Re-certifies all six pillars (`cycle10_certificates.json`).
   ```bash
   python certify_cycle10.py
   ```
2. **Standalone `Init`-Only Lean 4.36.0 Module (`RieszSelfDualSpectralDuality.lean`):** 61 verified theorems (including exact homogenized integer SOS proofs for $E_8$ degree 5 and Leech $\Lambda_{24}$ degree 13), zero external dependencies, zero warnings, zero `sorryAx` / `ofReduceBool` / `trustCompiler`.
   ```bash
   lean -DwarningAsError=true RieszSelfDualSpectralDuality.lean
   ```
3. **Adversarial Test Suite (`test_cycle10.py`):** 12 independent tests covering the AST zero-float invariant, Hankel/Fourier eigenfunctions, exact Poisson reconstructions on $A_2/\mathbb{Z}/E_8/\Lambda_{24}/\mathrm{BCC}/\mathrm{FCC}$, 100 random super-Coulomb positive smearings, 15 random non-lattice $N=8$ periodic 2D configurations, 200k-point primal $S_{\mathrm{mix}}(k)$ verification, independent radial quadrature for $E_{\mathrm{mix}}$, and fresh Lean 4.36.0 axiom auditing.
   ```bash
   pytest -v -W error test_cycle10.py
   ```
4. **Publication Figure (`make_figure_cycle10.py` -> `fig_riesz_selfdual.png`):** Reproduces the 4-panel figure.

## License

MIT License (see `LICENSE`).
