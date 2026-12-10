# Certified Schwinger–Laguerre Spectral Bounds for Riesz Jellium

Companion verification repository for **`ARR-2026-3P8GA555VQ9X2BB2`** (*Certified Schwinger–Laguerre Spectral Bounds for Riesz Jellium: Six-Digit Pinning and Structural Rigidity of the 2D Electron Gas, and a Continuous 3D Two-Point LP Barrier*), published on [`airr.science`](https://airr.science/papers/ARR-2026-3P8GA555VQ9X2BB2/).

## Key Certified Results (`C01`–`C08`)

| Pillar | System $(d, s)$ | $M=0$ Ewald | Pocket Cert. | Sharp Cert. | Gap Closed |
| :--- | :--- | :---: | :---: | :---: | :---: |
| `C01` | 2D Physical $1/r$ Electron Gas $(2, 1)$ / $A_2$ | $-2.00000000$ | $-1.96174011$ ($K=2$) | **$-1.96051696$** ($K=10$) | **99.9970%** |
| `C02` | 1D Self-Dual Benchmark $(1, 1/2)$ / $\mathbb{Z}$ | $-1.46881258$ | $-1.46043043$ ($K=2$) | **$-1.46035517$** ($K=6$) | **99.9922%** |
| `C03` | 8D Pure-Poly Benchmark $(8, 4)$ / $E_8$ | $-4.93480220$ | $-4.23951226$ ($K=2$, SOS) | **$-4.11282449$** ($K=10$) | **99.9405%** |
| `C04` | 24D Pure-Poly Benchmark $(24, 12)$ / $\Lambda_{24}$ | $-1.33526277$ | $-0.67683904$ ($K=4$, SOS) | **$-0.59364036$** ($K=12$) | **99.4815%** |
| `C05` | 3D Self-Dual $(3, 3/2)$ / BCC $\equiv$ FCC | $-2.56754075$ | $-2.47318457$ ($K=2$) | **$-2.46782641$** ($K=10$) | **92.9825%** |
| `C06` | 3D Non-Self-Dual $(3, 2)$ / FCC | $-4.71238898$ | $-4.55814543$ ($M=5$) | **$-4.54941470$** ($M=15$) | **93.0196%** |

- **`C07` — 2D Quantitative Ground-State Structural Rigidity & Self-Dual Hyperuniformity:** Every periodic ground state of the 2D physical $1/r$ electron gas satisfies identical real-space pair exclusion $P_N(I)$ and reciprocal-space Bragg/hyperuniformity suppression $W_N(2\pi I)$: $\le 7.45 \times 10^{-6}$ ($0.50\,a_{A_2}$), $\le 7.61 \times 10^{-5}$ ($0.75\,a_{A_2}$), $\le 1.03 \times 10^{-3}$ ($0.90\,a_{A_2}$), $\le 6.70 \times 10^{-3}$ ($0.95\,a_{A_2}$), and $\le 1.24 \times 10^{-2}$ in the first-to-second inter-shell gap $[1.15, 1.55]\,a_{A_2}$.
- **`C08` — Continuous-Exponent 3D Two-Point LP Crystallization Barrier Across $s \in [\frac{1}{2}, \frac{5}{2}]$:** Using the single explicit 48-shell Gaussian-blurred primal pair-correlation witness ($R=7$, $\sigma_0 = 3/25$, $\sigma = 9/200$, $\lambda = 1/300$, certified $S_{\mathrm{mix}}(k) > 0$ on $(0, \infty)$ in $24{,}686$ adaptive signed Taylor steps), continuous-parameter interval arithmetic ($1{,}224$ adaptive steps) proves
  $$e_{\mathrm{LP}}^{(3,s)} \le E_{\mathrm{mix}}^{(3,s)} < \min\!\bigl(e_{\mathrm{BCC}}^{(3,s)},\; e_{\mathrm{FCC}}^{(3,s)}\bigr) \qquad \forall\,s \in \bigl[\tfrac{1}{2},\; \tfrac{5}{2}\bigr],$$
  with uniform separation $\ge 5.01 \times 10^{-5}$ on $[\frac{1}{2}, \frac{5}{2}]$, $\ge 2.00 \times 10^{-4}$ on $[1, \frac{5}{2}]$, and $\ge 1.0619 \times 10^{-3}$ at the classical Epstein-duality crossover $s = \frac{3}{2}$.

## Verification Suite

1. **Zero-Float 60-Digit Certifier (`certify_cycle10.py`):** AST-audited for zero `float` literals, zero `float()` calls, and zero `numpy`/`scipy` imports. Re-certifies all eight pillars `C01`–`C08` (`cycle10_certificates.json`).
   ```bash
   python certify_cycle10.py
   ```
2. **Standalone `Init`-Only Lean 4.36.0 Module (`RieszSelfDualSpectralDuality.lean`):** 61 verified theorems (algebraic, SOS, and rational sub-claims including exact homogenized integer SOS proofs for $E_8$ degree 5 and Leech $\Lambda_{24}$ degree 13), zero external dependencies, zero warnings, zero `sorryAx` / `ofReduceBool` / `trustCompiler`.
   ```bash
   lean -DwarningAsError=true RieszSelfDualSpectralDuality.lean
   ```
3. **Adversarial Test Suite (`test_cycle10.py`):** 14 independent tests (`pytest -v -W error`) covering the AST zero-float invariant, Hankel/Fourier eigenfunctions, exact Poisson reconstructions on $A_2/\mathbb{Z}/E_8/\Lambda_{24}/\mathrm{BCC}/\mathrm{FCC}$, 100 random super-Coulomb positive smearings, 15 random non-lattice $N=8$ periodic 2D configurations, `C07` structural rigidity & self-duality, 200k-point primal $S_{\mathrm{mix}}(k)$ verification, independent radial quadrature for $E_{\mathrm{mix}}$, `C08` continuous-band `hyp1f1` cross-checks, and fresh Lean 4.36.0 axiom auditing.
   ```bash
   pytest -v -W error test_cycle10.py
   ```

## License

MIT License (see `LICENSE`).
