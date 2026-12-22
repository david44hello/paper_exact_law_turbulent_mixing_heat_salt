# One Exact Law Caps How Differently 3D Turbulence Mixes Heat, Salt, and Elements

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v1 (preprint)
**Zenodo DOI (v1):** https://doi.org/10.5281/zenodo.25510818
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25510817
**Timestamp proofs:** https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/tree/main/timestamps

## Abstract

Turbulent transport of several diffusing scalars (heat, salt, dissolved gases, helium, and heavy elements in oceans, stars, and giant-planet interiors) is routinely modeled by Reynolds analogy, which assigns every scalar the same eddy diffusivity. We prove an exact, parameter-free compatibility law that limits how far the eddy diffusivities $`K_i`$ of different scalars can differ. It holds for every statistically stationary three-dimensional incompressible flow with nonzero scalar transport, passive or buoyancy-driven, in triply periodic domains without net through-flow and in fixed-value (Dirichlet) or fixed-flux (Neumann) layers, at arbitrary Reynolds, Rayleigh, and Prandtl numbers, advecting $`M \ge 2`$ scalars with molecular diffusivities $`\kappa_1,\dots,\kappa_M > 0`$ and parallel mean gradients. Exact variance and cross-variance balances express each microscale scalar-gradient correlation $`\rho_{ij}`$ through $`K_i`$, $`K_j`$, $`\kappa_i`$, and $`\kappa_j`$ alone, and force the matrix with entries $`(K_i+K_j)/(\kappa_i+\kappa_j)`$ to be positive semidefinite. For two scalars with $`\tau = \kappa_j/\kappa_i < 1`$ this gives $`\tau \le K_j/K_i \le 1/\tau`$, the Nusselt monotonicity $`\mathrm{Nu}_j \ge \mathrm{Nu}_i`$ with $`1 \le (\mathrm{Nu}_j-1)/(\mathrm{Nu}_i-1) \le \tau^{-2}`$ in all three geometries, and the gradient-alignment floor $`|\rho_{ij}| \ge 2\sqrt{\tau}/(1+\tau)`$, attained exactly at Reynolds analogy; an explicit periodic shear family attains the upper diffusivity endpoint and approaches the lower one. For $`M \ge 3`$ scalars the law excludes diffusivity triples that satisfy every pairwise bound. Combined with the energy budget of unforced Boussinesq double-diffusive convection, it forbids Reynolds analogy, bounds the turbulent flux ratio by $`\tau R_\rho \le \gamma < 1`$ in salt fingering and $`\tau R_0 \le \gamma < 1`$ in semiconvection, rules out stationary dissipating states for $`R_\rho \ge 1/\tau`$ or $`R_0 \ge 1/\tau`$, forces $`\gamma \to 1`$ along every salt-fingering branch that approaches $`R_\rho = 1/\tau`$, and gives the thermal-flux-to-dissipation floor $`\tau R_\rho/(1-\tau R_\rho)`$, which exceeds Osborn's $`0.20`$ once $`\tau R_\rho > 1/6`$. We also derive a closed-form buoyancy-gradient norm, an extension to non-parallel mean gradients, and exact finite-time-window balances, and we test the results in $`57`$ three-dimensional direct numerical simulations of ocean salt fingering, low-Prandtl-number semiconvection, three-scalar turbulence, and wall-bounded layers, together with a nine-scalar tilted-front simulation.

## Repository Contents

- `exact_law_turbulent_mixing_heat_salt_v1.pdf`: compiled preprint (20 pages, 4 figures, 4 tables)
- `exact_law_turbulent_mixing_heat_salt.tex`: LaTeX source
- `references.bib`: bibliography
- `figures/`: four vector PDF figures
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)

## Build Instructions

```bash
pdflatex -interaction=nonstopmode exact_law_turbulent_mixing_heat_salt.tex
bibtex exact_law_turbulent_mixing_heat_salt
pdflatex -interaction=nonstopmode exact_law_turbulent_mixing_heat_salt.tex
pdflatex -interaction=nonstopmode exact_law_turbulent_mixing_heat_salt.tex
```

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 02:39:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981129** (`2026-12-22 03:07:29 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
