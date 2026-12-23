# One Exact Law Caps How Differently 3D Turbulence Mixes Heat, Salt, and Elements

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/PKZBQ.VDQTV  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25549163  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25510817

## Abstract

Turbulent transport of several diffusing scalars (heat, salt, dissolved gases, helium, and heavy elements in oceans, stars, and giant-planet interiors) is routinely modeled by Reynolds analogy, which assigns every scalar the same eddy diffusivity. We prove an exact, parameter-free compatibility law that limits how far the eddy diffusivities K_i of different scalars can differ. It holds for every statistically stationary three-dimensional incompressible flow with nonzero scalar transport, passive or buoyancy-driven, in triply periodic domains without net through-flow and in fixed-value (Dirichlet) or fixed-flux (Neumann) layers, the latter with uniform H² bounds, at arbitrary Reynolds, Rayleigh, and Prandtl numbers, advecting M ≥ 2 scalars with molecular diffusivities κ_1, ..., κ_M (all positive) and parallel mean gradients. Exact variance and cross-variance balances express the absolute value of each microscale scalar-gradient correlation ρ_ij through K_i, K_j, κ_i, and κ_j alone, and force the matrix with entries (K_i + K_j)/(κ_i + κ_j) to be positive semidefinite. For two scalars with τ = κ_j/κ_i below 1 this gives τ ≤ K_j/K_i ≤ 1/τ, the Nusselt monotonicity Nu_j ≥ Nu_i with 1 ≤ (Nu_j − 1)/(Nu_i − 1) ≤ 1/τ² in all three geometries, and the gradient-alignment floor |ρ_ij| ≥ 2√τ/(1 + τ), attained exactly at Reynolds analogy; an explicit periodic shear family attains the upper diffusivity endpoint and approaches the lower one. For M ≥ 3 scalars with distinct diffusivities the law also excludes diffusivity triples that satisfy every pairwise bound. Combined with the energy budget of stationary dissipating unforced Boussinesq convection, it forbids Reynolds analogy in salt fingering (R_ρ > 1) and in semiconvection (R_0 > 1), keeps the turbulent flux ratio γ there below 1 and at or above τR_ρ and τR_0, respectively, rules out such states for R_ρ ≥ 1/τ or R_0 ≥ 1/τ, forces γ → 1 along every salt-fingering branch that approaches R_ρ = 1/τ, and gives the thermal-flux-to-dissipation floor τR_ρ/(1 − τR_ρ), which exceeds Osborn's 0.20 once τR_ρ exceeds 1/6. We also derive a closed-form buoyancy-gradient norm, an extension to non-parallel mean gradients, and exact finite-time-window balances, and we test the results in 57 three-dimensional direct numerical simulations of ocean salt fingering, low-Prandtl-number semiconvection, three-scalar turbulence, and wall-bounded layers, together with a nine-scalar tilted-front simulation.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/tree/v2/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000017&version=1). All 30 checked statements (Lemmas 1 and 2, the energy budget, and Theorems 1 to 7) are proved from the differential equations, the boundary conditions and the hypotheses of each theorem, using only Lean's three standard axioms. For layers with side walls, the divergence theorem in the plane is part of the definition of the cross-section. The sentences without a Lean statement, among them the two remarks after Theorems 1 and 2 and the alternative hypothesis of an ergodic stationary measure in Lemma 2, are listed in the guide.

## Contents

- `paper/exact_law_turbulent_mixing_heat_salt_v2.pdf`: the paper (v2, 21 pages).
- `paper/exact_law_turbulent_mixing_heat_salt_v2.tex`: its LaTeX source.
- `paper/figures/fig1_universal_envelope_bifurcation.pdf, paper/figures/fig3_ocean_sf_and_planet_oddc.pdf, paper/figures/fig2_m3_gram_elliptope.pdf, paper/figures/fig4_parity_walls_tilted.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 02:39:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981129** (`2026-12-22 03:07:29 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:50:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
