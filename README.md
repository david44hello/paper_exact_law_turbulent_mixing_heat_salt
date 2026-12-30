# An Exact Law: Steady Turbulence Never Mixes Heat, Salt, and Elements More Unequally Than Molecules Do

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/PKZBQ.VDQTV  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25774854  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25510817  
**Hexagon Math:** https://hexagonmath.org/2612.06408

## Abstract

Heat, salt and heavier elements diffuse at very different molecular rates. How differently can turbulence mix them? In salt fingers, where salt drives the flow and heat holds it back, the energy budget bounds the ratio of the two turbulent diffusivities from one side only. We prove that in statistically stationary incompressible flow with parallel mean gradients, two turbulent diffusivities never differ by a larger factor than the molecular ones. Three or more scalars with distinct molecular diffusivities obey a further joint condition. Both follow from an exact law, which holds between walls that fix the scalars or, under uniform regularity bounds, their fluxes, and in periodic boxes without net vertical flow. In the box the law is complete: every set of turbulent diffusivities that satisfies it strictly is realized by a shear flow. With the energy budget, the law confines stationary salt fingers and semiconvection without mechanical forcing to a bounded region of density ratio and diffusivity ratio. In 57 three-dimensional simulations the agreement with the law improves as the runs come closer to a stationary state.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/tree/main/lean . All 30 compared theorems (Lemmas 1 and 2, the energy budget, and Theorems 1 to 7) are proved from the differential equations, the boundary conditions and the hypotheses of each theorem, using only Lean's three standard axioms, with no step of the paper's proofs and no cited theorem assumed. The 30 compared theorems match their stated Lean declarations in RegistryChallenge.lean under lake comparator using nanoda 0.4.32, and the proof is registered on Palomar: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000017&version=1 . For layers with side walls, the divergence theorem in the plane is part of the definition of the cross-section (proved for rectangles). Not formalized in Lean: Proposition 1 (completeness in the periodic box), Proposition 2 (the region at finite Rayleigh number), Remarks 1 to 4, the alternative with an ergodic stationary measure in Lemma 2 (ii), Conjecture 7.1, Open Questions 7.2 to 7.4, and all simulations. The guide in the repository has the full list.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000017&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_exact_law_turbulent_mixing_heat_salt/

## Contents

- `paper/exact_law_turbulent_mixing_heat_salt_v3.pdf`: the paper (v3, 28 pages).
- `paper/exact_law_turbulent_mixing_heat_salt_v3.tex`: its LaTeX source.
- `paper/figures/fig_flux_ratios.pdf, paper/figures/fig_front_double_diffusion.pdf, paper/figures/fig_front_three_scalars.pdf, paper/figures/fig_identity.pdf, paper/figures/fig_parity.pdf, paper/figures/fig_reynolds.pdf, paper/figures/fig_tilted.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 02:39:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981129** (`2026-12-22 03:07:29 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:50:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_exact_law_turbulent_mixing_heat_salt/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 02:45:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982243** (`2026-12-30 02:46:46 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
