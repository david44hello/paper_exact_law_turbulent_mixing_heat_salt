<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000017](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000017&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the 30 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_exact_law_turbulent_mixing_heat_salt/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: One Exact Law: Steady Turbulence Never Mixes Heat, Salt, and Elements More Unequally Than Molecules Do

Theorem numbers as in version 3 of the paper.

This folder proves Lemmas 1 and 2, the energy budget and Theorems 1 to 7 of the paper. The statements are about velocity fields, scalars and magnetic fields that solve the equations of the paper in a periodic box or in a layer.

- **No assumed steps.** The balances, the energy budget and all signs that the paper derives are proved from the equations and the boundary conditions. No step of the paper's proofs and no cited theorem is assumed.
- **One outside fact.** For a layer with side walls, the definition of the cross-section contains the divergence theorem in the plane. It is proved here for rectangles $[0,a]\times[0,b]$. The periodic box and layers with horizontal periods use nothing outside Mathlib.
- **Examples.** For every diffusivity ratio $\tau$ in $(0,1)$ the library has a salt-fingering state for every $R_\rho$ in $(1, 1/\tau)$ and a semiconvective state for every $R_0$ in $(1, 1/\tau)$, all in the periodic box. So the hypotheses of the theorems hold together there.

**Scope exceptions and unformalized parts:** Not formalized in Lean are Proposition 1 (completeness in the periodic box, Section 3 and Appendix A), Proposition 2 (the region at finite Rayleigh number, Section 4), Remarks 1 to 4 (Sections 3 and 4), the alternative with an ergodic stationary measure and the trace inequality in Lemma 2 (ii), Conjecture 7.1 and Open Questions 7.2 to 7.4 (Section 7), several prose descriptions and reductions (including the reduction of $\varepsilon_{\mathrm{tot}}$ to $\nu\langle|\nabla\mathbf{u}|^2\rangle + \varepsilon_\eta$ and the separate magnetic energy balance), and all simulations and numerical checks (Section 6 and Appendix B). See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the full list.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the 30 compared theorems for an independent check with `lake comparator`. The scope of each formalized statement is in `CLAIM_MAP.tsv`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and checks the axiom reports of the declarations in `CLAIM_MAP.tsv`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
