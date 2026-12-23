# Lean 4 formalization: One Exact Law Caps How Differently 3D Turbulence Mixes Heat, Salt, and Elements

This folder proves Lemmas 1 and 2, the energy budget and Theorems 1 to 7 of the paper, except for the sentences that are listed at the end of [WHAT_TO_READ.md](WHAT_TO_READ.md). The statements are about velocity fields, scalars and magnetic fields that solve the equations of the paper in a periodic box or in a layer.

- **No assumed steps.** The balances, the energy budget and all signs that the paper derives are proved from the equations and the boundary conditions.
- **One outside fact.** For a layer with side walls, the definition of the cross-section contains the divergence theorem in the plane. It is proved here for rectangles $[0,a]\times[0,b]$. The periodic box and layers with horizontal periods use nothing outside Mathlib.
- **Examples.** For every diffusivity ratio $\tau$ in $(0,1)$ the library has a salt-fingering state for every $R_\rho$ in $(1, 1/\tau)$ and a semiconvective state for every $R_0$ in $(1, 1/\tau)$, all in the periodic box. So the hypotheses of the theorems hold together there.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the 30 compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
