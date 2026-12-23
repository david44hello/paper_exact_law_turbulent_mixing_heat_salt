# Kernel axiom audit

Lean reported dependencies for 33 distinct declarations in 33 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 6.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MixingLaw.buoyancy_diffusive_negative` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.buoyancy_gradient_norm` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.coincident_diffusivities` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.compensated_mode` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.cross_dissipation_identity` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.cross_variance_balance` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.diffusivity_envelope` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.energy_budget` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.exists_rectangle_crossSection` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.exists_semiconvection` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.finger_branch` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.finite_window_identity` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.flux_dissipation_diverges` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.flux_dissipation_floor` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.forbidden_triple` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.gradient_alignment_floor` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.gram_elliptope` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.neumann_envelope` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.nonparallel_elliptope` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.nusselt_envelope` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.nusselt_neumann` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.nusselt_periodic_dirichlet` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.principal_minor_locking` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.salt_fingering_bounds` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.salt_fingering_total` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.semiconvection_bounds` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.semiconvection_total` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.shear_saturation` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.shear_singular_boundary` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.squeeze_pinch` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.stationary_balance` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.three_scalar_region` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixingLaw.variance_balance` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
