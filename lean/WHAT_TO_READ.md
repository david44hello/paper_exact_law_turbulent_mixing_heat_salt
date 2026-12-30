# What to read

This guide explains what the Lean files prove about *One Exact Law: Steady Turbulence Never Mixes Heat, Salt, and Elements More Unequally Than Molecules Do* (version 3) and where to look.

## The short version

1. All statements are in `MixingLaw/Paper/Theorems.lean`, in the order of the paper.
2. All definitions that they use are in `MixingLaw/Defs/All.lean`. To trust the result, read these two files. Lean checks the rest.
3. The proofs start from the equations and the boundary conditions. No balance, budget or sign that the paper derives is a hypothesis.
4. The only outside fact is the divergence theorem in the plane for the cross-section of a layer with side walls.

## The hypotheses

| Name in Lean | What it says | Where it is used |
| --- | --- | --- |
| `Flow.SolvesOn J` | The diffusivities are positive. The velocity is $C^1$ and the scalars are $C^2$ on all of space-time. In the region, and at the times in `J`, the velocity is divergence-free and tangential to the walls, and the scalars solve $\partial_t c_i + u\cdot\nabla c_i + u\cdot g_i = \kappa_i\nabla^2 c_i$ with their boundary conditions. All fields have the periods of the geometry | all theorems on flows |
| `Flow.Stationary` | $\int c_i^2$ is bounded uniformly in time, and the long-time averages of all components of $u\,c_i$ exist | all theorems on long-time averages |
| `Flow.Vertical` | $g_i = G_i\hat z$ with $G_i \ne 0$ | Lemma 2, Theorems 1, 2, 5 and 7 |
| `Flow.NoThroughFlow` | In the periodic box $\int w = 0$ at each time. In a layer this holds by itself | Lemma 2 (i), Theorems 1 and 2, the total flux ratios of Theorem 3 |
| `Flow.BoundedH2` | The scalars are bounded in $H^2$ uniformly in time | Lemma 2 (ii), and geometry (N) in Theorems 1 and 2 |
| `Flow.Mixing` | All of the above, for all times $t \ge t_0$, with $H^2$ bounds only in (N), and $K_i > 0$ | Theorems 1 and 2 |
| `DoubleDiffusion.Solves` | The two scalars, the Boussinesq momentum equation with rotation and Lorentz force and without other forces, the induction equation, a divergence-free magnetic field, no-slip or stress-free walls, periodic pressure and magnetic field in the periodic directions, and zero net Poynting flux at each time. The constants $\nu$, $\alpha$, $\beta$, $g$, $\rho_0$, $\mu_0$, $\eta$ are positive, and $0 < \kappa_S < \kappa_T$ | the energy budget, Theorems 3 and 4 |
| `DoubleDiffusion.Stationary` | The scalars are stationary, and the kinetic and magnetic energies are bounded uniformly in time | the energy budget, Theorems 3 and 4 |
| `DoubleDiffusion.SaltFingering` | The two lines above, $G_T, G_S > 0$, $R_\rho > 1$ and $\varepsilon_{\rm tot} > 0$ | Theorems 3 (i), 4 and 5 |
| `DoubleDiffusion.Semiconvection` | The same with $G_T, G_S < 0$ and $R_0 > 1$ | Theorem 3 (ii) |

Theorem 5 is stated in version 3 for a stationary double-diffusive flow satisfying the hypotheses of Theorem 1; Lean's `buoyancy_gradient_norm` asks for less (`SolvesOn`, `Stationary`, `Vertical`, and $\beta > 0$) and therefore implies the printed statement. Theorem 6 asks for $g_i \ne 0$ in any directions and $K_{ii} > 0$. Theorem 7 asks for `Vertical` and for a gradient $\nabla c_i$ that is not zero somewhere in the closure of the interior of the region at some time of the window. It does not ask for stationarity. The energy budget also asks for $G_T \ne 0$ and $G_S \ne 0$, because $K_T$ and $K_S$ are quotients by them.

## The definitions

- **Smooth fields.** A field is a function on all of $\mathbb{R}\times\mathbb{R}^3$. "Smooth up to the boundary" means that it is the restriction of such a smooth function.
- **Geometries.** `Geometry` is the periodic box (P), or a layer with fixed values (D) or fixed fluxes (N) at the plates. A layer is periodic in the horizontal directions, or it has side walls and a cross-section `CrossSection`.
- **`CrossSection`.** A compact plane region of positive area with an arc length measure and an outer normal, for which the divergence theorem in the plane holds. This theorem is a field of the structure. `Examples/Rectangle.lean` proves that every rectangle $[0,a]\times[0,b]$ with $a, b > 0$ is a cross-section.
- **Averages.** `stAvg` is the average over a window of length $T$, and `longAvg` is its limit for $T \to \infty$. Lean's `limUnder` gives some value even if there is no limit. So each statement on long-time averages also says that they converge, or their convergence is part of `Stationary`, or an earlier theorem says it. `CLAIM_MAP.tsv` records the scope of each statement.
- **Dissipation.** `εtot` is the long-time average of the sum of the viscous and the ohmic dissipation. If both averages exist, this is the sum of the two averages in the paper.
- **Heat and salt.** In the files on two scalars, index 0 is heat and index 1 is salt.

## The theorems

| Paper | Lean, in `Paper/Theorems.lean` | Proof files in `Proofs/` |
| --- | --- | --- |
| Lemma 1 | `variance_balance`, `cross_variance_balance`, `stationary_balance` | `Calculus`, `Geometry`, `VarianceBalance` |
| Lemma 2 | `nusselt_periodic_dirichlet`, `nusselt_neumann` | `Moments`, `Nusselt` |
| Theorem 1 | `cross_dissipation_identity`, `diffusivity_envelope`, `nusselt_envelope`, `neumann_envelope`, `gradient_alignment_floor`, `shear_saturation` | `Gram`, `Envelope`, `Saturation`, `Examples/ShearFlow` |
| Theorem 2 | `gram_elliptope`, `three_scalar_region`, `forbidden_triple`, `coincident_diffusivities`, `principal_minor_locking`, `shear_singular_boundary` | `Gram`, `RatioMatrix`, `Saturation` |
| Energy budget | `energy_budget` | `VectorIdentities`, `EnergyIdentity`, `EnergyBudget` |
| Theorem 3 | `salt_fingering_bounds`, `salt_fingering_total`, `semiconvection_bounds`, `semiconvection_total` | `SaltFingers`, `DoubleDiffusive` |
| Theorem 4 | `squeeze_pinch`, `flux_dissipation_floor`, `flux_dissipation_diverges` | `SaltFingers` |
| Theorem 5 | `buoyancy_gradient_norm`, `buoyancy_diffusive_negative`, `compensated_mode` | `DoubleDiffusive` |
| Theorem 6 | `nonparallel_elliptope` | `Windows` |
| Theorem 7 | `finite_window_identity` | `Windows` |

## The examples

- `Examples/SaltFinger.lean`: a steady salt finger in the periodic box, for every $\tau$ in $(0,1)$ and every $R_\rho$ in $(1, 1/\tau)$. It satisfies `SaltFingering`, and together these states form a branch on the whole interval.
- `Examples/Semiconvection.lean`: an oscillating shear in the periodic box, for every $\tau$ in $(0,1)$ and every $R_0$ in $(1, 1/\tau)$. It satisfies `Semiconvection`.
- `Examples/ShearFlow.lean`: the shear flow of Theorem 1 (v). It satisfies `Mixing`.
- `Examples/Rectangle.lean`: the rectangular cross-section.

There is no example of a flow in a layer that satisfies `Mixing`, `SaltFingering` or `Semiconvection`.

## How the main proof goes

1. **No boundary terms.** The flux $\kappa_i c_j\nabla c_i + \kappa_j c_i\nabla c_j - u\,c_i c_j$ is periodic, and it has no component through a wall. So the integral of its divergence is zero in all three geometries.
2. **Lemma 1.** The product rule gives the time derivative of $c_i c_j$. Integration over space and time gives the balance. For a stationary flow the endpoint terms tend to zero, so the averages of $\nabla c_i\cdot\nabla c_j$ converge.
3. **The matrix.** For vertical gradients the balance says $\langle(\nabla c_i/G_i)\cdot(\nabla c_j/G_j)\rangle = (K_i+K_j)/(\kappa_i+\kappa_j)$. The left side is a Gram matrix, so it is positive semidefinite. Its minors of order two give the bounds for $K_j/K_i$.
4. **Fixed fluxes.** In (N) the same argument is used after the mean of its vertical component is subtracted from each gradient. This gives the bounds for the Nusselt numbers.
5. **Two scalars and buoyancy.** The energy budget is proved from the momentum and the induction equation. With $\varepsilon_{\rm tot} > 0$ it gives one more inequality for $K_S/K_T$. Together with step 3 it gives Theorems 3 and 4.

## Scope notes for version 3 and where the Lean proof differs from the paper

1. **Lemma 2 (ii).** The paper uses a trace inequality in $H^2$ to show that the gradient of the full scalar does not vanish in the mean. Lean proves a lower bound for this gradient directly on vertical lines (`gradient_lower_bound` in `Proofs/Nusselt.lean`). The hypothesis is the same uniform $H^2$ bound.
2. **Theorem 1 (iii) in (N).** `neumann_envelope` states `(ratioMatrix F.κ F.Keff).PosSemidef`, which is diagonally congruent to `((K_i^{\mathrm{eff}} + K_j^{\mathrm{eff}})/(\kappa_i + \kappa_j)) \succeq 0` (`Flow.kernel_Keff` in `Proofs/Nusselt.lean` proves the latter directly).
3. **Theorem 1 (v) and Theorem 5.** Version 3 states $W \ne 0$ in Theorem 1 (v), matching `shear_saturation`. Version 3 states Theorem 5 under the hypotheses of Theorem 1 (`Flow.Mixing`); Lean's `buoyancy_gradient_norm` asks for less (`SolvesOn`, `Stationary`, `Vertical`, $\beta > 0$) and therefore implies the printed statement.
4. **Statements moved to prose right after theorems in version 3.** Several items proved in Lean stand in the paragraph immediately following the corresponding theorem in version 3: the uncentered flux-ratio bound in (N) and the value $20/101$ for $\tau = 1/100$ (after Theorem 1, proved in `neumann_envelope` and `gradient_alignment_floor`), the points $(11, 110.1)$ and $(1, 1, 9.1)$ (after Theorem 2, proved in `forbidden_triple` and `shear_singular_boundary`), the comparison of $\tau R_0$ with $\sqrt\tau$ (after Theorem 3, proved in `semiconvection_bounds`), and the steady forced shear realizing the compensated mode (after Theorem 5, proved in `compensated_mode`).
5. **More general in Lean.** Theorem 6 is proved in all three geometries (the paper states it in (P)). Theorem 2 (iii) is proved for every saturated pair of indices. The bounds of Theorem 3 other than the total flux ratios hold in (P) without zero net through-flow; identifying the total flux ratios uses Lemma 2 (i) and therefore zero net through-flow in (P), which version 3 states in Theorem 3.

## What is not covered

1. **Proposition 1** (Section 3 and Appendix A): completeness of the law in the periodic box via finite-frequency shear flows.
2. **Proposition 2** (Section 4): the smaller allowed region at finite Rayleigh number in (P) and (D).
3. **Remarks 1 to 4** (Sections 3 and 4): Remark 1 (reversed gradients for a fixed velocity), Remark 2 (the boundary of the region and the finite-energy obstruction: Poincaré bound, $\ker\mathbf{A} \subseteq \mathbf{K}^\perp$, and that $(1, 1, 9.1)$ and the lower endpoint are not attained), Remark 3 (Theorem 3 with realized gradients in (N)), and Remark 4 (exact flows in (P) attaining equality in Proposition 2).
4. **Lemma 2 (ii):** the alternative hypothesis of an ergodic stationary measure on $C^1(\bar\Omega)$, and the trace inequality (its consequence, a positive mean square gradient, is proved directly).
5. **Conjecture 7.1 and Open Questions 7.2 to 7.4** (Section 7).
6. **Prose descriptions and reductions:** the magnetic energy balance as a separate statement, and the sentence that $\varepsilon_{\rm tot}$ reduces to $\nu\langle|\nabla u|^2\rangle + \varepsilon_\eta$; in Theorem 2 (ii), the sentence that describes the boundary of the feasible region; in Theorem 2 (iv), that the gradients lie in the span of two functions and trace a whole branch of the boundary curve (Lean proves rank at most 2 and that the flow stays on the hyperbola for $\kappa = (1, 1/10, 1/100)$); in the text after Theorem 1, that the centered bound for excess Nusselt numbers in (N) is strictly stronger than the uncentered one; in the text after Theorem 3, that $\gamma_{\mathrm{SF}}^{\mathrm{tot}}$ can exceed $1$; and in the text after Theorem 5, a separate named lemma for $\chi_{\tilde b} < 0$ in semiconvection (which follows directly from `buoyancy_gradient_norm` and `semiconvection_bounds`).
7. **All simulations, numerical checks and literature comparisons** (Section 6 and Appendix B).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
