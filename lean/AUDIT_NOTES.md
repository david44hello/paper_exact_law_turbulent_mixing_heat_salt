# Notes on scope

## Assumptions

No file declares an axiom, and no theorem has a hypothesis that is a result from the literature. The structure `CrossSection` contains the divergence theorem in the plane for the cross-section of a layer with side walls. This is a classical fact for every compact region with a piecewise $C^1$ boundary, and the library proves it for rectangles. The periodic box and layers with horizontal periods do not use it.

The hypotheses of the theorems are the equations, the boundary conditions, smoothness, stationarity where averages over long times occur, and the conditions that the paper prints. [WHAT_TO_READ.md](WHAT_TO_READ.md) has a table.

## Conventions

- **Stationary.** The paper writes long-time averages as limits and uses that the scalars are bounded in $L^2$. Lean asks for exactly this: $\int c_i^2$ is bounded uniformly in time, and the averages of the components of $u\,c_i$ converge. For Boussinesq flows it also asks for bounded kinetic and magnetic energy. Version 1 of the paper does not print this last condition.
- **Smooth.** The velocity is $C^1$ and the scalars are $C^2$ in space and time together, on all of $\mathbb{R}\times\mathbb{R}^3$. For Boussinesq flows the velocity and the magnetic field are $C^2$ and the pressure is $C^1$. The equations are asked for only in the region and at the times of interest.
- **Periodic pressure.** In periodic directions the pressure is periodic, so there is no mean pressure gradient. This belongs to "unforced".
- **Walls.** At each point of the plates and at almost every point of the side walls the velocity is zero, or it is tangential and the tangential stress is zero. The conditions may change from point to point.
- **Poynting flux.** The net flux of $E\times B$ through the boundary is zero at each time.
- **Through-flow.** In the periodic box $\int w = 0$ at each time. For a divergence-free velocity this is the same as zero mean of $w$ over each horizontal plane.
- **The matrix $\tilde G$.** `ratioMatrix` has the entry 1 on the diagonal by definition.
- **The region.** The definition of `CrossSection` allows any compact set for which the divergence theorem holds. For this reason Theorem 7 speaks of the closure of the interior of the region. For a region with a piecewise $C^1$ boundary this is the region itself.

## Which averages converge

| Average | Convergence |
| --- | --- |
| $\langle u\,c_i\rangle$, and with it $K_i$, $K_{ij}$ and $\mathcal{B}_T$ | part of `Stationary` |
| $\langle\nabla c_i\cdot\nabla c_j\rangle$, and with it $\rho_{ij}$ and the matrix $A$ | proved, `stationary_balance` and `gram_elliptope` |
| Total flux in (P) and (D) | proved, `nusselt_periodic_dirichlet` |
| Total flux in (N) | proved, `nusselt_neumann`. Without the $H^2$ bound it is `Flow.totalFlux_of_neumann` in `Proofs/Nusselt.lean` |
| $G_i^{\rm eff}$ in (N) | proved, `nusselt_neumann` |
| Total dissipation and $\langle w b\rangle$ | proved, `energy_budget` |
| The two averages of Theorem 5 | proved, `buoyancy_gradient_norm` |

## Where Lean says less than the paper

- **Lemma 2 (ii)** has the uniform $H^2$ bound as its hypothesis. The alternative with an ergodic stationary measure is not covered. The same holds for Theorems 1 and 2 in geometry (N).
- **Theorem 6.** The reduction to $\tilde G$ is stated for the case that all mean gradients are parallel. For one parallel pair, apply the theorem to these two scalars.
- **Dissipation.** `εtot` is the average of the sum of the viscous and the ohmic dissipation. That each of the two averages exists is not proved.

The sentences of the paper without a Lean statement are listed at the end of [WHAT_TO_READ.md](WHAT_TO_READ.md). No Lean proof uses them.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
