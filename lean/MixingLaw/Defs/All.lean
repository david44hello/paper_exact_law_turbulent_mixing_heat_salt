/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

@[expose] public section

/-!
# Definitions

Everything that the main theorems speak about: vector calculus in `ℝ³`, the three geometries (P),
(D) and (N) with their boundary conditions, space-time averages, flows that carry several scalars,
and unforced Boussinesq flows with rotation and a magnetic field.

All fields are functions on the whole of `ℝ × ℝ³`. "Smooth up to the boundary" therefore means that
the field is the restriction of a smooth field, which keeps the horizontal periods, if there are any.
The equations and the boundary conditions are only required in the region and on its boundary.
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-! ## Vector calculus -/

/-- Physical space, with coordinates `x 0`, `x 1` (horizontal) and `x 2` (vertical). -/
abbrev E3 := Fin 3 → ℝ

/-- The partial derivative `∂ₖ f`. -/
noncomputable def pd (k : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (Pi.single k 1)

/-- The gradient `∇f`. -/
noncomputable def grad (f : E3 → ℝ) (x : E3) : E3 := fun k => pd k f x

/-- The Euclidean scalar product `a · b`. -/
def dot (a b : E3) : ℝ := ∑ k, a k * b k

/-- The Laplacian `∇²f`. -/
noncomputable def lap (f : E3 → ℝ) (x : E3) : ℝ := ∑ k, pd k (pd k f) x

/-- The divergence `∇ · F`. -/
noncomputable def dvg (F : E3 → E3) (x : E3) : ℝ := ∑ k, pd k (fun y => F y k) x

/-- The vector product `a × b`. -/
def cross (a b : E3) : E3 :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The curl `∇ × F`. -/
noncomputable def curl (F : E3 → E3) (x : E3) : E3 :=
  ![pd 1 (fun y => F y 2) x - pd 2 (fun y => F y 1) x,
    pd 2 (fun y => F y 0) x - pd 0 (fun y => F y 2) x,
    pd 0 (fun y => F y 1) x - pd 1 (fun y => F y 0) x]

/-- The strain-rate tensor `S = (∇u + ∇uᵀ) / 2`. -/
noncomputable def strain (u : E3 → E3) (x : E3) (i j : Fin 3) : ℝ :=
  (pd j (fun y => u y i) x + pd i (fun y => u y j) x) / 2

/-- `|S|²`. -/
noncomputable def strainSq (u : E3 → E3) (x : E3) : ℝ := ∑ i, ∑ j, strain u x i j ^ 2

/-- The vertical vector `a ẑ`. -/
def vert (a : ℝ) : E3 := ![0, 0, a]

/-! ## Geometries -/

/-- The point at height `z` above the point `y` of the horizontal plane. -/
def atHeight (y : Fin 2 → ℝ) (z : ℝ) : E3 := ![y 0, y 1, z]

/-- A horizontal cross-section `Ω_⊥` with side walls: a compact plane region of positive area with
its arc length measure `arc` and its outer unit normal `normal` on the boundary, for which the
divergence theorem in the plane holds. Every compact region with a piecewise `C¹` boundary is meant.
The theorem determines the product of `normal` and `arc`. -/
structure CrossSection where
  /-- the region -/
  carrier : Set (Fin 2 → ℝ)
  isCompact : IsCompact carrier
  area_pos : 0 < volume.real carrier
  /-- arc length on the boundary -/
  arc : Measure (Fin 2 → ℝ)
  arc_finite : IsFiniteMeasure arc
  arc_frontier : arc (frontier carrier)ᶜ = 0
  /-- the outer unit normal -/
  normal : (Fin 2 → ℝ) → Fin 2 → ℝ
  normal_measurable : Measurable normal
  normal_unit : ∀ᵐ y ∂arc, normal y 0 ^ 2 + normal y 1 ^ 2 = 1
  divergence_theorem : ∀ V : (Fin 2 → ℝ) → Fin 2 → ℝ, ContDiff ℝ 1 V →
    ∫ y in carrier, (fderiv ℝ (fun y' => V y' 0) y (Pi.single 0 1)
        + fderiv ℝ (fun y' => V y' 1) y (Pi.single 1 1))
      = ∫ y, (V y 0 * normal y 0 + V y 1 * normal y 1) ∂arc

/-- The horizontal extent of a layer: periodic with the periods `ℓ 0`, `ℓ 1`, or bounded by side
walls. -/
inductive Side
  | periodic (ℓ : Fin 2 → ℝ) (hℓ : ∀ k, 0 < ℓ k)
  | walls (S : CrossSection)

/-- The horizontal base of a layer. -/
def Side.base : Side → Set (Fin 2 → ℝ)
  | .periodic ℓ _ => Icc 0 ℓ
  | .walls S => S.carrier

/-- The condition for a scalar at the two plates of a layer. -/
inductive Plates
  /-- fixed value: the fluctuation vanishes -/
  | dirichlet
  /-- fixed flux: the vertical derivative of the fluctuation vanishes -/
  | neumann

/-- The three geometries: the triply periodic box (P), and layers between the plates `z = 0` and
`z = H` with fixed values (D) or fixed fluxes (N). -/
inductive Geometry
  | box (L : E3) (hL : ∀ k, 0 < L k)
  | layer (plates : Plates) (side : Side) (H : ℝ) (hH : 0 < H)

/-- The region `Ω`. -/
def Geometry.region : Geometry → Set E3
  | .box L _ => Icc 0 L
  | .layer _ side H _ => {x | ![x 0, x 1] ∈ side.base ∧ x 2 ∈ Icc 0 H}

/-- `f` is periodic in the periodic directions of the geometry. -/
def Geometry.Periodic {α : Type} : Geometry → (E3 → α) → Prop
  | .box L _, f => ∀ (k : Fin 3) (x : E3), f (x + Pi.single k (L k)) = f x
  | .layer _ (.periodic ℓ _) _ _, f =>
      ∀ (k : Fin 2) (x : E3), f (x + Pi.single k.castSucc (ℓ k)) = f x
  | .layer _ (.walls _) _ _, _ => True

/-- A condition `Q n x` holds at every plate point and at almost every side wall point `x`, where
`n` is the normal there (`ẑ` at both plates). A periodic box has no boundary. -/
def Geometry.OnBoundary : Geometry → (E3 → E3 → Prop) → Prop
  | .box _ _, _ => True
  | .layer _ side H _, Q =>
      (∀ y ∈ side.base, Q (vert 1) (atHeight y 0) ∧ Q (vert 1) (atHeight y H)) ∧
      match side with
      | .periodic _ _ => True
      | .walls S => ∀ᵐ y ∂S.arc, ∀ z ∈ Icc 0 H, Q ![S.normal y 0, S.normal y 1, 0] (atHeight y z)

/-- The total flux `∮ F · n dS` out of the region, for `F` with the periods of the geometry. -/
noncomputable def Geometry.outflux : Geometry → (E3 → E3) → ℝ
  | .box _ _, _ => 0
  | .layer _ side H _, F =>
      (∫ y in side.base, (F (atHeight y H) 2 - F (atHeight y 0) 2)) +
      match side with
      | .periodic _ _ => 0
      | .walls S => ∫ z in (0 : ℝ)..H, ∫ y,
          (F (atHeight y z) 0 * S.normal y 0 + F (atHeight y z) 1 * S.normal y 1) ∂S.arc

/-- Impermeable walls: `u · n = 0`, and `u` has the periods of the geometry. -/
def Geometry.Impermeable (Γ : Geometry) (u : E3 → E3) : Prop :=
  Γ.Periodic u ∧ Γ.OnBoundary fun n x => dot (u x) n = 0

/-- The boundary conditions of a scalar fluctuation: `c` has the periods of the geometry, the side
walls are insulating, and at the plates `c = 0` in (D), `∂_z c = 0` in (N). -/
def Geometry.ScalarCondition (Γ : Geometry) (c : E3 → ℝ) : Prop :=
  Γ.Periodic c ∧
  match Γ with
  | .box _ _ => True
  | .layer plates side H _ =>
      (∀ y ∈ side.base, match plates with
        | .dirichlet => c (atHeight y 0) = 0 ∧ c (atHeight y H) = 0
        | .neumann => pd 2 c (atHeight y 0) = 0 ∧ pd 2 c (atHeight y H) = 0) ∧
      match side with
      | .periodic _ _ => True
      | .walls S => ∀ᵐ y ∂S.arc, ∀ z ∈ Icc 0 H,
          dot (grad c (atHeight y z)) ![S.normal y 0, S.normal y 1, 0] = 0

/-- The mechanical condition at a wall point `x` with normal `n`: no slip, or impermeable and free
of tangential stress. -/
def WallCondition (u : E3 → E3) (n x : E3) : Prop :=
  u x = 0 ∨ (dot (u x) n = 0 ∧
    ∀ v : E3, dot v n = 0 → dot v (fun i => ∑ j, strain u x i j * n j) = 0)

/-! ## Averages -/

/-- The space-time average `⟨f⟩_T` over `Ω × [t₀, t₀ + T]`. -/
noncomputable def stAvg (Ω : Set E3) (t₀ T : ℝ) (f : ℝ → E3 → ℝ) : ℝ :=
  (T * volume.real Ω)⁻¹ * ∫ t in t₀..(t₀ + T), ∫ x in Ω, f t x

/-- The normalized endpoint drift `Δ_T(f)`. -/
noncomputable def drift (Ω : Set E3) (t₀ T : ℝ) (f : ℝ → E3 → ℝ) : ℝ :=
  (T * volume.real Ω)⁻¹ * ∫ x in Ω, (f (t₀ + T) x - f t₀ x)

/-- The long-time average `⟨f⟩ = lim_{T → ∞} ⟨f⟩_T`, if the limit exists. -/
noncomputable def longAvg (Ω : Set E3) (t₀ : ℝ) (f : ℝ → E3 → ℝ) : ℝ :=
  limUnder atTop fun T => stAvg Ω t₀ T f

/-! ## Flows that carry several scalars -/

/-- The data of a velocity field that carries `M` scalars. The full scalar is `gᵢ · x + cᵢ`. -/
structure Flow (M : ℕ) where
  /-- the geometry -/
  geo : Geometry
  /-- the initial time -/
  t₀ : ℝ
  /-- the molecular diffusivities -/
  κ : Fin M → ℝ
  /-- the background gradients; in (N) those that belong to the fixed fluxes -/
  g : Fin M → E3
  /-- the velocity -/
  u : ℝ → E3 → E3
  /-- the scalar fluctuations -/
  c : Fin M → ℝ → E3 → ℝ

/-- With `κᵢ > 0`, `u` in `C¹` and `cᵢ` in `C²`: the velocity is divergence-free and tangential to
the walls, and the scalars solve `∂ₜcᵢ + u · ∇cᵢ + u · gᵢ = κᵢ ∇²cᵢ` with their boundary conditions,
at all times in `J`. All fields have the periods of the geometry. -/
structure Flow.SolvesOn {M : ℕ} (F : Flow M) (J : Set ℝ) : Prop where
  κ_pos : ∀ i, 0 < F.κ i
  u_smooth : ContDiff ℝ 1 (fun p : ℝ × E3 => F.u p.1 p.2)
  c_smooth : ∀ i, ContDiff ℝ 2 (fun p : ℝ × E3 => F.c i p.1 p.2)
  div_free : ∀ t ∈ J, ∀ x ∈ F.geo.region, dvg (F.u t) x = 0
  u_boundary : ∀ t ∈ J, F.geo.Impermeable (F.u t)
  c_boundary : ∀ i, ∀ t ∈ J, F.geo.ScalarCondition (F.c i t)
  equation : ∀ i, ∀ t ∈ J, ∀ x ∈ F.geo.region,
    deriv (fun s => F.c i s x) t + dot (F.u t x) (grad (F.c i t) x) + dot (F.u t x) (F.g i)
      = F.κ i * lap (F.c i t) x

/-- Statistical stationarity: the scalars are bounded in `L²(Ω)` uniformly in time, and the
long-time averages of the fluxes `u cᵢ` exist. -/
structure Flow.Stationary {M : ℕ} (F : Flow M) : Prop where
  bounded : ∀ i, ∃ C, ∀ t ≥ F.t₀, ∫ x in F.geo.region, F.c i t x ^ 2 ≤ C
  flux_converges : ∀ i k, ∃ q, Tendsto
    (fun T => stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c i t x) atTop (𝓝 q)

/-- `⟨∇cᵢ · ∇cⱼ⟩`. -/
noncomputable def Flow.gradCorr {M : ℕ} (F : Flow M) (i j : Fin M) : ℝ :=
  longAvg F.geo.region F.t₀ fun t x => dot (grad (F.c i t) x) (grad (F.c j t) x)

/-- The mean flux `⟨u cᵢ⟩`. -/
noncomputable def Flow.flux {M : ℕ} (F : Flow M) (i : Fin M) : E3 := fun k =>
  longAvg F.geo.region F.t₀ fun t x => F.u t x k * F.c i t x

/-- The eddy diffusivity `Kᵢ = -⟨w cᵢ⟩ / Gᵢ` for the vertical gradient `gᵢ = Gᵢ ẑ`. In (N) this is
`Kᵢᴺ`, formed with the gradient `Gᵢ` that belongs to the fixed flux. -/
noncomputable def Flow.K {M : ℕ} (F : Flow M) (i : Fin M) : ℝ := -F.flux i 2 / F.g i 2

/-- The background gradients are vertical and not zero: `gᵢ = Gᵢ ẑ` with `Gᵢ = F.g i 2 ≠ 0`. -/
def Flow.Vertical {M : ℕ} (F : Flow M) : Prop := ∀ i, F.g i = vert (F.g i 2) ∧ F.g i 2 ≠ 0

/-- The full scalar `Cᵢ = C₀ᵢ + gᵢ · x + cᵢ`. In (D) with a vertical gradient `gᵢ` the constant
`C₀ᵢ` is the value at the lower plate. -/
noncomputable def Flow.full {M : ℕ} (F : Flow M) (C₀ : Fin M → ℝ) (i : Fin M) (t : ℝ) (x : E3) : ℝ :=
  C₀ i + dot (F.g i) x + F.c i t x

/-- The total vertical flux `⟨w Cᵢ - κᵢ ∂_z Cᵢ⟩`. -/
noncomputable def Flow.totalFlux {M : ℕ} (F : Flow M) (C₀ : Fin M → ℝ) (i : Fin M) : ℝ :=
  longAvg F.geo.region F.t₀ fun t x =>
    F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x

/-- The geometry is the fixed-flux layer (N). -/
def Geometry.IsNeumann : Geometry → Prop
  | .layer .neumann _ _ _ => True
  | _ => False

/-- The horizontal mean of `(f(·, H) - f(·, 0)) / H` in a layer. It is `0` for the box, where it is
not used. -/
noncomputable def Geometry.plateGradient : Geometry → (E3 → ℝ) → ℝ
  | .box _ _, _ => 0
  | .layer _ side H _, f =>
      (volume.real side.base)⁻¹ * ∫ y in side.base, (f (atHeight y H) - f (atHeight y 0)) / H

/-- The realized mean vertical gradient `Gᵢᵉᶠᶠ = (C̄ᵢ(H) - C̄ᵢ(0)) / H` across a layer, where the
bar is the horizontal and long-time mean, if the limit exists. -/
noncomputable def Flow.Geff {M : ℕ} (F : Flow M) (i : Fin M) : ℝ :=
  limUnder atTop fun T : ℝ =>
    T⁻¹ * ∫ t in F.t₀..(F.t₀ + T), F.geo.plateGradient (F.full 0 i t)

/-- The diffusivity `Kᵢᵉᶠᶠ = -⟨w cᵢ⟩ / Gᵢᵉᶠᶠ` formed with the realized gradient in (N). -/
noncomputable def Flow.Keff {M : ℕ} (F : Flow M) (i : Fin M) : ℝ := -F.flux i 2 / F.Geff i

/-- The Nusselt number: `⟨w Cᵢ - κᵢ ∂_z Cᵢ⟩ / (-κᵢ Gᵢ)` in (P) and (D), and `Gᵢᶠˡᵘˣ / Gᵢᵉᶠᶠ` in (N).
-/
noncomputable def Flow.Nu {M : ℕ} (F : Flow M) (C₀ : Fin M → ℝ) (i : Fin M) : ℝ :=
  match F.geo with
  | .layer .neumann _ _ _ => F.g i 2 / F.Geff i
  | _ => F.totalFlux C₀ i / (-F.κ i * F.g i 2)

/-- Zero net vertical through-flow in the periodic box. In a layer it holds by itself. -/
def Flow.NoThroughFlow {M : ℕ} (F : Flow M) : Prop :=
  match F.geo with
  | .box _ _ => ∀ t ≥ F.t₀, ∫ x in F.geo.region, F.u t x 2 = 0
  | _ => True

/-- The scalars are bounded in `H²(Ω)` uniformly in time. -/
def Flow.BoundedH2 {M : ℕ} (F : Flow M) : Prop :=
  ∀ i, ∃ C, ∀ t ≥ F.t₀, ∫ x in F.geo.region, (F.c i t x ^ 2 + ∑ k, pd k (F.c i t) x ^ 2
    + ∑ j, ∑ k, pd j (pd k (F.c i t)) x ^ 2) ≤ C

/-- The hypotheses of Theorem 1: a statistically stationary flow with vertical gradients and
`Kᵢ > 0`, without net through-flow in (P), with uniform `H²` bounds in (N). -/
structure Flow.Mixing {M : ℕ} (F : Flow M) : Prop where
  solves : F.SolvesOn (Ici F.t₀)
  stationary : F.Stationary
  vertical : F.Vertical
  noThroughFlow : F.NoThroughFlow
  bounded_H2 : F.geo.IsNeumann → F.BoundedH2
  K_pos : ∀ i, 0 < F.K i

/-- The gradient correlation `ρᵢⱼ = ⟨∇cᵢ · ∇cⱼ⟩ / (‖∇cᵢ‖ ‖∇cⱼ‖)`. -/
noncomputable def Flow.ρ {M : ℕ} (F : Flow M) (i j : Fin M) : ℝ :=
  F.gradCorr i j / (√(F.gradCorr i i) * √(F.gradCorr j j))

/-- The Euclidean length of a vector. -/
noncomputable def len (a : E3) : ℝ := √(dot a a)

/-- The cross-gradient diffusivity
`Kᵢⱼ = -(gᵢ · ⟨u cⱼ⟩ + gⱼ · ⟨u cᵢ⟩) / (2 ‖gᵢ‖ ‖gⱼ‖)`. For `i = j` this is `-gᵢ · ⟨u cᵢ⟩ / ‖gᵢ‖²`. -/
noncomputable def Flow.Kcross {M : ℕ} (F : Flow M) (i j : Fin M) : ℝ :=
  -(dot (F.g i) (F.flux j) + dot (F.g j) (F.flux i)) / (2 * (len (F.g i) * len (F.g j)))

/-- `⟨∇cᵢ · ∇cⱼ⟩_T` on a finite window. -/
noncomputable def Flow.windowCorr {M : ℕ} (F : Flow M) (T : ℝ) (i j : Fin M) : ℝ :=
  stAvg F.geo.region F.t₀ T fun t x => dot (grad (F.c i t) x) (grad (F.c j t) x)

/-- The correlation `ρᵢⱼ^(T)` on a finite window. -/
noncomputable def Flow.windowρ {M : ℕ} (F : Flow M) (T : ℝ) (i j : Fin M) : ℝ :=
  F.windowCorr T i j / (√(F.windowCorr T i i) * √(F.windowCorr T j j))

/-- `Kᵢ^(T) = -⟨w cᵢ⟩_T / Gᵢ`. -/
noncomputable def Flow.windowK {M : ℕ} (F : Flow M) (T : ℝ) (i : Fin M) : ℝ :=
  -stAvg F.geo.region F.t₀ T (fun t x => F.u t x 2 * F.c i t x) / F.g i 2

/-- The dissipation-effective diffusivity `Kᵢ^(diss,T) = Kᵢ^(T) - Δ_T(cᵢ²) / (2 Gᵢ²)`. -/
noncomputable def Flow.windowKdiss {M : ℕ} (F : Flow M) (T : ℝ) (i : Fin M) : ℝ :=
  F.windowK T i - drift F.geo.region F.t₀ T (fun t x => F.c i t x ^ 2) / (2 * F.g i 2 ^ 2)

/-- The cross-drift correction `δᵢⱼ^(T) = -Δ_T(cᵢ cⱼ) / (Gᵢ Gⱼ)`. -/
noncomputable def Flow.windowδ {M : ℕ} (F : Flow M) (T : ℝ) (i j : Fin M) : ℝ :=
  -drift F.geo.region F.t₀ T (fun t x => F.c i t x * F.c j t x) / (F.g i 2 * F.g j 2)

/-- The matrix `Aᵢⱼ = (Kᵢ + Kⱼ) / (κᵢ + κⱼ)`. -/
noncomputable def kernelMatrix {M : ℕ} (κ K : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  .of fun i j => (K i + K j) / (κ i + κ j)

/-- The matrix `G̃ᵢⱼ = √(κᵢ κⱼ) / (κᵢ + κⱼ) (√(Kᵢ / Kⱼ) + √(Kⱼ / Kᵢ))` with `G̃ᵢᵢ = 1`. -/
noncomputable def ratioMatrix {M : ℕ} (κ K : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  .of fun i j => if i = j then 1 else
    √(κ i * κ j) / (κ i + κ j) * (√(K i / K j) + √(K j / K i))

/-- The oscillating shear `u = W cos(k x) cos(ω t) ẑ` in the periodic box with
`cᵢ = -Gᵢ W cos(k x) (κᵢ k² cos(ω t) + ω sin(ω t)) / (ω² + (κᵢ k²)²)`. -/
noncomputable def shearFlow {M : ℕ} (L : E3) (hL : ∀ k, 0 < L k) (t₀ W k ω : ℝ)
    (κ G : Fin M → ℝ) : Flow M where
  geo := .box L hL
  t₀ := t₀
  κ := κ
  g := fun i => vert (G i)
  u := fun t x => vert (W * Real.cos (k * x 0) * Real.cos (ω * t))
  c := fun i t x => -(G i * W * Real.cos (k * x 0)
    * (κ i * k ^ 2 * Real.cos (ω * t) + ω * Real.sin (ω * t))) / (ω ^ 2 + (κ i * k ^ 2) ^ 2)

/-! ## Unforced Boussinesq flows with two scalars -/

/-- The data of a double-diffusive flow: temperature and salinity fluctuations `θ`, `s` with the
vertical background gradients `G_T`, `G_S`, rotation and a magnetic field. The case without a
magnetic field is `B = 0`. -/
structure DoubleDiffusion where
  geo : Geometry
  t₀ : ℝ
  /-- molecular diffusivities of heat and salt, viscosity -/
  (κT κS ν : ℝ)
  /-- expansion and contraction coefficients, gravity -/
  (α β gr : ℝ)
  /-- density, magnetic permeability, magnetic diffusivity -/
  (ρ₀ μ₀ η : ℝ)
  /-- vertical background gradients; in (N) those that belong to the fixed fluxes -/
  (GT GS : ℝ)
  /-- rotation vector -/
  rot : E3
  u : ℝ → E3 → E3
  (θ s p : ℝ → E3 → ℝ)
  B : ℝ → E3 → E3

namespace DoubleDiffusion

variable (D : DoubleDiffusion)

/-- The two scalars as a flow in the sense above: `0` is heat, `1` is salt. -/
def flow : Flow 2 where
  geo := D.geo
  t₀ := D.t₀
  κ := ![D.κT, D.κS]
  g := ![vert D.GT, vert D.GS]
  u := D.u
  c := ![D.θ, D.s]

/-- The buoyancy `b = g (α θ - β s)`. -/
def b (t : ℝ) (x : E3) : ℝ := D.gr * (D.α * D.θ t x - D.β * D.s t x)

/-- The electric current `J = μ₀⁻¹ ∇ × B`. -/
noncomputable def current (t : ℝ) (x : E3) : E3 := fun i => D.μ₀⁻¹ * curl (D.B t) x i

/-- The electric field `E = -u × B + η ∇ × B` (Ohm's law). -/
noncomputable def electric (t : ℝ) (x : E3) : E3 := fun i =>
  -cross (D.u t x) (D.B t x) i + D.η * curl (D.B t) x i

/-- The unforced Boussinesq equations with rotation and a magnetic field hold for all `t ≥ t₀`, with
walls that are impermeable and no-slip or stress-free, and with zero net Poynting flux. The
constants are positive, and `κ_S < κ_T`. -/
structure Solves : Prop where
  κS_pos : 0 < D.κS
  κS_lt : D.κS < D.κT
  ν_pos : 0 < D.ν
  α_pos : 0 < D.α
  β_pos : 0 < D.β
  gr_pos : 0 < D.gr
  ρ₀_pos : 0 < D.ρ₀
  μ₀_pos : 0 < D.μ₀
  η_pos : 0 < D.η
  scalars : D.flow.SolvesOn (Ici D.t₀)
  u_smooth : ContDiff ℝ 2 (fun q : ℝ × E3 => D.u q.1 q.2)
  p_smooth : ContDiff ℝ 1 (fun q : ℝ × E3 => D.p q.1 q.2)
  B_smooth : ContDiff ℝ 2 (fun q : ℝ × E3 => D.B q.1 q.2)
  p_periodic : ∀ t ≥ D.t₀, D.geo.Periodic (D.p t)
  B_periodic : ∀ t ≥ D.t₀, D.geo.Periodic (D.B t)
  walls : ∀ t ≥ D.t₀, D.geo.OnBoundary (WallCondition (D.u t))
  momentum : ∀ t ≥ D.t₀, ∀ x ∈ D.geo.region, ∀ i,
    deriv (fun r => D.u r x i) t + dot (D.u t x) (grad (fun y => D.u t y i) x)
      = -pd i (D.p t) x + D.ν * lap (fun y => D.u t y i) x + vert (D.b t x) i
        - 2 * cross D.rot (D.u t x) i + D.ρ₀⁻¹ * cross (D.current t x) (D.B t x) i
  induction : ∀ t ≥ D.t₀, ∀ x ∈ D.geo.region, ∀ i,
    deriv (fun r => D.B r x i) t
      = curl (fun y => cross (D.u t y) (D.B t y)) x i + D.η * lap (fun y => D.B t y i) x
  div_B : ∀ t ≥ D.t₀, ∀ x ∈ D.geo.region, dvg (D.B t) x = 0
  poynting : ∀ t ≥ D.t₀, D.geo.outflux (fun x => cross (D.electric t x) (D.B t x)) = 0

/-- Statistical stationarity of the whole flow: that of the scalars, and bounded kinetic and
magnetic energy. -/
structure Stationary : Prop where
  scalars : D.flow.Stationary
  kinetic_bounded : ∃ C, ∀ t ≥ D.t₀, ∫ x in D.geo.region, dot (D.u t x) (D.u t x) ≤ C
  magnetic_bounded : ∃ C, ∀ t ≥ D.t₀, ∫ x in D.geo.region, dot (D.B t x) (D.B t x) ≤ C

/-- `K_T = -⟨w θ⟩ / G_T`. -/
noncomputable def KT : ℝ := D.flow.K 0

/-- `K_S = -⟨w s⟩ / G_S`. -/
noncomputable def KS : ℝ := D.flow.K 1

/-- The diffusivity ratio `τ = κ_S / κ_T`. -/
noncomputable def τ : ℝ := D.κS / D.κT

/-- The density ratio `R_ρ = α G_T / (β G_S)`. -/
noncomputable def Rρ : ℝ := D.α * D.GT / (D.β * D.GS)

/-- The total dissipation `ε_tot = ⟨2 ν |S|² + η / (ρ₀ μ₀) |∇ × B|²⟩`, viscous plus ohmic. -/
noncomputable def εtot : ℝ := longAvg D.geo.region D.t₀ fun t x =>
  2 * D.ν * strainSq (D.u t) x + D.η / (D.ρ₀ * D.μ₀) * dot (curl (D.B t) x) (curl (D.B t) x)

/-- A statistically stationary, unforced, dissipating salt-fingering state: `G_T, G_S > 0`,
`R_ρ > 1` and `ε_tot > 0`. -/
structure SaltFingering : Prop where
  solves : D.Solves
  stationary : D.Stationary
  GT_pos : 0 < D.GT
  GS_pos : 0 < D.GS
  Rρ_gt : 1 < D.Rρ
  dissipating : 0 < D.εtot

/-- The turbulent flux ratio `γ_SF = R_ρ K_T / K_S`. -/
noncomputable def γSF : ℝ := D.Rρ * D.KT / D.KS

/-- The ratio of the total vertical buoyancy fluxes of heat and salt in salt fingering,
`α ⟨w T - κ_T ∂_z T⟩ / (β ⟨w S - κ_S ∂_z S⟩)`. -/
noncomputable def γSFtot (C₀ : Fin 2 → ℝ) : ℝ :=
  D.α * D.flow.totalFlux C₀ 0 / (D.β * D.flow.totalFlux C₀ 1)

/-- The inverse density ratio `R₀ = β |G_S| / (α |G_T|)` of semiconvection. -/
noncomputable def R₀ : ℝ := D.β * |D.GS| / (D.α * |D.GT|)

/-- A statistically stationary, unforced, dissipating semiconvective state: `G_T, G_S < 0`,
`R₀ > 1` and `ε_tot > 0`. -/
structure Semiconvection : Prop where
  solves : D.Solves
  stationary : D.Stationary
  GT_neg : D.GT < 0
  GS_neg : D.GS < 0
  R₀_gt : 1 < D.R₀
  dissipating : 0 < D.εtot

/-- The turbulent flux ratio `γ_ODDC = R₀ K_S / K_T`. -/
noncomputable def γODDC : ℝ := D.R₀ * D.KS / D.KT

/-- The ratio of the total vertical buoyancy fluxes of salt and heat in semiconvection. -/
noncomputable def γODDCtot (C₀ : Fin 2 → ℝ) : ℝ :=
  D.β * D.flow.totalFlux C₀ 1 / (D.α * D.flow.totalFlux C₀ 0)

/-- The thermal buoyancy flux `𝓑_T = -α g ⟨w θ⟩`. -/
noncomputable def BT : ℝ :=
  -(D.α * D.gr * longAvg D.geo.region D.t₀ fun t x => D.u t x 2 * D.θ t x)

/-- The ratio `Γ_SF = 𝓑_T / ε_tot` of thermal flux to dissipation. -/
noncomputable def ΓSF : ℝ := D.BT / D.εtot

end DoubleDiffusion

/-- A branch of salt-fingering states with the common diffusivity ratio `τ`, parametrized by the
density ratio `R` in the set `A`. All other data may change along the branch. -/
def SaltFingerBranch (τ : ℝ) (A : Set ℝ) (st : ℝ → DoubleDiffusion) : Prop :=
  ∀ R ∈ A, (st R).SaltFingering ∧ (st R).Rρ = R ∧ (st R).τ = τ

end MixingLaw
