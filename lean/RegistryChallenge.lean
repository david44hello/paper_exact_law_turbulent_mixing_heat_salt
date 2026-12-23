/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

@[expose] public section

/-!
# Challenge file for the registry

The definitions are those of `MixingLaw/Defs/All.lean`, word for word. The theorems are stated here with
open proofs. `RegistrySolution.lean` imports the library, which proves them under the same names.
-/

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

/-! ## The theorems of the paper -/

/-- **Lemma 1**, cross-variance balance on a finite window. -/
theorem cross_variance_balance {M : ℕ} (F : Flow M) {T : ℝ} (hT : 0 < T)
    (hF : F.SolvesOn (Icc F.t₀ (F.t₀ + T))) (i j : Fin M) :
    drift F.geo.region F.t₀ T (fun t x => F.c i t x * F.c j t x)
      + dot (F.g i) (fun k => stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c j t x)
      + dot (F.g j) (fun k => stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c i t x)
      = -(F.κ i + F.κ j) *
        stAvg F.geo.region F.t₀ T fun t x => dot (grad (F.c i t) x) (grad (F.c j t) x) := by
  sorry

/-- **Lemma 1**, variance balance on a finite window. -/
theorem variance_balance {M : ℕ} (F : Flow M) {T : ℝ} (hT : 0 < T)
    (hF : F.SolvesOn (Icc F.t₀ (F.t₀ + T))) (i : Fin M) :
    1 / 2 * drift F.geo.region F.t₀ T (fun t x => F.c i t x ^ 2)
      + dot (F.g i) (fun k => stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c i t x)
      = -F.κ i *
        stAvg F.geo.region F.t₀ T fun t x => dot (grad (F.c i t) x) (grad (F.c i t) x) := by
  sorry

/-- **Lemma 1**, stationary balances. The averages of `∇cᵢ · ∇cⱼ` converge, and
`-gᵢ · ⟨u cⱼ⟩ - gⱼ · ⟨u cᵢ⟩ = (κᵢ + κⱼ) ⟨∇cᵢ · ∇cⱼ⟩`, in particular
`-gᵢ · ⟨u cᵢ⟩ = κᵢ ⟨|∇cᵢ|²⟩`. -/
theorem stationary_balance {M : ℕ} (F : Flow M) (hF : F.SolvesOn (Ici F.t₀))
    (hS : F.Stationary) (i j : Fin M) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (F.c i t) x) (grad (F.c j t) x)) atTop (𝓝 (F.gradCorr i j)) ∧
    -dot (F.g i) (F.flux j) - dot (F.g j) (F.flux i) = (F.κ i + F.κ j) * F.gradCorr i j ∧
    -dot (F.g i) (F.flux i) = F.κ i * F.gradCorr i i := by
  sorry

/-- **Lemma 2 (i)**, geometries (P) with zero net through-flow and (D), for vertical nonzero mean
gradients. The averages of the total flux converge, and
`Kᵢ = κᵢ (Nuᵢ - 1) = κᵢ ⟨|∇cᵢ|²⟩ / Gᵢ² ≥ 0`, `Nuᵢ ≥ 1`. -/
theorem nusselt_periodic_dirichlet {M : ℕ} (F : Flow M) (hF : F.SolvesOn (Ici F.t₀))
    (hS : F.Stationary) (hV : F.Vertical) (hw : F.NoThroughFlow) (hN : ¬ F.geo.IsNeumann)
    (C₀ : Fin M → ℝ) (i : Fin M) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x) atTop
      (𝓝 (F.totalFlux C₀ i)) ∧
    F.K i = F.κ i * (F.Nu C₀ i - 1) ∧ F.K i = F.κ i * F.gradCorr i i / F.g i 2 ^ 2 ∧
    0 ≤ F.K i ∧ 1 ≤ F.Nu C₀ i := by
  sorry

/-- **Lemma 2 (ii)**, geometry (N) with uniform `H²` bounds, for vertical nonzero mean gradients.
The averages of the total flux converge to the fixed boundary flux `-κᵢ Gᵢ`, the realized mean
gradient exists, the gradient energy of the full scalar is positive, and all printed relations
between `Kᵢᴺ`, `Kᵢᵉᶠᶠ` and `Nuᵢᴺ` hold. -/
theorem nusselt_neumann {M : ℕ} (F : Flow M) (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary)
    (hV : F.Vertical) (hN : F.geo.IsNeumann) (hH : F.BoundedH2) (C₀ : Fin M → ℝ) (i : Fin M) :
    (Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x) atTop
      (𝓝 (F.totalFlux C₀ i)) ∧ F.totalFlux C₀ i = -(F.κ i * F.g i 2)) ∧
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in F.t₀..(F.t₀ + T), F.geo.plateGradient (F.full 0 i t)) atTop
      (𝓝 (F.Geff i)) ∧
    F.Nu C₀ i = F.g i 2 / F.Geff i ∧
    F.K i = F.κ i * (1 - (F.Nu C₀ i)⁻¹) ∧ F.K i = F.κ i * F.gradCorr i i / F.g i 2 ^ 2 ∧
    F.Keff i = F.Nu C₀ i * F.K i ∧ F.Keff i = F.κ i * (F.Nu C₀ i - 1) ∧
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (F.full 0 i t) x) (grad (F.full 0 i t) x)) atTop (𝓝 (F.g i 2 * F.Geff i)) ∧
    F.g i 2 * F.Geff i = F.g i 2 ^ 2 / F.Nu C₀ i ∧ 0 < F.g i 2 * F.Geff i ∧
    1 ≤ F.Nu C₀ i ∧ 0 ≤ F.K i ∧ F.K i < F.κ i := by
  sorry

/-- **Theorem 1 (i)**, the exact cross-dissipation identity. -/
theorem cross_dissipation_identity {M : ℕ} (F : Flow M) (hF : F.Mixing) (i j : Fin M) :
    F.ρ i j = Real.sign (F.g i 2 * F.g j 2) *
      (√(F.κ i * F.κ j) / (F.κ i + F.κ j) * (√(F.K i / F.K j) + √(F.K j / F.K i))) := by
  sorry

/-- **Theorem 1 (ii)**, the universal envelope. For equal molecular diffusivities it collapses to
`Kⱼ = Kᵢ`. -/
theorem diffusivity_envelope {M : ℕ} (F : Flow M) (hF : F.Mixing) (i j : Fin M) :
    (F.κ j < F.κ i → F.κ j / F.κ i ≤ F.K j / F.K i ∧ F.K j / F.K i ≤ 1 / (F.κ j / F.κ i)) ∧
    (F.κ j = F.κ i → F.K j = F.K i) := by
  sorry

/-- **Theorem 1 (iii)**, the envelope for the excess Nusselt numbers and their monotonicity, in all
three geometries. -/
theorem nusselt_envelope {M : ℕ} (F : Flow M) (hF : F.Mixing) (C₀ : Fin M → ℝ) {i j : Fin M}
    (hij : F.κ j < F.κ i) :
    1 ≤ (F.Nu C₀ j - 1) / (F.Nu C₀ i - 1) ∧
    (F.Nu C₀ j - 1) / (F.Nu C₀ i - 1) ≤ 1 / (F.κ j / F.κ i) ^ 2 ∧ F.Nu C₀ i ≤ F.Nu C₀ j := by
  sorry

/-- **Theorem 1 (iii)** in (N): the envelope for the uncentered flux ratio, the envelope for the
realized-gradient diffusivities, and the full matrix `G̃(Kᵉᶠᶠ) ⪰ 0`. -/
theorem neumann_envelope {M : ℕ} (F : Flow M) (hF : F.Mixing) (hN : F.geo.IsNeumann)
    (C₀ : Fin M → ℝ) :
    (∀ i j, F.κ j < F.κ i →
      1 ≤ (1 - (F.Nu C₀ j)⁻¹) / (1 - (F.Nu C₀ i)⁻¹) ∧
      (1 - (F.Nu C₀ j)⁻¹) / (1 - (F.Nu C₀ i)⁻¹) ≤ 1 / (F.κ j / F.κ i) ^ 2 ∧
      F.κ j / F.κ i ≤ F.Keff j / F.Keff i ∧ F.Keff j / F.Keff i ≤ 1 / (F.κ j / F.κ i)) ∧
    (ratioMatrix F.κ F.Keff).PosSemidef := by
  sorry

/-- **Theorem 1 (iv)**, the gradient-alignment floor, with equality exactly for `Kᵢ = Kⱼ`, and its
value `20/101` for `τ = 1/100`. -/
theorem gradient_alignment_floor {M : ℕ} (F : Flow M) (hF : F.Mixing) (i j : Fin M) :
    0 < 2 * √(F.κ j / F.κ i) / (1 + F.κ j / F.κ i) ∧
    2 * √(F.κ j / F.κ i) / (1 + F.κ j / F.κ i) ≤ |F.ρ i j| ∧
    (|F.ρ i j| = 2 * √(F.κ j / F.κ i) / (1 + F.κ j / F.κ i) ↔ F.K i = F.K j) ∧
    (F.κ j / F.κ i = 1 / 100 → 20 / 101 ≤ |F.ρ i j|) := by
  sorry

/-- **Theorem 1 (v)**, the oscillating shear, for `W ≠ 0`, `Gᵢ ≠ 0` and `k` a nonzero integer
multiple of `2π / L₁`. It satisfies all hypotheses, solves the forced Navier-Stokes equations, has
the printed diffusivities, attains the upper endpoint for `ω = 0`, approaches the lower one for `ω →
∞`, sweeps the interval `(τ, 1/τ]`, and attains Reynolds analogy and the floor of (iv) at `ω = k²
√(κᵢ κⱼ)`. -/
theorem shear_saturation {M : ℕ} {L : E3} {hL : ∀ k, 0 < L k} {t₀ W k : ℝ} {κ G : Fin M → ℝ}
    {n : ℤ} (hn : n ≠ 0) (hk : k = 2 * Real.pi * n / L 0) (hW : W ≠ 0) (hκ : ∀ i, 0 < κ i)
    (hG : ∀ i, G i ≠ 0) :
    (∀ ω, (shearFlow L hL t₀ W k ω κ G).Mixing) ∧
    (∀ ω ν t x, let F := shearFlow L hL t₀ W k ω κ G
      let f : E3 → E3 := fun y =>
        vert (W * (-ω * Real.sin (ω * t) + ν * k ^ 2 * Real.cos (ω * t)) * Real.cos (k * y 0))
      (∀ i, dot (F.u t x) (grad (fun y => F.u t y i) x) = 0) ∧
      (∀ i, dot (F.u t x) (grad (F.c i t) x) = 0) ∧ dvg f x = 0 ∧
      ∀ i, deriv (fun s => F.u s x i) t + dot (F.u t x) (grad (fun y => F.u t y i) x)
        = ν * lap (fun y => F.u t y i) x + f x i) ∧
    (∀ ω i, (shearFlow L hL t₀ W k ω κ G).K i = (if ω = 0 then W ^ 2 / 2 else W ^ 2 / 4)
      * (κ i * k ^ 2 / (ω ^ 2 + (κ i * k ^ 2) ^ 2))) ∧
    ∀ i j, κ j < κ i →
      (shearFlow L hL t₀ W k 0 κ G).K j / (shearFlow L hL t₀ W k 0 κ G).K i = 1 / (κ j / κ i) ∧
      Tendsto (fun ω => (shearFlow L hL t₀ W k ω κ G).K j / (shearFlow L hL t₀ W k ω κ G).K i) atTop
        (𝓝[>] (κ j / κ i)) ∧
      (fun ω => (shearFlow L hL t₀ W k ω κ G).K j / (shearFlow L hL t₀ W k ω κ G).K i) '' Ici 0
        = Ioc (κ j / κ i) (1 / (κ j / κ i)) ∧
      (shearFlow L hL t₀ W k (k ^ 2 * √(κ i * κ j)) κ G).K i
        = (shearFlow L hL t₀ W k (k ^ 2 * √(κ i * κ j)) κ G).K j ∧
      |(shearFlow L hL t₀ W k (k ^ 2 * √(κ i * κ j)) κ G).ρ i j|
        = 2 * √(κ j / κ i) / (1 + κ j / κ i) := by
  sorry

/-- **Theorem 2 (i)**. `G̃ ⪰ 0` and `A ⪰ 0`, where `Aᵢⱼ = ⟨(∇cᵢ/Gᵢ) · (∇cⱼ/Gⱼ)⟩`. -/
theorem gram_elliptope {M : ℕ} (F : Flow M) (hF : F.Mixing) :
    (ratioMatrix F.κ F.K).PosSemidef ∧ (kernelMatrix F.κ F.K).PosSemidef ∧
    ∀ i j, Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (fun k => grad (F.c i t) x k / F.g i 2) (fun k => grad (F.c j t) x k / F.g j 2)) atTop
      (𝓝 (kernelMatrix F.κ F.K i j)) := by
  sorry

/-- **Theorem 2 (ii)**, the feasible region for `κ₁ > κ₂ > κ₃ > 0` and `Kᵢ > 0`: `G̃ ⪰ 0` holds
exactly when all pairs satisfy the envelope and `det G̃ = 1 + 2 G̃₁₂ G̃₂₃ G̃₁₃ - G̃₁₂² - G̃₂₃² -
G̃₁₃² ≥ 0`. For `κ = (1, 1/10, 1/100)` and `K = (1, x, y)` with `x, y > 0` the determinant factors
as printed. -/
theorem three_scalar_region {κ K : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i) (hK : ∀ i, 0 < K i)
    (h01 : κ 1 < κ 0) (h12 : κ 2 < κ 1) :
    ((ratioMatrix κ K).PosSemidef ↔
      (∀ i j, κ j < κ i → κ j / κ i ≤ K j / K i ∧ K j / K i ≤ 1 / (κ j / κ i)) ∧
      0 ≤ 1 + 2 * ratioMatrix κ K 0 1 * ratioMatrix κ K 1 2 * ratioMatrix κ K 0 2
        - ratioMatrix κ K 0 1 ^ 2 - ratioMatrix κ K 1 2 ^ 2 - ratioMatrix κ K 0 2 ^ 2) ∧
    (ratioMatrix κ K).det
      = 1 + 2 * ratioMatrix κ K 0 1 * ratioMatrix κ K 1 2 * ratioMatrix κ K 0 2
        - ratioMatrix κ K 0 1 ^ 2 - ratioMatrix κ K 1 2 ^ 2 - ratioMatrix κ K 0 2 ^ 2 ∧
    ∀ x y : ℝ, 0 < x → 0 < y → (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, x, y]).det
      = -(81 * (101 * x - 10 * y - 10) * (10 * x * y + 10 * x - 101 * y))
        / (1234321 * x * y) := by
  sorry

/-- **Theorem 2 (ii)**, the forbidden triple for `κ = (1, 1/10, 1/100)`. `(K₁, K₂, K₃) = (1, 10, 1)`
satisfies all pairwise bounds and has `det G̃ = -6561/10201 < 0`. No flow as in Theorem 1 whose `κᵢ`
are in the ratio `1 : 1/10 : 1/100` has `Kᵢ` in the ratio `1 : 10 : 1`. The point `(11, 110.1)` of
the zero locus violates a pairwise bound. -/
theorem forbidden_triple :
    (let κ : Fin 3 → ℝ := ![1, 1 / 10, 1 / 100]
      let K : Fin 3 → ℝ := ![1, 10, 1]
      ∀ i j, κ j < κ i → κ j / κ i ≤ K j / K i ∧ K j / K i ≤ 1 / (κ j / κ i)) ∧
    (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 10, 1]).det = -6561 / 10201 ∧
    (∀ F : Flow 3, F.Mixing → ∀ r > 0, ∀ s > 0, F.κ = (fun i => r * ![1, 1 / 10, 1 / 100] i) →
      F.K ≠ fun i => s * ![1, 10, 1] i) ∧
    ((ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 11, 1101 / 10]).det = 0 ∧
      1 - ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 11, 1101 / 10] 0 1 ^ 2 = -109 / 1331 ∧
      ¬ (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 11, 1101 / 10]).PosSemidef) := by
  sorry

/-- **Theorem 2 (ii)**, last sentence, for `κ₁ = κ₂ > κ₃`. Every flow as in Theorem 1 has `K₁ = K₂`.
Then the first two rows of `G̃` coincide, `det G̃ = 0`, and `G̃ ⪰ 0` holds exactly when the pair
`(1, 3)` satisfies the envelope: the third-order condition adds nothing. -/
theorem coincident_diffusivities :
    (∀ F : Flow 3, F.Mixing → F.κ 0 = F.κ 1 → F.K 0 = F.K 1) ∧
    ∀ κ K : Fin 3 → ℝ, (∀ i, 0 < κ i) → (∀ i, 0 < K i) → κ 0 = κ 1 → K 0 = K 1 → κ 2 < κ 0 →
      ratioMatrix κ K 0 = ratioMatrix κ K 1 ∧ (ratioMatrix κ K).det = 0 ∧
      ((ratioMatrix κ K).PosSemidef ↔
        κ 2 / κ 0 ≤ K 2 / K 0 ∧ K 2 / K 0 ≤ 1 / (κ 2 / κ 0)) := by
  sorry

/-- **Theorem 2 (iii)**, rigid locking: for a saturated pair the principal minor with a further
index is `-(G̃ᵢₖ - G̃ⱼₖ)²`, so the two entries are equal. -/
theorem principal_minor_locking {M : ℕ} (F : Flow M) (hF : F.Mixing) {i j : Fin M}
    (hij : ratioMatrix F.κ F.K i j = 1) (k : Fin M) :
    ((ratioMatrix F.κ F.K).submatrix ![i, j, k] ![i, j, k]).det
      = -(ratioMatrix F.κ F.K i k - ratioMatrix F.κ F.K j k) ^ 2 ∧
    ratioMatrix F.κ F.K i k = ratioMatrix F.κ F.K j k := by
  sorry

/-- **Theorem 2 (iv)**, the shear family of Theorem 1 (v) stays on the singular boundary:
`rank G̃ ≤ 2`, so `det G̃ = 0` for three or more scalars. For `κ = (1, 1/10, 1/100)` it lies on the
hyperbola of the factorization. At the point `K = (1, 1, 9.1)` the matrix is positive semidefinite
with `det = 0` too. -/
theorem shear_singular_boundary {L : E3} {hL : ∀ k, 0 < L k} {t₀ W k : ℝ} {n : ℤ} (hn : n ≠ 0)
    (hk : k = 2 * Real.pi * n / L 0) (hW : W ≠ 0) :
    (∀ (M : ℕ) (κ G : Fin M → ℝ), (∀ i, 0 < κ i) → (∀ i, G i ≠ 0) → ∀ ω,
      (ratioMatrix κ (shearFlow L hL t₀ W k ω κ G).K).PosSemidef ∧
      (ratioMatrix κ (shearFlow L hL t₀ W k ω κ G).K).rank ≤ 2 ∧
      (3 ≤ M → (ratioMatrix κ (shearFlow L hL t₀ W k ω κ G).K).det = 0)) ∧
    (∀ G : Fin 3 → ℝ, (∀ i, G i ≠ 0) → ∀ ω,
      let K := (shearFlow L hL t₀ W k ω ![1, 1 / 10, 1 / 100] G).K
      10 * (K 1 / K 0) * (K 2 / K 0) + 10 * (K 1 / K 0) - 101 * (K 2 / K 0) = 0) ∧
    (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 1, 91 / 10]).PosSemidef ∧
    (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 1, 91 / 10]).det = 0 := by
  sorry

/-- **The energy budget** before Theorem 3, for `G_T, G_S ≠ 0`, unforced flow, zero net Poynting
flux and bounded kinetic and magnetic energy. The averages of the dissipation converge to `ε_tot`,
those of `w b` converge, and `ε_tot = ⟨w b⟩ = g (α ⟨w θ⟩ - β ⟨w s⟩) = g (β G_S K_S - α G_T K_T)`. -/
theorem energy_budget (D : DoubleDiffusion) (h : D.Solves) (hS : D.Stationary) (hT : D.GT ≠ 0)
    (hG : D.GS ≠ 0) :
    Tendsto (fun T => stAvg D.geo.region D.t₀ T fun t x => 2 * D.ν * strainSq (D.u t) x
        + D.η / (D.ρ₀ * D.μ₀) * dot (curl (D.B t) x) (curl (D.B t) x)) atTop (𝓝 D.εtot) ∧
    Tendsto (fun T => stAvg D.geo.region D.t₀ T fun t x => D.u t x 2 * D.b t x) atTop
      (𝓝 (longAvg D.geo.region D.t₀ fun t x => D.u t x 2 * D.b t x)) ∧
    D.εtot = longAvg D.geo.region D.t₀ (fun t x => D.u t x 2 * D.b t x) ∧
    D.εtot = D.gr * (D.α * longAvg D.geo.region D.t₀ (fun t x => D.u t x 2 * D.θ t x)
      - D.β * longAvg D.geo.region D.t₀ (fun t x => D.u t x 2 * D.s t x)) ∧
    D.εtot = D.gr * (D.β * D.GS * D.KS - D.α * D.GT * D.KT) := by
  sorry

/-- **Theorem 3 (i)**, salt fingering: the bounds in all three geometries. -/
theorem salt_fingering_bounds (D : DoubleDiffusion) (h : D.SaltFingering) :
    0 < D.KT ∧ 0 < D.KS ∧ D.KS ≠ D.KT ∧ D.Rρ < D.KS / D.KT ∧ D.KS / D.KT ≤ 1 / D.τ ∧
    D.τ * D.Rρ ≤ D.γSF ∧ D.γSF < 1 ∧
    √D.τ / (1 + D.τ) * (√D.Rρ + 1 / √D.Rρ) < D.flow.ρ 0 1 ∧
    2 * √D.τ / (1 + D.τ) < √D.τ / (1 + D.τ) * (√D.Rρ + 1 / √D.Rρ) ∧ D.Rρ < 1 / D.τ := by
  sorry

/-- **Theorem 3 (i)**, the total flux ratio, and no unforced stationary state with zero net Poynting
flux, `G_T, G_S > 0` and `ε_tot > 0` for `R_ρ ≥ 1/τ`. The printed bound holds without a condition on
the through-flow. That `R_ρ (K_T + κ_T) / (K_S + κ_S)` is the ratio of the total fluxes uses Lemma 2
(i), and with it the zero net through-flow in (P). -/
theorem salt_fingering_total (D : DoubleDiffusion) :
    (D.SaltFingering → D.τ * D.Rρ < D.Rρ * ((D.KT + D.κT) / (D.KS + D.κS)) ∧ ∀ C₀,
      (¬ D.geo.IsNeumann → D.flow.NoThroughFlow →
        D.γSFtot C₀ = D.Rρ * ((D.KT + D.κT) / (D.KS + D.κS))) ∧
      (D.geo.IsNeumann → D.γSFtot C₀ = D.Rρ / D.τ)) ∧
    (D.Solves → D.Stationary → 0 < D.GT → 0 < D.GS → 1 / D.τ ≤ D.Rρ → ¬ 0 < D.εtot) := by
  sorry

/-- **Theorem 3 (ii)**, semiconvection: the bounds in all three geometries, and the comparison of
`τ R₀` with `√τ`. -/
theorem semiconvection_bounds (D : DoubleDiffusion) (h : D.Semiconvection) :
    0 < D.KT ∧ 0 < D.KS ∧ D.KS ≠ D.KT ∧ D.τ ≤ D.KS / D.KT ∧ D.KS / D.KT < 1 / D.R₀ ∧
    D.τ * D.R₀ ≤ D.γODDC ∧ D.γODDC < 1 ∧
    √D.τ / (1 + D.τ) * (√D.R₀ + 1 / √D.R₀) < D.flow.ρ 0 1 ∧
    2 * √D.τ / (1 + D.τ) < √D.τ / (1 + D.τ) * (√D.R₀ + 1 / √D.R₀) ∧ D.R₀ < 1 / D.τ ∧
    (√D.τ < D.τ * D.R₀ ↔ 1 / √D.τ < D.R₀) ∧ (D.τ * D.R₀ < √D.τ ↔ D.R₀ < 1 / √D.τ) := by
  sorry

/-- **Theorem 3 (ii)**, the total flux ratio, and no unforced stationary state with zero net
Poynting flux, `G_T, G_S < 0` and `ε_tot > 0` for `R₀ ≥ 1/τ`. The bounds for `R₀ (K_S + κ_S) / (K_T
+ κ_T)` hold without a condition on the through-flow. The printed form with the Nusselt numbers uses
Lemma 2 (i), and with it the zero net through-flow in (P). -/
theorem semiconvection_total (D : DoubleDiffusion) :
    (D.Semiconvection → (D.τ * D.R₀ ≤ D.R₀ * ((D.KS + D.κS) / (D.KT + D.κT)) ∧
        D.R₀ * ((D.KS + D.κS) / (D.KT + D.κT)) < 1) ∧ ∀ C₀,
      (¬ D.geo.IsNeumann → D.flow.NoThroughFlow →
        D.γODDCtot C₀ = D.τ * D.R₀ * (D.flow.Nu C₀ 1 / D.flow.Nu C₀ 0) ∧
        D.τ * D.R₀ ≤ D.γODDCtot C₀ ∧ D.γODDCtot C₀ < 1) ∧
      (D.geo.IsNeumann → D.γODDCtot C₀ = D.τ * D.R₀ ∧ D.γODDCtot C₀ < 1)) ∧
    (D.Solves → D.Stationary → D.GT < 0 → D.GS < 0 → 1 / D.τ ≤ D.R₀ → ¬ 0 < D.εtot) := by
  sorry

/-- **Theorem 4 (i)**, the conditional squeeze pinch. Along a branch of salt-fingering states, which
always lies in `1 < R_ρ < 1/τ`, that comes arbitrarily close to `1/τ`, the turbulent flux ratio
tends to `1` from below, and it is not decreasing throughout. A continuous branch on `[R₀, 1/τ)`
with an observed decrease has an interior minimizer on a compact subinterval `[R₀, R₂]`. -/
theorem squeeze_pinch {τ : ℝ} {A : Set ℝ} {st : ℝ → DoubleDiffusion}
    (h : SaltFingerBranch τ A st) :
    A ⊆ Ioo 1 (1 / τ) ∧
    (1 / τ ∈ closure A →
      Tendsto (fun R => (st R).γSF) (𝓝[A] (1 / τ)) (𝓝[<] 1) ∧
      ¬ AntitoneOn (fun R => (st R).γSF) A) ∧
    (∀ R₀ R₁, R₀ < R₁ → R₁ < 1 / τ → Ico R₀ (1 / τ) ⊆ A →
      ContinuousOn (fun R => (st R).γSF) (Ico R₀ (1 / τ)) → (st R₁).γSF < (st R₀).γSF →
      ∃ R₂ ∈ Ioo R₁ (1 / τ), ∃ Rm ∈ Ioo R₀ R₂,
        IsMinOn (fun R => (st R).γSF) (Icc R₀ R₂) Rm) := by
  sorry

/-- **Theorem 4 (ii)**, the thermal-flux-to-dissipation floor. All denominators are positive. -/
theorem flux_dissipation_floor (D : DoubleDiffusion) (h : D.SaltFingering) :
    D.BT = D.α * D.gr * D.GT * D.KT ∧
    D.εtot = D.β * D.gr * D.GS * D.KS - D.α * D.gr * D.GT * D.KT ∧
    D.ΓSF = D.γSF / (1 - D.γSF) ∧ 0 < 1 - D.γSF ∧
    D.τ * D.Rρ / (1 - D.τ * D.Rρ) ≤ D.ΓSF ∧ 0 < 1 - D.τ * D.Rρ ∧
    (1 / 6 < D.τ * D.Rρ → 1 / 5 < D.ΓSF) := by
  sorry

/-- **Theorem 4 (ii)**, last sentence: `Γ_SF` diverges along every branch that approaches
`R_ρ = 1/τ`. (If `1/τ` is not in the closure of `A`, there is nothing to approach, and the statement
is empty.) -/
theorem flux_dissipation_diverges {τ : ℝ} {A : Set ℝ} {st : ℝ → DoubleDiffusion}
    (h : SaltFingerBranch τ A st) :
    Tendsto (fun R => (st R).ΓSF) (𝓝[A] (1 / τ)) atTop := by
  sorry

/-- **Theorem 5**, for two scalars (`0` is heat, `1` is salt) in any stationary flow, forced or not,
with vertical nonzero mean gradients and `β > 0`: the mean square of the gradient of `b̃ = α θ - β
s`, its zero at `R_ρ = K_S / K_T = 1/τ`, and the diffusive term `χ` of the buoyancy variance, which
is negative for `R_ρ > 1` and `K_S > R_ρ K_T`. The averages converge. -/
theorem buoyancy_gradient_norm (F : Flow 2) (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary)
    (hV : F.Vertical) {α β : ℝ} (hβ : 0 < β) :
    let Rρ := α * F.g 0 2 / (β * F.g 1 2)
    let τ := F.κ 1 / F.κ 0
    let N := longAvg F.geo.region F.t₀ fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
    let χ := longAvg F.geo.region F.t₀ fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (fun k => α * F.κ 0 * grad (F.c 0 t) x k - β * F.κ 1 * grad (F.c 1 t) x k)
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)) atTop (𝓝 N) ∧
    N = (β * F.g 1 2) ^ 2 / F.κ 0 * ((Rρ ^ 2 - 2 * Rρ / (1 + τ)) * F.K 0
      + (1 / τ - 2 * Rρ / (1 + τ)) * F.K 1) ∧ 0 ≤ N ∧
    (Rρ = 1 / τ → F.K 1 = F.K 0 / τ → N = 0) ∧
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (fun k => α * F.κ 0 * grad (F.c 0 t) x k - β * F.κ 1 * grad (F.c 1 t) x k)) atTop (𝓝 χ) ∧
    χ = (β * F.g 1 2) ^ 2 * (Rρ - 1) * (Rρ * F.K 0 - F.K 1) ∧
    (1 < Rρ → Rρ * F.K 0 < F.K 1 → χ < 0) := by
  sorry

/-- **Theorem 5**, salt fingering: `K_S > R_ρ K_T`, and `χ < 0`. -/
theorem buoyancy_diffusive_negative (D : DoubleDiffusion) (h : D.SaltFingering) :
    D.Rρ * D.KT < D.KS ∧
    (longAvg D.geo.region D.t₀ fun t x =>
      dot (grad (fun y => D.α * D.θ t y - D.β * D.s t y) x)
        (fun k => D.α * D.κT * grad (D.θ t) x k - D.β * D.κS * grad (D.s t) x k)) < 0 := by
  sorry

/-- **Theorem 5**, the density-compensated mode is realized by the steady shear `u = W cos(k x) ẑ`
in the periodic box, for all `κ_T > 0`, `0 < τ < 1`, `α, β > 0`, `G_S ≠ 0`, `W ≠ 0` and `k` a
nonzero integer multiple of `2π / L₁`, with `G_T = β G_S / (α τ)`. It has `R_ρ = K_S / K_T = 1/τ`,
its buoyancy `α θ - β s` is zero everywhere, it solves the Boussinesq momentum equation with the
steady body force `ν k² W cos(k x) ẑ`, and the mean square of its buoyancy gradient is zero. -/
theorem compensated_mode {L : E3} {hL : ∀ k, 0 < L k} {t₀ W k : ℝ} {n : ℤ} (hn : n ≠ 0)
    (hk : k = 2 * Real.pi * n / L 0) (hW : W ≠ 0) {κT τ α β G : ℝ} (hκ : 0 < κT) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hα : 0 < α) (hβ : 0 < β) (hG : G ≠ 0) :
    let F := shearFlow L hL t₀ W k 0 ![κT, τ * κT] ![β * G / (α * τ), G]
    F.Mixing ∧ F.κ 1 / F.κ 0 = τ ∧ α * F.g 0 2 / (β * F.g 1 2) = 1 / τ ∧ F.K 1 / F.K 0 = 1 / τ ∧
    (∀ t x, F.u t x = vert (W * Real.cos (k * x 0)) ∧ (∀ i, F.c i t x = F.c i t₀ x) ∧
      α * F.c 0 t x - β * F.c 1 t x = 0) ∧
    (∀ ν gr t x i, deriv (fun s => F.u s x i) t + dot (F.u t x) (grad (fun y => F.u t y i) x)
      = ν * lap (fun y => F.u t y i) x + vert (gr * (α * F.c 0 t x - β * F.c 1 t x)) i
        + vert (ν * k ^ 2 * W * Real.cos (k * x 0)) i) ∧
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)) atTop (𝓝 0) := by
  sorry

/-- **Theorem 6**, non-parallel mean gradients. The hypothesis `Kᵢᵢ > 0` is the printed one. For
parallel gradients `gᵢ = Gᵢ e` the matrix reduces to `sgn(Gᵢ Gⱼ) G̃ᵢⱼ`. -/
theorem nonparallel_elliptope {M : ℕ} (F : Flow M) (hF : F.SolvesOn (Ici F.t₀))
    (hS : F.Stationary) (hg : ∀ i, F.g i ≠ 0) (hK : ∀ i, 0 < F.Kcross i i) :
    (∀ i, F.Kcross i i = -dot (F.g i) (F.flux i) / len (F.g i) ^ 2) ∧
    (∀ i j, F.ρ i j = 2 * √(F.κ i * F.κ j) / (F.κ i + F.κ j)
      * (F.Kcross i j / √(F.Kcross i i * F.Kcross j j)) ∧ |F.ρ i j| ≤ 1) ∧
    (Matrix.of F.ρ).PosSemidef ∧
    (∀ i j, |F.Kcross i j| ≤ (F.κ i + F.κ j) / (2 * √(F.κ i * F.κ j))
      * √(F.Kcross i i * F.Kcross j j)) ∧
    ∀ (e : E3) (G : Fin M → ℝ), dot e e = 1 → (∀ i, F.g i = fun k => G i * e k) → ∀ i j,
      F.ρ i j = Real.sign (G i * G j) * ratioMatrix F.κ (fun m => F.Kcross m m) i j := by
  sorry

/-- **Theorem 7**, the finite-window identity, without stationarity. The hypothesis on the gradient
is the printed one, `∇cᵢ ≢ 0` on the window: a region with a piecewise `C¹` boundary is the closure
of its interior. -/
theorem finite_window_identity {M : ℕ} (F : Flow M) {T : ℝ} (hT : 0 < T)
    (hF : F.SolvesOn (Icc F.t₀ (F.t₀ + T))) (hV : F.Vertical)
    (hne : ∀ i, ∃ t ∈ Icc F.t₀ (F.t₀ + T), ∃ x ∈ closure (interior F.geo.region),
      grad (F.c i t) x ≠ 0) :
    (∀ i, F.windowKdiss T i = F.κ i * F.windowCorr T i i / F.g i 2 ^ 2 ∧
      0 < F.windowKdiss T i) ∧
    (∀ i j, F.windowρ T i j = Real.sign (F.g i 2 * F.g j 2)
      * (√(F.κ i * F.κ j) / (F.κ i + F.κ j))
      * ((F.windowK T i + F.windowK T j + F.windowδ T i j)
        / √(F.windowKdiss T i * F.windowKdiss T j)) ∧ |F.windowρ T i j| ≤ 1) ∧
    (Matrix.of (F.windowρ T)).PosSemidef := by
  sorry

end MixingLaw
