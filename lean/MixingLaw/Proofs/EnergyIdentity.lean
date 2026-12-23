/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.VectorIdentities

@[expose] public section

/-!
# The energy identity at one time

The time derivative of the kinetic and magnetic energy density is a combination of divergences of
fields without outflux, plus the buoyancy work, minus the dissipation.
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-- Boundary points belong to the region. -/
lemma Geometry.onBoundary_region (Γ : Geometry) : Γ.OnBoundary fun _ x => x ∈ Γ.region := by
  cases Γ with
  | box L hL => trivial
  | layer plates side H hH =>
    have h1 : ∀ y ∈ side.base, ∀ z ∈ Icc 0 H, atHeight y z ∈ layerRegion side.base H :=
      fun y hy z hz => ⟨by rw [atHeight_hor]; exact hy, hz⟩
    have h2 : ∀ y ∈ side.base, atHeight y 0 ∈ layerRegion side.base H ∧
        atHeight y H ∈ layerRegion side.base H := fun y hy =>
      ⟨h1 y hy 0 ⟨le_rfl, hH.le⟩, h1 y hy H ⟨hH.le, le_rfl⟩⟩
    cases side with
    | periodic ℓ hℓ => exact ⟨h2, trivial⟩
    | walls S =>
      have h3 : ∀ᵐ y ∂S.arc, y ∈ frontier S.carrier := S.arc_frontier
      exact ⟨h2, h3.mono fun y hy z hz =>
        h1 y (S.isCompact.isClosed.frontier_subset hy) z hz⟩

namespace DoubleDiffusion

variable (D : DoubleDiffusion)

/-- The six fluxes of the energy budget. -/
noncomputable def energyFlux (t : ℝ) : Fin 6 → E3 → E3 :=
  ![fun y k => dot (D.u t y) (D.u t y) / 2 * D.u t y k,
    fun y k => D.p t y * D.u t y k,
    fun y k => ∑ i, strain (D.u t) y i k * D.u t y i,
    fun y k => dvg (D.u t) y * D.u t y k,
    fun y k => dvg (D.B t) y * D.B t y k,
    fun y => cross (D.electric t y) (D.B t y)]

/-- Their coefficients. -/
noncomputable def energyCoeff : Fin 6 → ℝ :=
  ![-1, -1, 2 * D.ν, -D.ν, D.η * (D.ρ₀ * D.μ₀)⁻¹, -(D.ρ₀ * D.μ₀)⁻¹]

variable {D}

section

variable (h : D.Solves)
include h

lemma Solves.u_slice (t : ℝ) : ContDiff ℝ 2 (D.u t) :=
  h.u_smooth.comp (contDiff_const.prodMk contDiff_id)

lemma Solves.B_slice (t : ℝ) : ContDiff ℝ 2 (D.B t) :=
  h.B_smooth.comp (contDiff_const.prodMk contDiff_id)

lemma Solves.p_slice (t : ℝ) : ContDiff ℝ 1 (D.p t) := slice_contDiff h.p_smooth t

lemma Solves.electric_contDiff (t : ℝ) : ContDiff ℝ 1 (D.electric t) := by
  have h1 := contDiff_pi.1 (cross_contDiff ((h.u_slice t).of_le one_le_two)
    ((h.B_slice t).of_le one_le_two))
  have h2 := contDiff_pi.1 (curl_contDiff (h.B_slice t))
  exact contDiff_pi.2 fun i => (h1 i).neg.add (contDiff_const.mul (h2 i))

lemma Solves.energyFlux_contDiff (t : ℝ) (m : Fin 6) : ContDiff ℝ 1 (D.energyFlux t m) := by
  have u2 := h.u_slice t
  have u1 := u2.of_le one_le_two
  have B2 := h.B_slice t
  have B1 := B2.of_le one_le_two
  have uk := contDiff_pi.1 u1
  have Bk := contDiff_pi.1 B1
  have hsq : ContDiff ℝ 1 fun y => dot (D.u t y) (D.u t y) / 2 :=
    (ContDiff.sum fun k _ => (uk k).mul (uk k)).div_const 2
  fin_cases m
  · exact contDiff_pi.2 fun k => hsq.mul (uk k)
  · exact contDiff_pi.2 fun k => (h.p_slice t).mul (uk k)
  · refine contDiff_pi.2 fun k => ?_
    show ContDiff ℝ 1 fun y => ∑ i, strain (D.u t) y i k * D.u t y i
    exact ContDiff.sum fun i _ => (strain_contDiff u2 i k).mul (uk i)
  · exact contDiff_pi.2 fun k => (dvg_contDiff u2).mul (uk k)
  · exact contDiff_pi.2 fun k => (dvg_contDiff B2).mul (Bk k)
  · exact cross_contDiff (h.electric_contDiff t) B1

lemma Solves.energyFlux_periodic {t : ℝ} (ht : t ≥ D.t₀) (m : Fin 6) :
    D.geo.Periodic (D.energyFlux t m) := by
  have pu : D.geo.Periodic (D.u t) := (h.scalars.u_boundary t ht).1
  have pp := h.p_periodic t ht
  have pB := h.B_periodic t ht
  have pc : ∀ {V : E3 → E3}, D.geo.Periodic V → ∀ i, D.geo.Periodic fun y => V y i := by
    intro V hV i
    rw [Geometry.periodic_iff] at hV ⊢
    exact fun v hv x => congrFun (hV v hv x) i
  have pu' := fun i k => D.geo.periodic_pd (pc pu i) k
  have pB' := fun i k => D.geo.periodic_pd (pc pB i) k
  simp only [Geometry.periodic_iff] at pu pp pB pu' pB' ⊢
  intro v hv x
  have e1 := pu v hv x
  have e2 := pp v hv x
  have e3 := pB v hv x
  have e4 := fun i k => pu' i k v hv x
  have e5 := fun i k => pB' i k v hv x
  fin_cases m
  · funext k
    show dot (D.u t (x + v)) (D.u t (x + v)) / 2 * D.u t (x + v) k = _
    rw [e1]; rfl
  · funext k
    show D.p t (x + v) * D.u t (x + v) k = _
    rw [e1, e2]; rfl
  · funext k
    show ∑ i, strain (D.u t) (x + v) i k * D.u t (x + v) i = _
    simp only [strain, e1, e4]; rfl
  · funext k
    show dvg (D.u t) (x + v) * D.u t (x + v) k = _
    simp only [dvg, e1, e4]; rfl
  · funext k
    show dvg (D.B t) (x + v) * D.B t (x + v) k = _
    simp only [dvg, e3, e5]; rfl
  · show cross (D.electric t (x + v)) (D.B t (x + v)) = _
    have e6 : D.electric t (x + v) = D.electric t x := by
      funext i
      simp only [electric, curl, e1, e3, e5]
    rw [e6, e3]; rfl

lemma Solves.energyFlux_integral {t : ℝ} (ht : t ≥ D.t₀) (m : Fin 6) :
    ∫ x in D.geo.region, dvg (D.energyFlux t m) x = 0 := by
  have hc := h.energyFlux_contDiff t m
  have hp := h.energyFlux_periodic ht m
  have bu : D.geo.OnBoundary fun n x => dot (D.u t x) n = 0 := (h.scalars.u_boundary t ht).2
  have hmul : ∀ {φ : E3 → ℝ} {V : E3 → E3}, D.geo.OnBoundary (fun n x => φ x = 0 ∨ dot (V x) n = 0) →
      D.geo.OnBoundary fun n x => dot (fun k => φ x * V x k) n = 0 := by
    intro φ V hb
    refine hb.mono fun n x hx => ?_
    show dot (fun k => φ x * V x k) n = 0
    rw [dot_smul_left]
    exact mul_eq_zero.2 hx
  fin_cases m
  · exact D.geo.integral_dvg_eq_zero hc hp (hmul (bu.mono fun _ _ h => Or.inr h))
  · exact D.geo.integral_dvg_eq_zero hc hp (hmul (bu.mono fun _ _ h => Or.inr h))
  · refine D.geo.integral_dvg_eq_zero hc hp ((h.walls t ht).mono fun n x hx => ?_)
    show dot (fun k => ∑ i, strain (D.u t) x i k * D.u t x i) n = 0
    rcases hx with hx | ⟨h1, h2⟩
    · simp [hx, dot]
    · have h3 := h2 _ h1
      simp only [dot, Fin.sum_univ_three] at h3 ⊢
      linear_combination h3
  · exact D.geo.integral_dvg_eq_zero hc hp (hmul (bu.mono fun _ _ h => Or.inr h))
  · exact D.geo.integral_dvg_eq_zero hc hp
      (hmul (D.geo.onBoundary_region.mono fun _ x hx => Or.inl (h.div_B t ht x hx)))
  · exact (D.geo.integral_dvg hc hp).trans (h.poynting t ht)

/-- The energy identity in the region. -/
lemma Solves.energy_pointwise {t : ℝ} (ht : t ≥ D.t₀) {x : E3} (hx : x ∈ D.geo.region) :
    deriv (fun r => dot (D.u r x) (D.u r x) / 2
        + (D.ρ₀ * D.μ₀)⁻¹ * (dot (D.B r x) (D.B r x) / 2)) t
      = (∑ m, D.energyCoeff m * dvg (D.energyFlux t m) x)
        + (D.u t x 2 * D.b t x - (2 * D.ν * strainSq (D.u t) x
          + D.η / (D.ρ₀ * D.μ₀) * dot (curl (D.B t) x) (curl (D.B t) x))) := by
  have u2 := h.u_slice t
  have u1 := u2.of_le one_le_two
  have B2 := h.B_slice t
  have B1 := B2.of_le one_le_two
  have uk := contDiff_pi.1 u1
  have hdu : dvg (D.u t) x = 0 := h.scalars.div_free t ht x hx
  have hdB : dvg (D.B t) x = 0 := h.div_B t ht x hx
  -- time derivatives
  have du : ∀ i, HasDerivAt (fun r => D.u r x i) (deriv (fun r => D.u r x i) t) t := fun i =>
    (deriv_eq_joint (f := fun r y => D.u r y i)
      ((contDiff_pi.1 h.u_smooth i).of_le one_le_two) t x).differentiableAt.hasDerivAt
  have dB : ∀ i, HasDerivAt (fun r => D.B r x i) (deriv (fun r => D.B r x i) t) t := fun i =>
    (deriv_eq_joint (f := fun r y => D.B r y i)
      ((contDiff_pi.1 h.B_smooth i).of_le one_le_two) t x).differentiableAt.hasDerivAt
  have de : deriv (fun r => dot (D.u r x) (D.u r x) / 2
        + (D.ρ₀ * D.μ₀)⁻¹ * (dot (D.B r x) (D.B r x) / 2)) t
      = dot (D.u t x) (fun i => deriv (fun r => D.u r x i) t)
        + (D.ρ₀ * D.μ₀)⁻¹ * dot (D.B t x) (fun i => deriv (fun r => D.B r x i) t) := by
    simp only [dot, Fin.sum_univ_three]
    rw [(((((du 0).fun_mul (du 0)).fun_add ((du 1).fun_mul (du 1))).fun_add
      ((du 2).fun_mul (du 2))).div_const 2 |>.fun_add
      (((((dB 0).fun_mul (dB 0)).fun_add ((dB 1).fun_mul (dB 1))).fun_add
      ((dB 2).fun_mul (dB 2))).div_const 2 |>.const_mul (D.ρ₀ * D.μ₀)⁻¹)).deriv]
    ring
  -- the six divergences
  have hsq : ContDiff ℝ 1 fun y => dot (D.u t y) (D.u t y) / 2 :=
    (ContDiff.sum fun k _ => (uk k).mul (uk k)).div_const 2
  have gsq : ∀ k, grad (fun y => dot (D.u t y) (D.u t y) / 2) x k
      = ∑ i, D.u t x i * pd k (fun y => D.u t y i) x := fun k => by
    show pd k (fun y => (∑ i, D.u t y i * D.u t y i) / 2) x = _
    rw [pd_div_two (ContDiff.sum fun i _ => (uk i).mul (uk i)),
      pd_sum fun i => (uk i).mul (uk i)]
    simp only [pd_mul (uk _) (uk _), Fin.sum_univ_three]
    ring
  have f0 : dvg (D.energyFlux t 0) x
      = ∑ k, D.u t x k * ∑ i, D.u t x i * pd k (fun y => D.u t y i) x := by
    have := dvg_smul hsq u1 x
    rw [hdu, mul_zero, zero_add] at this
    exact this.trans (Finset.sum_congr rfl fun k _ => by rw [gsq])
  have f1 : dvg (D.energyFlux t 1) x = dot (D.u t x) (grad (D.p t) x) := by
    have := dvg_smul (h.p_slice t) u1 x
    rw [hdu, mul_zero, zero_add] at this
    exact this
  have f2 : 2 * dvg (D.energyFlux t 2) x = _ := dvg_strain u2 x
  have f3 : dvg (D.energyFlux t 3) x = dot (D.u t x) (grad (dvg (D.u t)) x) := by
    have := dvg_smul (dvg_contDiff u2) u1 x
    rw [hdu, mul_zero, zero_add] at this
    exact this
  have f4 : dvg (D.energyFlux t 4) x = dot (D.B t x) (grad (dvg (D.B t)) x) := by
    have := dvg_smul (dvg_contDiff B2) B1 x
    rw [hdB, mul_zero, zero_add] at this
    exact this
  have f5 : dvg (D.energyFlux t 5) x = _ := dvg_cross (h.electric_contDiff t) B1 x
  have cE : ∀ i, curl (D.electric t) x i = -curl (fun y => cross (D.u t y) (D.B t y)) x i
      + D.η * (pd i (dvg (D.B t)) x - lap (fun y => D.B t y i) x) := by
    have hX := contDiff_pi.1 (cross_contDiff u1 B1)
    have hC := contDiff_pi.1 (curl_contDiff B2)
    have hp : ∀ i k, pd k (fun y => D.electric t y i) x
        = -pd k (fun y => cross (D.u t y) (D.B t y) i) x
          + D.η * pd k (fun y => curl (D.B t) y i) x := fun i k => by
      have h1 := pd_add ((contDiff_const (c := (-1 : ℝ))).mul (hX i))
        ((contDiff_const (c := D.η)).mul (hC i)) k x
      rw [pd_const_mul _ (hX i), pd_const_mul _ (hC i)] at h1
      rw [show (fun y => D.electric t y i) = fun y => -1 * cross (D.u t y) (D.B t y) i
        + D.η * curl (D.B t) y i from funext fun y => by simp only [electric]; ring, h1]
      ring
    intro i
    rw [← curl_curl B2 x i]
    fin_cases i
    · show pd 1 (fun y => D.electric t y 2) x - pd 2 (fun y => D.electric t y 1) x
        = -(pd 1 (fun y => cross (D.u t y) (D.B t y) 2) x
            - pd 2 (fun y => cross (D.u t y) (D.B t y) 1) x)
          + D.η * (pd 1 (fun y => curl (D.B t) y 2) x - pd 2 (fun y => curl (D.B t) y 1) x)
      rw [hp, hp]; ring
    · show pd 2 (fun y => D.electric t y 0) x - pd 0 (fun y => D.electric t y 2) x
        = -(pd 2 (fun y => cross (D.u t y) (D.B t y) 0) x
            - pd 0 (fun y => cross (D.u t y) (D.B t y) 2) x)
          + D.η * (pd 2 (fun y => curl (D.B t) y 0) x - pd 0 (fun y => curl (D.B t) y 2) x)
      rw [hp, hp]; ring
    · show pd 0 (fun y => D.electric t y 1) x - pd 1 (fun y => D.electric t y 0) x
        = -(pd 0 (fun y => cross (D.u t y) (D.B t y) 1) x
            - pd 1 (fun y => cross (D.u t y) (D.B t y) 0) x)
          + D.η * (pd 0 (fun y => curl (D.B t) y 1) x - pd 1 (fun y => curl (D.B t) y 0) x)
      rw [hp, hp]; ring
  -- the equations
  have mom := h.momentum t ht x hx
  have ind := h.induction t ht x hx
  have eZ : (∑ m, D.energyCoeff m * dvg (D.energyFlux t m) x)
      = -dvg (D.energyFlux t 0) x - dvg (D.energyFlux t 1) x
        + D.ν * (2 * dvg (D.energyFlux t 2) x) - D.ν * dvg (D.energyFlux t 3) x
        + D.η * (D.ρ₀ * D.μ₀)⁻¹ * dvg (D.energyFlux t 4) x
        - (D.ρ₀ * D.μ₀)⁻¹ * dvg (D.energyFlux t 5) x := by
    rw [Fin.sum_univ_six]
    show -1 * dvg (D.energyFlux t 0) x + -1 * dvg (D.energyFlux t 1) x
      + 2 * D.ν * dvg (D.energyFlux t 2) x + -D.ν * dvg (D.energyFlux t 3) x
      + D.η * (D.ρ₀ * D.μ₀)⁻¹ * dvg (D.energyFlux t 4) x
      + -(D.ρ₀ * D.μ₀)⁻¹ * dvg (D.energyFlux t 5) x = _
    ring
  rw [de, eZ, f0, f1, f2, f3, f4, f5, div_eq_mul_inv, mul_inv]
  have m0 := mom 0
  have m1 := mom 1
  have m2 := mom 2
  have i0 := ind 0
  have i1 := ind 1
  have i2 := ind 2
  simp only [dot, Fin.sum_univ_three, cE, electric]
  generalize curl (fun y => cross (D.u t y) (D.B t y)) x = X at *
  simp only [current, dot, grad, vert, cross, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at m0 m1 m2 i0 i1 i2 ⊢
  linear_combination D.u t x 0 * m0 + D.u t x 1 * m1 + D.u t x 2 * m2
    + D.ρ₀⁻¹ * D.μ₀⁻¹ * (D.B t x 0 * i0 + D.B t x 1 * i1 + D.B t x 2 * i2)

end

end DoubleDiffusion

end MixingLaw
