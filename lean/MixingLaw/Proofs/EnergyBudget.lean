/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.EnergyIdentity

@[expose] public section

/-!
# The energy budget of unforced Boussinesq flow

It is proved from the momentum equation with rotation and Lorentz force, the induction equation and
the wall conditions, first on finite windows and then for the long-time averages.
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

namespace DoubleDiffusion

section

variable {D : DoubleDiffusion} (h : D.Solves)
include h

lemma Solves.u_joint (k : Fin 3) : ContDiff ℝ 1 (fun p : ℝ × E3 => D.u p.1 p.2 k) :=
  (contDiff_pi.1 h.u_smooth k).of_le one_le_two

lemma Solves.B_joint (k : Fin 3) : ContDiff ℝ 1 (fun p : ℝ × E3 => D.B p.1 p.2 k) :=
  (contDiff_pi.1 h.B_smooth k).of_le one_le_two

lemma Solves.work_continuous : Continuous (fun p : ℝ × E3 => D.u p.1 p.2 2 * D.b p.1 p.2) := by
  have h0 : Continuous (fun p : ℝ × E3 => D.θ p.1 p.2) := (h.scalars.c_smooth 0).continuous
  have h1 : Continuous (fun p : ℝ × E3 => D.s p.1 p.2) := (h.scalars.c_smooth 1).continuous
  exact (h.u_joint 2).continuous.mul
    (continuous_const.mul ((continuous_const.mul h0).sub (continuous_const.mul h1)))

lemma Solves.dissipation_continuous : Continuous (fun p : ℝ × E3 =>
    2 * D.ν * strainSq (D.u p.1) p.2
      + D.η / (D.ρ₀ * D.μ₀) * dot (curl (D.B p.1) p.2) (curl (D.B p.1) p.2)) := by
  have hu : ∀ i k, Continuous (fun p : ℝ × E3 => pd k (fun y => D.u p.1 y i) p.2) := fun i k =>
    (pd_joint_contDiff (m := 1) (f := fun t y => D.u t y i) (contDiff_pi.1 h.u_smooth i)
      (by norm_num) k).continuous
  have hB : ∀ i k, Continuous (fun p : ℝ × E3 => pd k (fun y => D.B p.1 y i) p.2) := fun i k =>
    (pd_joint_contDiff (m := 1) (f := fun t y => D.B t y i) (contDiff_pi.1 h.B_smooth i)
      (by norm_num) k).continuous
  have hc : ∀ i, Continuous (fun p : ℝ × E3 => curl (D.B p.1) p.2 i) := by
    intro i
    fin_cases i
    · exact (hB 2 1).sub (hB 1 2)
    · exact (hB 0 2).sub (hB 2 0)
    · exact (hB 1 0).sub (hB 0 1)
  have hs : Continuous (fun p : ℝ × E3 => strainSq (D.u p.1) p.2) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((hu i j).add (hu j i)).div_const 2).pow 2
  exact (continuous_const.mul hs).add
    (continuous_const.mul (continuous_finsetSum _ fun k _ => (hc k).mul (hc k)))

end

/-- The energy budget on a finite window. -/
theorem energy_window (D : DoubleDiffusion) (h : D.Solves) {T : ℝ} (hT : 0 < T) :
    drift D.geo.region D.t₀ T (fun t x => dot (D.u t x) (D.u t x) / 2
        + (D.ρ₀ * D.μ₀)⁻¹ * (dot (D.B t x) (D.B t x) / 2))
      = stAvg D.geo.region D.t₀ T (fun t x => D.u t x 2 * D.b t x)
        - stAvg D.geo.region D.t₀ T (fun t x => 2 * D.ν * strainSq (D.u t) x
          + D.η / (D.ρ₀ * D.μ₀) * dot (curl (D.B t) x) (curl (D.B t) x)) := by
  have hΩ := D.geo.region_compact
  have hu := h.u_joint
  have hB := h.B_joint
  have he : ContDiff ℝ 1 (fun p : ℝ × E3 => dot (D.u p.1 p.2) (D.u p.1 p.2) / 2
      + (D.ρ₀ * D.μ₀)⁻¹ * (dot (D.B p.1 p.2) (D.B p.1 p.2) / 2)) :=
    ((ContDiff.sum fun k _ => (hu k).mul (hu k)).div_const 2).add
      (contDiff_const.mul ((ContDiff.sum fun k _ => (hB k).mul (hB k)).div_const 2))
  rw [← stAvg_sub hΩ h.work_continuous h.dissipation_continuous]
  refine budget (Z := fun t x => ∑ m, D.energyCoeff m * dvg (D.energyFlux t m) x) hΩ he
    (h.work_continuous.sub h.dissipation_continuous) hT.le (fun t _ => ?_) (fun t ht => ?_)
    fun t ht x hx => h.energy_pointwise ht.1 hx
  · exact (continuous_finsetSum _ fun m _ => continuous_const.mul
      (dvg_continuous (h.energyFlux_contDiff t m))).continuousOn.integrableOn_compact hΩ
  · rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun m _ => ?_
      rw [integral_const_mul, h.energyFlux_integral ht.1 m, mul_zero]
    · exact fun m _ => (continuous_const.mul
        (dvg_continuous (h.energyFlux_contDiff t m))).continuousOn.integrableOn_compact hΩ

/-- The averages of the work of the buoyancy converge, to `g (α ⟨w θ⟩ - β ⟨w s⟩)`. -/
lemma work_tendsto (D : DoubleDiffusion) (h : D.Solves) (hS : D.Stationary) :
    Tendsto (fun T => stAvg D.geo.region D.t₀ T (fun t x => D.u t x 2 * D.b t x)) atTop
      (𝓝 (D.gr * (D.α * D.flow.flux 0 2 - D.β * D.flow.flux 1 2))) := by
  have hΩ := D.geo.region_compact
  have h0 := hS.scalars.flux_tendsto 0 2
  have h1 := hS.scalars.flux_tendsto 1 2
  refine (((h0.const_mul D.α).sub (h1.const_mul D.β)).const_mul D.gr).congr fun T => ?_
  have c0 := h.scalars.flux_continuous 0 2
  have c1 := h.scalars.flux_continuous 1 2
  show D.gr * (D.α * stAvg D.geo.region D.t₀ T (fun t x => D.flow.u t x 2 * D.flow.c 0 t x)
    - D.β * stAvg D.geo.region D.t₀ T (fun t x => D.flow.u t x 2 * D.flow.c 1 t x)) = _
  rw [← stAvg_const_mul, ← stAvg_const_mul,
    ← stAvg_sub hΩ (continuous_const.mul c0) (continuous_const.mul c1), ← stAvg_const_mul]
  congr 1
  funext t x
  show D.gr * (D.α * (D.u t x 2 * D.θ t x) - D.β * (D.u t x 2 * D.s t x))
    = D.u t x 2 * (D.gr * (D.α * D.θ t x - D.β * D.s t x))
  ring

/-- The energy budget of a stationary flow. The averages of the dissipation converge to `ε_tot`, and
`ε_tot = ⟨w b⟩`. -/
theorem energy_budget (D : DoubleDiffusion) (h : D.Solves) (hS : D.Stationary) :
    Tendsto (fun T => stAvg D.geo.region D.t₀ T fun t x => 2 * D.ν * strainSq (D.u t) x
        + D.η / (D.ρ₀ * D.μ₀) * dot (curl (D.B t) x) (curl (D.B t) x)) atTop (𝓝 D.εtot) ∧
    D.εtot = D.gr * (D.α * D.flow.flux 0 2 - D.β * D.flow.flux 1 2) := by
  have hΩ := D.geo.region_compact
  have hu := h.u_joint
  have hB := h.B_joint
  have hm : 0 < (D.ρ₀ * D.μ₀)⁻¹ := inv_pos.2 (mul_pos h.ρ₀_pos h.μ₀_pos)
  have cu : Continuous (fun p : ℝ × E3 => dot (D.u p.1 p.2) (D.u p.1 p.2)) :=
    continuous_finsetSum _ fun k _ => (hu k).continuous.mul (hu k).continuous
  have cB : Continuous (fun p : ℝ × E3 => dot (D.B p.1 p.2) (D.B p.1 p.2)) :=
    continuous_finsetSum _ fun k _ => (hB k).continuous.mul (hB k).continuous
  have nn : ∀ a : E3, 0 ≤ dot a a := fun a => Finset.sum_nonneg fun k _ => mul_self_nonneg _
  obtain ⟨Cu, hCu⟩ := hS.kinetic_bounded
  obtain ⟨CB, hCB⟩ := hS.magnetic_bounded
  -- the energy drift tends to zero
  have d0 : Tendsto (fun T => drift D.geo.region D.t₀ T (fun t x => dot (D.u t x) (D.u t x) / 2
      + (D.ρ₀ * D.μ₀)⁻¹ * (dot (D.B t x) (D.B t x) / 2))) atTop (𝓝 0) := by
    refine drift_tendsto_zero (C := Cu / 2 + (D.ρ₀ * D.μ₀)⁻¹ * (CB / 2)) hΩ
      ((cu.div_const 2).add (continuous_const.mul (cB.div_const 2))) fun t ht => ?_
    have iu := slice_integrable hΩ (f := fun t x => dot (D.u t x) (D.u t x)) cu t
    have iB := slice_integrable hΩ (f := fun t x => dot (D.B t x) (D.B t x)) cB t
    rw [integral_add (iu.div_const 2) ((iB.div_const 2).const_mul _), integral_const_mul,
      integral_div, integral_div]
    have n1 : 0 ≤ ∫ x in D.geo.region, dot (D.u t x) (D.u t x) := integral_nonneg fun x => nn _
    have n2 : 0 ≤ ∫ x in D.geo.region, dot (D.B t x) (D.B t x) := integral_nonneg fun x => nn _
    rw [abs_of_nonneg (by positivity)]
    have := hCu t ht
    have := hCB t ht
    gcongr
  -- the work of the buoyancy
  have l0 := (D.work_tendsto h hS).sub d0
  rw [sub_zero] at l0
  have l1 : Tendsto (fun T => stAvg D.geo.region D.t₀ T fun t x => 2 * D.ν * strainSq (D.u t) x
      + D.η / (D.ρ₀ * D.μ₀) * dot (curl (D.B t) x) (curl (D.B t) x)) atTop
      (𝓝 (D.gr * (D.α * D.flow.flux 0 2 - D.β * D.flow.flux 1 2))) := by
    refine l0.congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
    show stAvg _ _ _ _ - drift _ _ _ _ = _
    rw [D.energy_window h hT]
    ring
  have l2 : D.εtot = D.gr * (D.α * D.flow.flux 0 2 - D.β * D.flow.flux 1 2) := l1.limUnder_eq
  exact ⟨l2 ▸ l1, l2⟩

end DoubleDiffusion

end MixingLaw
