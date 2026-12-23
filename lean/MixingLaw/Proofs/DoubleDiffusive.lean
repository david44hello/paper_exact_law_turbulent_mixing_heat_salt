/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.SaltFingers
public import MixingLaw.Proofs.Envelope

@[expose] public section

/-!
# Salt fingering, semiconvection and the buoyancy gradient
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-- `x + 1/x` is strictly increasing on `(1, ∞)`, in the form that is needed for the floors. -/
lemma sqrt_add_inv_lt {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    2 < √a + 1 / √a ∧ √a + 1 / √a < √b + 1 / √b := by
  have h1 : 1 < √a := by rw [Real.lt_sqrt zero_le_one]; simpa using ha
  have h2 : √a < √b := Real.sqrt_lt_sqrt (by linarith) hab
  have p : 0 < √a := by linarith
  have q : 0 < √b := by linarith
  constructor
  · have : √a + 1 / √a - 2 = (√a - 1) ^ 2 / √a := by field_simp; ring
    have h3 : 0 < (√a - 1) ^ 2 / √a := by
      have : 0 < √a - 1 := by linarith
      positivity
    linarith
  · have : √b + 1 / √b - (√a + 1 / √a) = (√b - √a) * (√a * √b - 1) / (√a * √b) := by
      field_simp; ring
    have h3 : 0 < (√b - √a) * (√a * √b - 1) / (√a * √b) := by
      have h4 : 1 < √a * √b := by nlinarith
      have h5 : 0 < √a * √b - 1 := by linarith
      have h6 : 0 < √b - √a := by linarith
      positivity
    linarith

namespace DoubleDiffusion

variable {D : DoubleDiffusion}

/-- The gradient correlation of heat and salt when both background gradients have the same sign. -/
lemma ρ_heat_salt (h : D.Solves) (hS : D.Stationary) (hG : 0 < D.GT * D.GS)
    (hK : 0 < D.KT ∧ 0 < D.KS) :
    D.flow.ρ 0 1 = √D.τ / (1 + D.τ) * (√(D.KS / D.KT) + 1 / √(D.KS / D.KT)) := by
  have hT0 : D.GT ≠ 0 := fun h0 => by rw [h0, zero_mul] at hG; exact lt_irrefl _ hG
  have hS0 : D.GS ≠ 0 := fun h0 => by rw [h0, mul_zero] at hG; exact lt_irrefl _ hG
  have hKi : ∀ i, 0 < D.flow.K i := fun i => by
    fin_cases i
    · exact hK.1
    · exact hK.2
  have hκT : 0 < D.κT := h.κS_pos.trans h.κS_lt
  have e := Flow.ρ_eq' h.scalars hS.scalars (flow_vertical hT0 hS0) hKi 0 1
  rw [e]
  show Real.sign (D.GT * D.GS) * (√(D.κT * D.κS) / (D.κT + D.κS)
    * (√(D.KT / D.KS) + √(D.KS / D.KT))) = _
  rw [Real.sign_of_pos hG, one_mul, ratio_tau hκT h.κS_pos,
    show √(D.KT / D.KS) = 1 / √(D.KS / D.KT) from by
      rw [one_div, ← Real.sqrt_inv, inv_div], add_comm (1 / _)]
  rfl

/-- No stationary dissipating salt-fingering state exists for `R_ρ ≥ 1/τ`. -/
theorem salt_cutoff (h : D.Solves) (hS : D.Stationary) (hT : 0 < D.GT) (hG : 0 < D.GS)
    (hR : 1 / D.τ ≤ D.Rρ) : ¬ 0 < D.εtot := by
  intro hε
  have h1 : 1 < 1 / D.τ := (one_lt_div (τ_pos h)).2 (τ_lt h)
  exact absurd hR (not_le.2 (SaltFingering.Rρ_lt ⟨h, hS, hT, hG, h1.trans_le hR, hε⟩))

/-- The printed lower bound for `R_ρ (K_T + κ_T) / (K_S + κ_S)`. -/
theorem SaltFingering.total_bound (h : D.SaltFingering) :
    D.τ * D.Rρ < D.Rρ * ((D.KT + D.κT) / (D.KS + D.κS)) := by
  obtain ⟨pT, pS, h1, h2⟩ := h.core
  have hκS := h.solves.κS_pos
  have hκT : 0 < D.κT := hκS.trans h.solves.κS_lt
  have hR : 0 < D.Rρ := one_pos.trans h.Rρ_gt
  rw [mul_comm D.τ]
  refine mul_lt_mul_of_pos_left ?_ hR
  have ht := τ_lt h.solves
  have hp := τ_pos h.solves
  rw [div_le_div_iff₀ pT hp] at h2
  have e2 : D.κS = D.τ * D.κT := by rw [τ]; field_simp
  rw [lt_div_iff₀ (by positivity), e2]
  have h3 : D.τ * (D.τ * D.κT) < D.κT := by
    have : D.τ * D.τ < 1 := by nlinarith
    nlinarith
  linarith

/-- The total flux ratio of salt fingering in (P) and (D). -/
theorem SaltFingering.total (h : D.SaltFingering) (hN : ¬ D.geo.IsNeumann)
    (hw : D.flow.NoThroughFlow) (C₀ : Fin 2 → ℝ) :
    D.γSFtot C₀ = D.Rρ * ((D.KT + D.κT) / (D.KS + D.κS)) ∧ D.τ * D.Rρ < D.γSFtot C₀ := by
  obtain ⟨pT, pS, h1, h2⟩ := h.core
  have hV := flow_vertical h.GT_pos.ne' h.GS_pos.ne'
  have hκS := h.solves.κS_pos
  have hκT : 0 < D.κT := hκS.trans h.solves.κS_lt
  have f0 : D.flow.totalFlux C₀ 0 = -(D.GT * (D.KT + D.κT)) :=
    (Flow.totalFlux_of_not_neumann h.solves.scalars h.stationary.scalars hV hw hN C₀ 0).2
  have f1 : D.flow.totalFlux C₀ 1 = -(D.GS * (D.KS + D.κS)) :=
    (Flow.totalFlux_of_not_neumann h.solves.scalars h.stationary.scalars hV hw hN C₀ 1).2
  have hβ := h.solves.β_pos
  have hG := h.GS_pos
  have e : D.γSFtot C₀ = D.Rρ * ((D.KT + D.κT) / (D.KS + D.κS)) := by
    rw [γSFtot, f0, f1, Rρ]
    field_simp
  exact ⟨e, e ▸ h.total_bound⟩

/-- In (N) the boundary fluxes fix the total flux ratio. -/
theorem SaltFingering.total_neumann (h : D.SaltFingering) (hN : D.geo.IsNeumann)
    (C₀ : Fin 2 → ℝ) : D.γSFtot C₀ = D.Rρ / D.τ := by
  have hV := flow_vertical h.GT_pos.ne' h.GS_pos.ne'
  have hκS := h.solves.κS_pos
  have hκT : 0 < D.κT := hκS.trans h.solves.κS_lt
  have f0 : D.flow.totalFlux C₀ 0 = -(D.κT * D.GT) :=
    (Flow.totalFlux_of_neumann h.solves.scalars h.stationary.scalars hV hN C₀ 0).2
  have f1 : D.flow.totalFlux C₀ 1 = -(D.κS * D.GS) :=
    (Flow.totalFlux_of_neumann h.solves.scalars h.stationary.scalars hV hN C₀ 1).2
  have hβ := h.solves.β_pos
  have hG := h.GS_pos
  rw [γSFtot, f0, f1, Rρ, τ]
  field_simp

/-! ### Semiconvection -/

/-- The basic inequalities of a semiconvective state. -/
theorem Semiconvection.core (h : D.Semiconvection) :
    0 < D.KT ∧ 0 < D.KS ∧ D.τ ≤ D.KS / D.KT ∧ D.KS / D.KT < 1 / D.R₀ := by
  obtain ⟨pT, pS, h1, -⟩ := K_pos h.solves h.stationary h.GT_neg.ne h.GS_neg.ne h.dissipating
  refine ⟨pT, pS, h1, ?_⟩
  have hε := h.dissipating
  rw [budget_K h.solves h.stationary h.GT_neg.ne h.GS_neg.ne] at hε
  have h3 := (pos_iff_pos_of_mul_pos hε).1 h.solves.gr_pos
  have ha : 0 < D.α * |D.GT| := mul_pos h.solves.α_pos (abs_pos.2 h.GT_neg.ne)
  have hb : 0 < D.β * |D.GS| := mul_pos h.solves.β_pos (abs_pos.2 h.GS_neg.ne)
  rw [R₀, one_div_div, div_lt_div_iff₀ pT hb, abs_of_neg h.GS_neg, abs_of_neg h.GT_neg]
  linarith

/-- No stationary dissipating semiconvective state exists for `R₀ ≥ 1/τ`. -/
theorem semi_cutoff (h : D.Solves) (hS : D.Stationary) (hT : D.GT < 0) (hG : D.GS < 0)
    (hR : 1 / D.τ ≤ D.R₀) : ¬ 0 < D.εtot := by
  intro hε
  have hτ := τ_pos h
  have h1 : 1 < 1 / D.τ := (one_lt_div hτ).2 (τ_lt h)
  have h2 := Semiconvection.core (D := D) ⟨h, hS, hT, hG, h1.trans_le hR, hε⟩
  have h3 := h2.2.2.1.trans_lt h2.2.2.2
  have h4 : 0 < D.R₀ := (one_pos.trans h1).trans_le hR
  rw [lt_div_iff₀ h4] at h3
  rw [div_le_iff₀ hτ] at hR
  linarith

theorem Semiconvection.γ_bounds (h : D.Semiconvection) :
    D.τ * D.R₀ ≤ D.γODDC ∧ D.γODDC < 1 ∧ D.R₀ < 1 / D.τ := by
  obtain ⟨pT, pS, h1, h2⟩ := h.core
  have hR : 0 < D.R₀ := one_pos.trans h.R₀_gt
  have hτ := τ_pos h.solves
  have e : D.γODDC = D.R₀ * (D.KS / D.KT) := by rw [γODDC, mul_div_assoc]
  have h3 := h1.trans_lt h2
  rw [lt_div_iff₀ hR] at h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [e, mul_comm D.τ]; exact mul_le_mul_of_nonneg_left h1 hR.le
  · rw [e]; linarith
  · rw [lt_div_iff₀ hτ]; linarith

/-- The bounds for `R₀ (K_S + κ_S) / (K_T + κ_T)`. -/
theorem Semiconvection.total_bound (h : D.Semiconvection) :
    D.τ * D.R₀ ≤ D.R₀ * ((D.KS + D.κS) / (D.KT + D.κT)) ∧
    D.R₀ * ((D.KS + D.κS) / (D.KT + D.κT)) < 1 := by
  obtain ⟨pT, pS, h1, h2⟩ := h.core
  have hκS := h.solves.κS_pos
  have hκT : 0 < D.κT := hκS.trans h.solves.κS_lt
  have hR : 0 < D.R₀ := one_pos.trans h.R₀_gt
  have hτ := τ_pos h.solves
  have hb := h.γ_bounds
  have e2 : D.κS = D.τ * D.κT := by rw [τ]; field_simp
  constructor
  · rw [mul_comm D.τ]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    rw [le_div_iff₀ pT] at h1
    rw [le_div_iff₀ (by positivity), e2]
    linarith
  · rw [lt_div_iff₀ hR, div_mul_eq_mul_div, div_lt_one pT] at h2
    have h3 : D.R₀ * D.τ < 1 := by
      have := hb.2.2
      rwa [lt_div_iff₀ hτ] at this
    rw [← mul_div_assoc, div_lt_one (by positivity), e2]
    nlinarith

/-- The total flux ratio of semiconvection in (P) and (D). -/
theorem Semiconvection.total (h : D.Semiconvection) (hN : ¬ D.geo.IsNeumann)
    (hw : D.flow.NoThroughFlow) (C₀ : Fin 2 → ℝ) :
    D.γODDCtot C₀ = D.τ * D.R₀ * (D.flow.Nu C₀ 1 / D.flow.Nu C₀ 0) ∧
    D.τ * D.R₀ ≤ D.γODDCtot C₀ ∧ D.γODDCtot C₀ < 1 := by
  obtain ⟨pT, pS, h1, h2⟩ := h.core
  have hV := flow_vertical h.GT_neg.ne h.GS_neg.ne
  have hκS := h.solves.κS_pos
  have hκT : 0 < D.κT := hκS.trans h.solves.κS_lt
  have f0 : D.flow.totalFlux C₀ 0 = -(D.GT * (D.KT + D.κT)) :=
    (Flow.totalFlux_of_not_neumann h.solves.scalars h.stationary.scalars hV hw hN C₀ 0).2
  have f1 : D.flow.totalFlux C₀ 1 = -(D.GS * (D.KS + D.κS)) :=
    (Flow.totalFlux_of_not_neumann h.solves.scalars h.stationary.scalars hV hw hN C₀ 1).2
  have n0 : D.flow.Nu C₀ 0 = 1 + D.KT / D.κT :=
    Flow.Nu_of_not_neumann h.solves.scalars h.stationary.scalars hV hw hN C₀ 0
  have n1 : D.flow.Nu C₀ 1 = 1 + D.KS / D.κS :=
    Flow.Nu_of_not_neumann h.solves.scalars h.stationary.scalars hV hw hN C₀ 1
  have hα := h.solves.α_pos
  have hT := h.GT_neg.ne
  have hR : 0 < D.R₀ := one_pos.trans h.R₀_gt
  have hτ := τ_pos h.solves
  have ht := τ_lt h.solves
  have hb := h.γ_bounds
  have hTn : D.GT + -D.GT = 0 := by ring
  have e1 : D.γODDCtot C₀ = D.R₀ * ((D.KS + D.κS) / (D.KT + D.κT)) := by
    rw [γODDCtot, f0, f1, R₀, abs_of_neg h.GS_neg, abs_of_neg h.GT_neg]
    have : D.KT + D.κT ≠ 0 := by positivity
    field_simp
  have e2 : D.κS = D.τ * D.κT := by rw [τ]; field_simp
  have e3 : D.γODDCtot C₀ = D.τ * D.R₀ * (D.flow.Nu C₀ 1 / D.flow.Nu C₀ 0) := by
    rw [e1, n0, n1]
    have a1 : 1 + D.KT / D.κT = (D.KT + D.κT) / D.κT := by field_simp; ring
    have a2 : 1 + D.KS / D.κS = (D.KS + D.κS) / D.κS := by field_simp; ring
    rw [a1, a2, τ]
    have : D.KT + D.κT ≠ 0 := by positivity
    field_simp
  exact ⟨e3, e1 ▸ h.total_bound⟩

/-- In (N) the boundary fluxes fix the total flux ratio. -/
theorem Semiconvection.total_neumann (h : D.Semiconvection) (hN : D.geo.IsNeumann)
    (C₀ : Fin 2 → ℝ) : D.γODDCtot C₀ = D.τ * D.R₀ ∧ D.γODDCtot C₀ < 1 := by
  have hV := flow_vertical h.GT_neg.ne h.GS_neg.ne
  have hκS := h.solves.κS_pos
  have hκT : 0 < D.κT := hκS.trans h.solves.κS_lt
  have f0 : D.flow.totalFlux C₀ 0 = -(D.κT * D.GT) :=
    (Flow.totalFlux_of_neumann h.solves.scalars h.stationary.scalars hV hN C₀ 0).2
  have f1 : D.flow.totalFlux C₀ 1 = -(D.κS * D.GS) :=
    (Flow.totalFlux_of_neumann h.solves.scalars h.stationary.scalars hV hN C₀ 1).2
  have hα := h.solves.α_pos
  have hT := h.GT_neg.ne
  have e : D.γODDCtot C₀ = D.τ * D.R₀ := by
    rw [γODDCtot, f0, f1, R₀, τ, abs_of_neg h.GS_neg, abs_of_neg h.GT_neg]
    field_simp
  have := h.γ_bounds.2.2
  rw [lt_div_iff₀ (τ_pos h.solves)] at this
  exact ⟨e, by rw [e]; linarith⟩

end DoubleDiffusion

/-! ### The buoyancy gradient -/

namespace Flow

variable {F : Flow 2}

/-- Averages of a quadratic form in the two scalar gradients. -/
lemma quadratic_tendsto (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (a b c : ℝ) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      a * dot (grad (F.c 0 t) x) (grad (F.c 0 t) x)
        + b * dot (grad (F.c 0 t) x) (grad (F.c 1 t) x)
        + c * dot (grad (F.c 1 t) x) (grad (F.c 1 t) x)) atTop
      (𝓝 (a * F.gradCorr 0 0 + b * F.gradCorr 0 1 + c * F.gradCorr 1 1)) := by
  have hΩ := F.geo.region_compact
  have c0 : Continuous (fun p : ℝ × E3 => a * dot (grad (F.c 0 p.1) p.2) (grad (F.c 0 p.1) p.2)) :=
    continuous_const.mul (hF.grad_continuous 0 0)
  have c1 : Continuous (fun p : ℝ × E3 => b * dot (grad (F.c 0 p.1) p.2) (grad (F.c 1 p.1) p.2)) :=
    continuous_const.mul (hF.grad_continuous 0 1)
  have c2 : Continuous (fun p : ℝ × E3 => c * dot (grad (F.c 1 p.1) p.2) (grad (F.c 1 p.1) p.2)) :=
    continuous_const.mul (hF.grad_continuous 1 1)
  refine ((((gradCorr_tendsto hF hS 0 0).1.const_mul a).add
    ((gradCorr_tendsto hF hS 0 1).1.const_mul b)).add
    ((gradCorr_tendsto hF hS 1 1).1.const_mul c)).congr fun T => ?_
  rw [stAvg_add hΩ (c0.add c1) c2, stAvg_add hΩ c0 c1, stAvg_const_mul, stAvg_const_mul,
    stAvg_const_mul]

/-- The gradient of a combination of the two scalars. -/
lemma grad_comb (hF : F.SolvesOn (Ici F.t₀)) (α β t : ℝ) (x : E3) (k : Fin 3) :
    grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x k
      = α * grad (F.c 0 t) x k - β * grad (F.c 1 t) x k := by
  have h0 : ContDiff ℝ 1 (F.c 0 t) := (slice_contDiff (hF.c_smooth 0) t).of_le one_le_two
  have h1 : ContDiff ℝ 1 (F.c 1 t) := (slice_contDiff (hF.c_smooth 1) t).of_le one_le_two
  show pd k _ x = _
  rw [pd_sub (contDiff_const.mul h0) (contDiff_const.mul h1), pd_const_mul _ h0,
    pd_const_mul _ h1]
  rfl

/-- The mean square of the buoyancy gradient. -/
theorem buoyancy_norm (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    {α β : ℝ} (hβ : β ≠ 0) :
    let R := α * F.g 0 2 / (β * F.g 1 2)
    let τ := F.κ 1 / F.κ 0
    let N := longAvg F.geo.region F.t₀ fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)) atTop (𝓝 N) ∧
    N = (β * F.g 1 2) ^ 2 / F.κ 0 * ((R ^ 2 - 2 * R / (1 + τ)) * F.K 0
      + (1 / τ - 2 * R / (1 + τ)) * F.K 1) ∧ 0 ≤ N := by
  intro R τ N
  have k0 := hF.κ_pos 0
  have k1 := hF.κ_pos 1
  have g1 := (hV 1).2
  have e : (fun (t : ℝ) (x : E3) => dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x))
      = fun t x => α ^ 2 * dot (grad (F.c 0 t) x) (grad (F.c 0 t) x)
        + -(2 * α * β) * dot (grad (F.c 0 t) x) (grad (F.c 1 t) x)
        + β ^ 2 * dot (grad (F.c 1 t) x) (grad (F.c 1 t) x) := by
    funext t x
    simp only [dot, grad_comb hF, Fin.sum_univ_three]
    ring
  have h := quadratic_tendsto hF hS (α ^ 2) (-(2 * α * β)) (β ^ 2)
  rw [← e] at h
  have hN : N = _ := h.limUnder_eq
  refine ⟨hN ▸ h, ?_, ?_⟩
  · rw [hN, gradCorr_eq hF hS hV, gradCorr_eq hF hS hV, gradCorr_eq hF hS hV]
    simp only [kernelMatrix, Matrix.of_apply, R, τ]
    field_simp
    ring
  · rw [hN]
    refine ge_of_tendsto h ((eventually_ge_atTop 0).mono fun T hT => stAvg_nonneg hT fun t x => ?_)
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

/-- The diffusive term of the buoyancy variance. -/
theorem buoyancy_diffusive (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    {α β : ℝ} (hβ : β ≠ 0) :
    let R := α * F.g 0 2 / (β * F.g 1 2)
    let χ := longAvg F.geo.region F.t₀ fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (fun k => α * F.κ 0 * grad (F.c 0 t) x k - β * F.κ 1 * grad (F.c 1 t) x k)
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (fun k => α * F.κ 0 * grad (F.c 0 t) x k - β * F.κ 1 * grad (F.c 1 t) x k)) atTop (𝓝 χ) ∧
    χ = (β * F.g 1 2) ^ 2 * (R - 1) * (R * F.K 0 - F.K 1) := by
  intro R χ
  have k0 := hF.κ_pos 0
  have k1 := hF.κ_pos 1
  have g1 := (hV 1).2
  have e : (fun (t : ℝ) (x : E3) => dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (fun k => α * F.κ 0 * grad (F.c 0 t) x k - β * F.κ 1 * grad (F.c 1 t) x k))
      = fun t x => α ^ 2 * F.κ 0 * dot (grad (F.c 0 t) x) (grad (F.c 0 t) x)
        + -(α * β * (F.κ 0 + F.κ 1)) * dot (grad (F.c 0 t) x) (grad (F.c 1 t) x)
        + β ^ 2 * F.κ 1 * dot (grad (F.c 1 t) x) (grad (F.c 1 t) x) := by
    funext t x
    simp only [dot, grad_comb hF, Fin.sum_univ_three]
    ring
  have h := quadratic_tendsto hF hS (α ^ 2 * F.κ 0) (-(α * β * (F.κ 0 + F.κ 1))) (β ^ 2 * F.κ 1)
  rw [← e] at h
  have hχ : χ = _ := h.limUnder_eq
  refine ⟨hχ ▸ h, ?_⟩
  rw [hχ, gradCorr_eq hF hS hV, gradCorr_eq hF hS hV, gradCorr_eq hF hS hV]
  simp only [kernelMatrix, Matrix.of_apply, R]
  field_simp
  ring

end Flow

end MixingLaw
