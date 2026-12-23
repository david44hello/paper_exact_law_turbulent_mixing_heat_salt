/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Defs.All

@[expose] public section

/-!
# The steady salt finger: all hypotheses hold together

For every diffusivity ratio `τ ∈ (0, 1)` and every density ratio `R ∈ (1, 1/τ)` the vertical flow
`u = (0, 0, cos x)` with `θ = -R cos x`, `s = -τ⁻¹ cos x`, no pressure fluctuation, viscosity
`τ⁻¹ - R` and rotation about the vertical axis is a stationary, dissipating salt-fingering state in
the periodic box. So the hypotheses of the theorems on salt fingering are consistent, and there is a
branch on the whole interval `(1, 1/τ)`.
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-! ### Derivatives of functions of `x 0` -/

lemma pd_comp_zero {f f' : ℝ → ℝ} (hf : ∀ r, HasDerivAt f (f' r) r) (k : Fin 3) (x : E3) :
    pd k (fun y => f (y 0)) x = if k = 0 then f' (x 0) else 0 := by
  have h1 : HasFDerivAt (fun y : E3 => y 0) (ContinuousLinearMap.proj (R := ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
  have h2 := (hf (x 0)).comp_hasFDerivAt x h1
  unfold pd
  rw [show (fun y : E3 => f (y 0)) = f ∘ fun y : E3 => y 0 from rfl, h2.fderiv]
  fin_cases k <;> simp

lemma pd_const_fun (a : ℝ) (k : Fin 3) (x : E3) : pd k (fun _ => a) x = 0 := by
  simp [pd]

lemma pd_mul_cos (a : ℝ) (k : Fin 3) :
    pd k (fun y => a * Real.cos (y 0)) = fun x => if k = 0 then -(a * Real.sin (x 0)) else 0 := by
  funext x
  refine pd_comp_zero (f := fun r => a * Real.cos r) (f' := fun r => -(a * Real.sin r))
    (fun r => ?_) k x
  simpa using (Real.hasDerivAt_cos r).const_mul a

lemma pd_mul_sin (a : ℝ) (k : Fin 3) :
    pd k (fun y => -(a * Real.sin (y 0)))
      = fun x => if k = 0 then -(a * Real.cos (x 0)) else 0 := by
  funext x
  refine pd_comp_zero (f := fun r => -(a * Real.sin r)) (f' := fun r => -(a * Real.cos r))
    (fun r => ?_) k x
  exact ((Real.hasDerivAt_sin r).const_mul a).fun_neg

lemma lap_mul_cos (a : ℝ) (x : E3) :
    lap (fun y => a * Real.cos (y 0)) x = -(a * Real.cos (x 0)) := by
  simp [lap, Fin.sum_univ_three, pd_mul_cos, pd_mul_sin, pd_const_fun]

/-! ### Averages of steady fields -/

lemma stAvg_steady (Ω : Set E3) (t₀ : ℝ) {T : ℝ} (hT : 0 < T) (f : E3 → ℝ) :
    stAvg Ω t₀ T (fun _ => f) = (volume.real Ω)⁻¹ * ∫ x in Ω, f x := by
  simp only [stAvg, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_inv]
  field_simp

lemma tendsto_steady (Ω : Set E3) (t₀ : ℝ) (f : E3 → ℝ) :
    Tendsto (fun T => stAvg Ω t₀ T fun _ => f) atTop (𝓝 ((volume.real Ω)⁻¹ * ∫ x in Ω, f x)) :=
  tendsto_const_nhds.congr' <| (eventually_gt_atTop 0).mono fun _ hT =>
    (stAvg_steady Ω t₀ hT f).symm

/-! ### The steady salt finger -/

/-- The period box `[0, 2π]³`. -/
noncomputable def cube : Geometry := .box (fun _ => 2 * Real.pi) fun _ => Real.two_pi_pos

/-- The steady salt finger. -/
noncomputable def finger (τ R : ℝ) : DoubleDiffusion where
  geo := cube
  t₀ := 0
  κT := 1
  κS := τ
  ν := τ⁻¹ - R
  α := 1
  β := 1
  gr := 1
  ρ₀ := 1
  μ₀ := 1
  η := 1
  GT := R
  GS := 1
  rot := vert 1
  u := fun _ x => ![0, 0, 1 * Real.cos (x 0)]
  θ := fun _ x => -R * Real.cos (x 0)
  s := fun _ x => -τ⁻¹ * Real.cos (x 0)
  p := fun _ _ => 0
  B := fun _ _ => 0

lemma finger_u (τ R t : ℝ) (i : Fin 3) :
    (fun y => (finger τ R).u t y i) = fun y => (if i = 2 then 1 else 0) * Real.cos (y 0) := by
  funext y; fin_cases i <;> simp [finger]

lemma cos_periodic_box (a : ℝ) (k : Fin 3) (x : E3) :
    a * Real.cos ((x + Pi.single k (2 * Real.pi) : E3) 0) = a * Real.cos (x 0) := by
  fin_cases k <;> simp

lemma finger_scalars {τ R : ℝ} (hτ : 0 < τ) : (finger τ R).flow.SolvesOn (Ici 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [finger, DoubleDiffusion.flow, hτ]
  · refine contDiff_pi.2 fun i => ?_
    have h : (fun p : ℝ × E3 => (finger τ R).flow.u p.1 p.2 i)
        = fun p => (if i = 2 then 1 else 0) * Real.cos (p.2 0) := by
      funext p; exact congrFun (finger_u τ R p.1 i) p.2
    rw [h]; fun_prop
  · intro i; fin_cases i
    · show ContDiff ℝ 2 fun p : ℝ × E3 => -R * Real.cos (p.2 0); fun_prop
    · show ContDiff ℝ 2 fun p : ℝ × E3 => -τ⁻¹ * Real.cos (p.2 0); fun_prop
  · intro t _ x _
    have h := finger_u τ R t
    show dvg ((finger τ R).u t) x = 0
    simp only [dvg, h, pd_mul_cos, Fin.sum_univ_three]
    simp
  · intro t _
    refine ⟨fun k x => ?_, trivial⟩
    funext i
    have h := finger_u τ R t i
    exact (congrFun h _).trans ((cos_periodic_box _ k x).trans (congrFun h _).symm)
  · intro i t _
    refine ⟨fun k x => ?_, trivial⟩
    fin_cases i
    · exact cos_periodic_box (-R) k x
    · exact cos_periodic_box (-τ⁻¹) k x
  · intro i t _ x _
    fin_cases i
    · show deriv (fun _ => -R * Real.cos (x 0)) t
          + dot ![0, 0, 1 * Real.cos (x 0)] (grad (fun y => -R * Real.cos (y 0)) x)
          + dot ![0, 0, 1 * Real.cos (x 0)] (vert R)
        = 1 * lap (fun y => -R * Real.cos (y 0)) x
      rw [lap_mul_cos]
      simp only [dot, grad, vert, Fin.sum_univ_three, pd_mul_cos]
      simp
      try ring
    · show deriv (fun _ => -τ⁻¹ * Real.cos (x 0)) t
          + dot ![0, 0, 1 * Real.cos (x 0)] (grad (fun y => -τ⁻¹ * Real.cos (y 0)) x)
          + dot ![0, 0, 1 * Real.cos (x 0)] (vert 1)
        = τ * lap (fun y => -τ⁻¹ * Real.cos (y 0)) x
      rw [lap_mul_cos]
      simp only [dot, grad, vert, Fin.sum_univ_three, pd_mul_cos]
      simp
      try field_simp

lemma curl_zero (x : E3) : curl (fun _ => (0 : E3)) x = 0 := by
  funext i; fin_cases i <;> simp [curl, pd]

lemma finger_solves {τ R : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hR : R < 1 / τ) :
    (finger τ R).Solves where
  κS_pos := hτ
  κS_lt := hτ1
  ν_pos := by simpa [finger] using hR
  α_pos := one_pos
  β_pos := one_pos
  gr_pos := one_pos
  ρ₀_pos := one_pos
  μ₀_pos := one_pos
  η_pos := one_pos
  scalars := finger_scalars hτ
  u_smooth := by
    refine contDiff_pi.2 fun i => ?_
    have h : (fun p : ℝ × E3 => (finger τ R).u p.1 p.2 i)
        = fun p => (if i = 2 then 1 else 0) * Real.cos (p.2 0) := by
      funext p; exact congrFun (finger_u τ R p.1 i) p.2
    rw [h]; fun_prop
  p_smooth := contDiff_const
  B_smooth := contDiff_const
  p_periodic := fun _ _ _ _ => rfl
  B_periodic := fun _ _ _ _ => rfl
  walls := fun _ _ => trivial
  momentum := by
    intro t _ x _ i
    have hu := finger_u τ R t i
    have hJ : (finger τ R).current t x = 0 := by
      funext j
      show (1 : ℝ)⁻¹ * curl (fun _ => (0 : E3)) x j = 0
      rw [curl_zero]; simp
    have hp : pd i ((finger τ R).p t) x = 0 := pd_const_fun 0 i x
    rw [hu, hJ, hp, lap_mul_cos]
    simp only [dot, grad, Fin.sum_univ_three, pd_mul_cos]
    fin_cases i
    · simp [finger, vert, cross]
    · simp [finger, vert, cross]
    · simp [finger, vert, cross, DoubleDiffusion.b]
      try ring
  induction := by
    intro t _ x _ i
    have h1 : (fun y => cross ((finger τ R).u t y) ((finger τ R).B t y)) = fun _ => (0 : E3) := by
      funext y j; fin_cases j <;> simp [finger, cross]
    have h2 : ∀ k : Fin 3, pd k (fun _ : E3 => (0 : ℝ)) = fun _ => 0 := fun k =>
      funext fun y => pd_const_fun 0 k y
    rw [h1, curl_zero]
    show deriv (fun _ => (0 : ℝ)) t = 0 + 1 * lap (fun _ => (0 : ℝ)) x
    simp [lap, h2]
  div_B := by intro t _ x _; simp [finger, dvg, pd]
  poynting := fun _ _ => rfl

lemma finger_stationary (τ R : ℝ) : (finger τ R).Stationary where
  scalars :=
    { bounded := by
        intro i
        fin_cases i
        · refine ⟨∫ x in cube.region, (-R * Real.cos (x 0)) ^ 2, fun t _ => ?_⟩
          show ∫ x in cube.region, (-R * Real.cos (x 0)) ^ 2 ≤ _
          exact le_rfl
        · refine ⟨∫ x in cube.region, (-τ⁻¹ * Real.cos (x 0)) ^ 2, fun t _ => ?_⟩
          show ∫ x in cube.region, (-τ⁻¹ * Real.cos (x 0)) ^ 2 ≤ _
          exact le_rfl
      flux_converges := by
        intro i k
        fin_cases i
        · exact ⟨_, tendsto_steady cube.region 0
            fun x => ![0, 0, 1 * Real.cos (x 0)] k * (-R * Real.cos (x 0))⟩
        · exact ⟨_, tendsto_steady cube.region 0
            fun x => ![0, 0, 1 * Real.cos (x 0)] k * (-τ⁻¹ * Real.cos (x 0))⟩ }
  kinetic_bounded := by
    refine ⟨∫ x in cube.region, dot ![0, 0, 1 * Real.cos (x 0)] ![0, 0, 1 * Real.cos (x 0)],
      fun t _ => ?_⟩
    show ∫ x in cube.region, dot ![0, 0, 1 * Real.cos (x 0)] ![0, 0, 1 * Real.cos (x 0)] ≤ _
    exact le_rfl
  magnetic_bounded := by
    refine ⟨∫ x in cube.region, dot (0 : E3) 0, fun t _ => ?_⟩
    show ∫ x in cube.region, dot (0 : E3) 0 ≤ _
    exact le_rfl

lemma finger_strainSq (τ R t : ℝ) (x : E3) :
    strainSq ((finger τ R).u t) x = Real.sin (x 0) ^ 2 / 2 := by
  have h := finger_u τ R t
  simp only [strainSq, strain, h, pd_mul_cos, Fin.sum_univ_three]
  simp
  ring

lemma cube_volume_pos : 0 < volume.real cube.region := by
  have h0 : (0 : E3) ≤ fun _ => 2 * Real.pi := fun _ => Real.two_pi_pos.le
  show 0 < volume.real (Icc (0 : E3) fun _ => 2 * Real.pi)
  rw [measureReal_def, Real.volume_Icc_pi_toReal h0]
  exact Finset.prod_pos fun k _ => by simpa using Real.pi_pos

lemma integral_sin_sq_pos : 0 < ∫ x in cube.region, Real.sin (x 0) ^ 2 := by
  have h0 : ∀ k : Fin 3, (0 : ℝ) < 2 * Real.pi := fun _ => Real.two_pi_pos
  have hc : Continuous fun x : E3 => Real.sin (x 0) ^ 2 := by fun_prop
  have hK : IsCompact cube.region := isCompact_Icc
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg _) (hc.continuousOn.integrableOn_compact hK)]
  have hopen : IsOpen (univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) Real.pi) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hne : (univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) Real.pi).Nonempty :=
    ⟨fun _ => Real.pi / 2, fun _ _ => ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  refine lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono fun x hx => ⟨?_, ?_⟩)
  · have := hx 0 (mem_univ _)
    exact pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi this.1 this.2).ne'
  · exact ⟨fun k => (hx k (mem_univ _)).1.le,
      fun k => (hx k (mem_univ _)).2.le.trans (by linarith [Real.pi_pos])⟩

lemma finger_dissipating {τ R : ℝ} (hR : R < 1 / τ) : 0 < (finger τ R).εtot := by
  have hν : 0 < τ⁻¹ - R := by simpa using hR
  have h1 : (fun (t : ℝ) (x : E3) => 2 * (finger τ R).ν * strainSq ((finger τ R).u t) x
      + (finger τ R).η / ((finger τ R).ρ₀ * (finger τ R).μ₀)
        * dot (curl ((finger τ R).B t) x) (curl ((finger τ R).B t) x))
      = fun _ x => (τ⁻¹ - R) * Real.sin (x 0) ^ 2 := by
    funext t x
    have h2 : curl ((finger τ R).B t) x = 0 := curl_zero x
    rw [finger_strainSq, h2]
    simp [finger, dot]
    ring
  unfold DoubleDiffusion.εtot longAvg
  rw [h1, (tendsto_steady _ _ _).limUnder_eq, integral_const_mul]
  exact mul_pos (inv_pos.2 cube_volume_pos) (mul_pos hν integral_sin_sq_pos)

/-- The steady salt finger satisfies every hypothesis on a salt-fingering state. -/
theorem finger_saltFingering {τ R : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hR1 : 1 < R) (hR : R < 1 / τ) :
    (finger τ R).SaltFingering where
  solves := finger_solves hτ hτ1 hR
  stationary := finger_stationary τ R
  GT_pos := by show 0 < R; linarith
  GS_pos := one_pos
  Rρ_gt := by simpa [DoubleDiffusion.Rρ, finger] using hR1
  dissipating := finger_dissipating hR

/-- For every `τ ∈ (0, 1)` there is a branch of salt-fingering states on the whole interval
`(1, 1/τ)`. -/
theorem finger_branch {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    SaltFingerBranch τ (Ioo 1 (1 / τ)) (finger τ) := fun R hR =>
  ⟨finger_saltFingering hτ hτ1 hR.1 hR.2, by simp [DoubleDiffusion.Rρ, finger],
    by simp [DoubleDiffusion.τ, finger]⟩

end MixingLaw
