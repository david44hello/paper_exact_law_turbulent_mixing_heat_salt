/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Defs.All

@[expose] public section

/-!
# Calculus lemmas: smoothness in space and time, products, integration in time
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-! ### Smoothness in space and time -/

section Smooth

variable {n : WithTop ℕ∞} {f : ℝ → E3 → ℝ}

lemma slice_contDiff (hf : ContDiff ℝ n (fun p : ℝ × E3 => f p.1 p.2)) (t : ℝ) :
    ContDiff ℝ n (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

lemma pd_eq_joint (hf : ContDiff ℝ 1 (fun p : ℝ × E3 => f p.1 p.2)) (k : Fin 3) (t : ℝ) (x : E3) :
    pd k (f t) x = fderiv ℝ (fun p : ℝ × E3 => f p.1 p.2) (t, x) (0, Pi.single k 1) := by
  have h1 : HasFDerivAt (fun p : ℝ × E3 => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × E3 => f p.1 p.2) (t, x)) (t, x) :=
    (hf.differentiable one_ne_zero (t, x)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E3 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E3) x :=
    hasFDerivAt_prodMk_right t x
  have h3 := h1.comp x h2
  have h4 : fderiv ℝ (f t) x = (fderiv ℝ (fun p : ℝ × E3 => f p.1 p.2) (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ E3) := h3.fderiv
  simp [pd, h4]

lemma deriv_eq_joint (hf : ContDiff ℝ 1 (fun p : ℝ × E3 => f p.1 p.2)) (t : ℝ) (x : E3) :
    HasDerivAt (fun s => f s x)
      (fderiv ℝ (fun p : ℝ × E3 => f p.1 p.2) (t, x) (1, 0)) t := by
  have h1 : HasFDerivAt (fun p : ℝ × E3 => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × E3 => f p.1 p.2) (t, x)) (t, x) :=
    (hf.differentiable one_ne_zero (t, x)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E3)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact h1.comp_hasDerivAt t h2

lemma pd_joint_contDiff {m : WithTop ℕ∞} (hf : ContDiff ℝ n (fun p : ℝ × E3 => f p.1 p.2))
    (hmn : m + 1 ≤ n) (k : Fin 3) :
    ContDiff ℝ m (fun p : ℝ × E3 => pd k (f p.1) p.2) := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × E3 => f p.1 p.2) :=
    hf.of_le (le_trans (by simp) hmn)
  have h2 : (fun p : ℝ × E3 => pd k (f p.1) p.2)
      = fun p => fderiv ℝ (fun p : ℝ × E3 => f p.1 p.2) p (0, Pi.single k 1) := by
    funext p; exact pd_eq_joint h1 k p.1 p.2
  rw [h2]
  exact (hf.fderiv_right hmn).clm_apply contDiff_const

lemma deriv_joint_continuous (hf : ContDiff ℝ 1 (fun p : ℝ × E3 => f p.1 p.2)) :
    Continuous (fun p : ℝ × E3 => deriv (fun s => f s p.2) p.1) := by
  have h2 : (fun p : ℝ × E3 => deriv (fun s => f s p.2) p.1)
      = fun p => fderiv ℝ (fun p : ℝ × E3 => f p.1 p.2) p (1, 0) := by
    funext p; exact (deriv_eq_joint hf p.1 p.2).deriv
  rw [h2]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma pd_mul {a b : E3 → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (k : Fin 3) (x : E3) :
    pd k (fun y => a y * b y) x = a x * pd k b x + b x * pd k a x := by
  have := (((ha.differentiable one_ne_zero) x).hasFDerivAt.mul
    ((hb.differentiable one_ne_zero) x).hasFDerivAt).fderiv
  simp only [pd]
  rw [show (fun y => a y * b y) = a * b from rfl, this]
  simp

end Smooth

/-! ### Integration in time -/

lemma integral_combination {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B G D E F : α → ℝ} (a b g : ℝ) (hA : Integrable A μ) (hB : Integrable B μ)
    (hG : Integrable G μ) (hD : Integrable D μ) (hE : Integrable E μ) (hF : Integrable F μ) :
    ∫ x, (a * A x + b * B x - g * G x - D x - E x - F x) ∂μ
      = a * (∫ x, A x ∂μ) + b * (∫ x, B x ∂μ) - g * (∫ x, G x ∂μ) - (∫ x, D x ∂μ)
        - (∫ x, E x ∂μ) - ∫ x, F x ∂μ := by
  have i1 : Integrable (fun x => a * A x + b * B x) μ := (hA.const_mul a).add (hB.const_mul b)
  have i2 : Integrable (fun x => a * A x + b * B x - g * G x) μ := i1.sub (hG.const_mul g)
  have i3 : Integrable (fun x => a * A x + b * B x - g * G x - D x) μ := i2.sub hD
  have i4 : Integrable (fun x => a * A x + b * B x - g * G x - D x - E x) μ := i3.sub hE
  rw [integral_sub i4 hF, integral_sub i3 hE, integral_sub i2 hD,
    integral_sub i1 (hG.const_mul g), integral_add (hA.const_mul a) (hB.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- The integral of the time derivative is the endpoint difference. -/
lemma integral_deriv_eq_drift {Ω : Set E3} (hΩ : IsCompact Ω) {f : ℝ → E3 → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × E3 => f p.1 p.2)) {t₀ T : ℝ} (hT : 0 ≤ T) :
    ∫ t in t₀..(t₀ + T), ∫ x in Ω, deriv (fun s => f s x) t
      = ∫ x in Ω, (f (t₀ + T) x - f t₀ x) := by
  have hle : t₀ ≤ t₀ + T := by linarith
  have hcont := deriv_joint_continuous hf
  rw [intervalIntegral.integral_of_le hle, integral_integral_swap]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ∫ t in Ioc t₀ (t₀ + T), deriv (fun s => f s x) t = _
    rw [← intervalIntegral.integral_of_le hle]
    refine intervalIntegral.integral_deriv_eq_sub (fun t _ => ?_) ?_
    · exact (deriv_eq_joint hf t x).differentiableAt
    · exact (hcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  · rw [Measure.prod_restrict]
    have h1 : IntegrableOn (fun p : ℝ × E3 => deriv (fun s => f s p.2) p.1)
        (Icc t₀ (t₀ + T) ×ˢ Ω) (volume.prod volume) :=
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod hΩ)
    exact h1.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)

/-- A pointwise-in-time budget `∫ ∂ₜe = ∫ q` gives `Δ_T(e) = ⟨q⟩_T`. -/
lemma drift_eq_stAvg {Ω : Set E3} (hΩ : IsCompact Ω) {e q : ℝ → E3 → ℝ}
    (he : ContDiff ℝ 1 (fun p : ℝ × E3 => e p.1 p.2)) {t₀ T : ℝ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Icc t₀ (t₀ + T), ∫ x in Ω, deriv (fun s => e s x) t = ∫ x in Ω, q t x) :
    drift Ω t₀ T e = stAvg Ω t₀ T q := by
  have hle : t₀ ≤ t₀ + T := by linarith
  rw [drift, stAvg, ← integral_deriv_eq_drift hΩ he hT]
  congr 1
  exact intervalIntegral.integral_congr fun t ht => h t (by rwa [uIcc_of_le hle] at ht)

/-! ### Linearity of the space-time average -/

section Average

variable {Ω : Set E3} {t₀ T : ℝ} {f g : ℝ → E3 → ℝ}

lemma slice_integrable (hΩ : IsCompact Ω) (hf : Continuous (fun p : ℝ × E3 => f p.1 p.2)) (t : ℝ) :
    IntegrableOn (f t) Ω :=
  (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hΩ

lemma time_integrable (hΩ : IsCompact Ω) (hf : Continuous (fun p : ℝ × E3 => f p.1 p.2))
    (a b : ℝ) : IntervalIntegrable (fun t => ∫ x in Ω, f t x) volume a b :=
  (continuous_parametric_integral_of_continuous hf hΩ).intervalIntegrable _ _

lemma stAvg_add (hΩ : IsCompact Ω) (hf : Continuous (fun p : ℝ × E3 => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × E3 => g p.1 p.2)) :
    stAvg Ω t₀ T (fun t x => f t x + g t x) = stAvg Ω t₀ T f + stAvg Ω t₀ T g := by
  have h : ∀ t, ∫ x in Ω, (f t x + g t x) = (∫ x in Ω, f t x) + ∫ x in Ω, g t x := fun t =>
    integral_add (slice_integrable hΩ hf t) (slice_integrable hΩ hg t)
  simp only [stAvg, h]
  rw [intervalIntegral.integral_add (time_integrable hΩ hf _ _) (time_integrable hΩ hg _ _),
    mul_add]

lemma stAvg_const_mul (a : ℝ) :
    stAvg Ω t₀ T (fun t x => a * f t x) = a * stAvg Ω t₀ T f := by
  simp only [stAvg, integral_const_mul, intervalIntegral.integral_const_mul]
  ring

lemma stAvg_sub (hΩ : IsCompact Ω) (hf : Continuous (fun p : ℝ × E3 => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × E3 => g p.1 p.2)) :
    stAvg Ω t₀ T (fun t x => f t x - g t x) = stAvg Ω t₀ T f - stAvg Ω t₀ T g := by
  have h : ∀ t, ∫ x in Ω, (f t x - g t x) = (∫ x in Ω, f t x) - ∫ x in Ω, g t x := fun t =>
    integral_sub (slice_integrable hΩ hf t) (slice_integrable hΩ hg t)
  simp only [stAvg, h]
  rw [intervalIntegral.integral_sub (time_integrable hΩ hf _ _) (time_integrable hΩ hg _ _),
    mul_sub]

lemma stAvg_sum {ι : Type} (s : Finset ι) {F : ι → ℝ → E3 → ℝ} (hΩ : IsCompact Ω)
    (hF : ∀ i, Continuous (fun p : ℝ × E3 => F i p.1 p.2)) :
    stAvg Ω t₀ T (fun t x => ∑ i ∈ s, F i t x) = ∑ i ∈ s, stAvg Ω t₀ T (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stAvg]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [stAvg_add hΩ (hF a) (continuous_finsetSum _ fun i _ => hF i), ih]

lemma stAvg_nonneg (hT : 0 ≤ T) (hf : ∀ t x, 0 ≤ f t x) : 0 ≤ stAvg Ω t₀ T f := by
  refine mul_nonneg (inv_nonneg.2 (mul_nonneg hT measureReal_nonneg)) ?_
  exact intervalIntegral.integral_nonneg (by linarith) fun t _ => integral_nonneg fun x => hf t x

/-- If `∫ e(t)` stays bounded, the drift tends to zero. -/
lemma drift_tendsto_zero {C : ℝ} (hΩ : IsCompact Ω)
    (hf : Continuous (fun p : ℝ × E3 => f p.1 p.2)) (h : ∀ t ≥ t₀, |∫ x in Ω, f t x| ≤ C) :
    Tendsto (fun T => drift Ω t₀ T f) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => (T * volume.real Ω)⁻¹ * (2 * C)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T : ℝ => T⁻¹ * ((volume.real Ω)⁻¹ * (2 * C))) atTop
        (𝓝 (0 * ((volume.real Ω)⁻¹ * (2 * C)))) := tendsto_inv_atTop_zero.mul_const _
    rw [zero_mul] at h2
    refine h2.congr fun T => ?_
    rw [mul_inv]; ring
  refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun T hT => ?_) h1
  have e1 : ∫ x in Ω, (f (t₀ + T) x - f t₀ x) = (∫ x in Ω, f (t₀ + T) x) - ∫ x in Ω, f t₀ x :=
    integral_sub (slice_integrable hΩ hf _) (slice_integrable hΩ hf _)
  have h0 : 0 ≤ (T * volume.real Ω)⁻¹ := inv_nonneg.2 (mul_nonneg hT measureReal_nonneg)
  rw [drift, e1, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  refine mul_le_mul_of_nonneg_left ?_ h0
  calc |(∫ x in Ω, f (t₀ + T) x) - ∫ x in Ω, f t₀ x|
      ≤ |∫ x in Ω, f (t₀ + T) x| + |∫ x in Ω, f t₀ x| := abs_sub _ _
    _ ≤ 2 * C := by linarith [h (t₀ + T) (by linarith), h t₀ le_rfl]

end Average

end MixingLaw
