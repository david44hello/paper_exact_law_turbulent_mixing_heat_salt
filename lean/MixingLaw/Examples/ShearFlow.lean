/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.Moments
public import MixingLaw.Examples.SaltFinger

@[expose] public section

/-!
# The oscillating shear in the periodic box

`u = W cos(k x) cos(ω t) ẑ` carries scalars with explicit fluctuations. All hypotheses of Theorem 1
hold, and the eddy diffusivities are computed.
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-! ### Calculus with `cos(k x)` and `sin(k x)` -/

lemma pd_cosk (A k : ℝ) (j : Fin 3) : pd j (fun y => A * Real.cos (k * y 0))
    = fun x => if j = 0 then -(A * k) * Real.sin (k * x 0) else 0 := by
  funext x
  refine pd_comp_zero (f := fun r => A * Real.cos (k * r))
    (f' := fun r => -(A * k) * Real.sin (k * r)) (fun r => ?_) j x
  have h := (((hasDerivAt_id' r).const_mul k).cos).const_mul A
  exact h.congr_deriv (by ring)

lemma pd_sink (A k : ℝ) (j : Fin 3) : pd j (fun y => A * Real.sin (k * y 0))
    = fun x => if j = 0 then A * k * Real.cos (k * x 0) else 0 := by
  funext x
  refine pd_comp_zero (f := fun r => A * Real.sin (k * r))
    (f' := fun r => A * k * Real.cos (k * r)) (fun r => ?_) j x
  have h := (((hasDerivAt_id' r).const_mul k).sin).const_mul A
  exact h.congr_deriv (by ring)

lemma lap_cosk (A k : ℝ) (x : E3) :
    lap (fun y => A * Real.cos (k * y 0)) x = -(k ^ 2 * (A * Real.cos (k * x 0))) := by
  have h0 : ∀ j : Fin 3, pd j (fun _ : E3 => (0 : ℝ)) x = 0 := fun j => by simp [pd]
  have h1 : pd 1 (fun y => A * Real.cos (k * y 0)) = fun _ => 0 := by rw [pd_cosk]; simp
  have h2 : pd 2 (fun y => A * Real.cos (k * y 0)) = fun _ => 0 := by rw [pd_cosk]; simp
  have h3 : pd 0 (fun y => A * Real.cos (k * y 0)) = fun x => -(A * k) * Real.sin (k * x 0) := by
    rw [pd_cosk]; simp
  rw [lap, Fin.sum_univ_three, h1, h2, h3, h0, h0, pd_sink]
  simp
  ring

/-! ### Means over the box and over long times -/

section Means

variable {L : E3} {hL : ∀ k, 0 < L k} {k : ℝ} {n : ℤ}

lemma cosk_periodic (hL : ∀ k, 0 < L k) (hk : k = 2 * Real.pi * n / L 0) (j : Fin 3) (x : E3) :
    Real.cos (k * (x + Pi.single j (L j) : E3) 0) = Real.cos (k * x 0) ∧
    Real.sin (k * (x + Pi.single j (L j) : E3) 0) = Real.sin (k * x 0) := by
  have hL0 := (hL 0).ne'
  have h : k * L 0 = n * (2 * Real.pi) := by rw [hk]; field_simp
  by_cases hj : j = 0
  · subst hj
    have e : k * (x + Pi.single 0 (L 0) : E3) 0 = k * x 0 + n * (2 * Real.pi) := by
      rw [← h]; simp [mul_add]
    rw [e]
    exact ⟨Real.cos_add_int_mul_two_pi _ n, Real.sin_add_int_mul_two_pi _ n⟩
  · have e : (x + Pi.single j (L j) : E3) 0 = x 0 := by simp [Ne.symm hj]
    rw [e]
    exact ⟨rfl, rfl⟩

/-- The integral of the derivative of a periodic function of `x 0` over the box is zero. -/
lemma integral_deriv_zero (hL : ∀ k, 0 < L k) {f f' : ℝ → ℝ} (hf : ∀ r, HasDerivAt f (f' r) r)
    (hc : ContDiff ℝ 1 f)
    (hp : ∀ (j : Fin 3) (x : E3), f ((x + Pi.single j (L j) : E3) 0) = f (x 0)) :
    ∫ x in Icc 0 L, f' (x 0) = 0 := by
  let F : E3 → E3 := fun x => ![f (x 0), 0, 0]
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_pi.2 fun j => ?_
    fin_cases j
    · show ContDiff ℝ 1 fun x : E3 => f (x 0)
      exact hc.comp (by fun_prop)
    · exact contDiff_const
    · exact contDiff_const
  have h := (Geometry.box L hL).integral_dvg_eq_zero hF
    (fun j x => by
      have := hp j x
      funext i
      fin_cases i
      · exact this
      · rfl
      · rfl) trivial
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h0 : ∀ j : Fin 3, pd j (fun _ : E3 => (0 : ℝ)) x = 0 := fun j => by simp [pd]
  show f' (x 0) = dvg F x
  rw [dvg, Fin.sum_univ_three]
  show _ = pd 0 (fun y => f (y 0)) x + pd 1 (fun _ => (0 : ℝ)) x + pd 2 (fun _ => (0 : ℝ)) x
  rw [h0, h0, pd_comp_zero hf 0 x]
  simp

lemma integral_cosk (hL : ∀ k, 0 < L k) (hk : k = 2 * Real.pi * n / L 0) (hk0 : k ≠ 0) :
    ∫ x in Icc 0 L, Real.cos (k * x 0) = 0 := by
  refine integral_deriv_zero hL (f := fun r => k⁻¹ * Real.sin (k * r))
    (f' := fun r => Real.cos (k * r)) (fun r => ?_) (by fun_prop) fun j x => ?_
  · have h := (((hasDerivAt_id' r).const_mul k).sin).const_mul k⁻¹
    exact h.congr_deriv (by field_simp)
  · show k⁻¹ * _ = k⁻¹ * _
    rw [(cosk_periodic hL hk j x).2]

lemma integral_cosk_sq (hL : ∀ k, 0 < L k) (hk : k = 2 * Real.pi * n / L 0) (hk0 : k ≠ 0) :
    ∫ x in Icc 0 L, Real.cos (k * x 0) ^ 2 = volume.real (Icc 0 L) / 2 := by
  have h := integral_deriv_zero hL
    (f := fun r => (2 * k)⁻¹ * (Real.sin (k * r) * Real.cos (k * r)))
    (f' := fun r => Real.cos (k * r) ^ 2 - 1 / 2) (fun r => ?_) (by fun_prop) fun j x => ?_
  · have hc : Continuous fun x : E3 => Real.cos (k * x 0) ^ 2 := by fun_prop
    rw [integral_sub (hc.continuousOn.integrableOn_compact isCompact_Icc)
      (continuousOn_const.integrableOn_compact isCompact_Icc), setIntegral_const, smul_eq_mul] at h
    linarith
  · have h1 := (hasDerivAt_id' r).const_mul k
    have h2 := (h1.sin.fun_mul h1.cos).const_mul (2 * k)⁻¹
    refine h2.congr_deriv ?_
    have := Real.sin_sq_add_cos_sq (k * r)
    field_simp
    linear_combination -this
  · show (2 * k)⁻¹ * (_ * _) = (2 * k)⁻¹ * (_ * _)
    rw [(cosk_periodic hL hk j x).1, (cosk_periodic hL hk j x).2]

/-- The average of a product of a function of time and a function of space. -/
lemma stAvg_prod (Ω : Set E3) (t₀ T : ℝ) (f : ℝ → ℝ) (g : E3 → ℝ) :
    stAvg Ω t₀ T (fun t x => f t * g x)
      = (T⁻¹ * ∫ t in t₀..(t₀ + T), f t) * ((volume.real Ω)⁻¹ * ∫ x in Ω, g x) := by
  simp only [stAvg, integral_const_mul, intervalIntegral.integral_mul_const, mul_inv]
  ring

/-- The long-time mean of `a cos² + ω sin cos`. -/
lemma time_mean (a ω t₀ : ℝ) : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in t₀..(t₀ + T),
    (a * Real.cos (ω * t) ^ 2 + ω * (Real.sin (ω * t) * Real.cos (ω * t)))) atTop
    (𝓝 (if ω = 0 then a else a / 2)) := by
  split_ifs with h0
  · subst h0
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
    simp
    field_simp
  · let P : ℝ → ℝ := fun t => a * (Real.sin (ω * t) * Real.cos (ω * t)) / (2 * ω)
      + Real.sin (ω * t) ^ 2 / 2
    have hd : ∀ t, HasDerivAt (fun t => a / 2 * t + P t)
        (a * Real.cos (ω * t) ^ 2 + ω * (Real.sin (ω * t) * Real.cos (ω * t))) t := fun t => by
      have h1 := (hasDerivAt_id' t).const_mul ω
      have h2 := ((h1.sin.fun_mul h1.cos).const_mul a).div_const (2 * ω)
      have h3 := (h1.sin.fun_pow 2).div_const 2
      refine (((hasDerivAt_id' t).const_mul (a / 2)).fun_add (h2.fun_add h3)).congr_deriv ?_
      have := Real.sin_sq_add_cos_sq (ω * t)
      field_simp
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      linear_combination -a * this
    have hP : ∀ t, |P t| ≤ |a| / (2 * |ω|) + 1 / 2 := fun t => by
      have s1 := Real.abs_sin_le_one (ω * t)
      have s2 := Real.abs_cos_le_one (ω * t)
      have s3 : |Real.sin (ω * t) * Real.cos (ω * t)| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (Real.sin (ω * t)), abs_nonneg (Real.cos (ω * t))]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_mul, abs_mul 2 ω, abs_two]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) s3
      · rw [abs_div, abs_pow, abs_two]
        gcongr
        exact pow_le_one₀ (abs_nonneg _) s1
    have hi : ∀ T, ∫ t in t₀..(t₀ + T),
        (a * Real.cos (ω * t) ^ 2 + ω * (Real.sin (ω * t) * Real.cos (ω * t)))
        = a / 2 * T + (P (t₀ + T) - P t₀) := fun T => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    have h1 : Tendsto (fun T : ℝ => T⁻¹ * (P (t₀ + T) - P t₀)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun T : ℝ => T⁻¹ * (2 * (|a| / (2 * |ω|) + 1 / 2))) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.mul_const (2 * (|a| / (2 * |ω|) + 1 / 2))
      refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun T hT => ?_) h2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hT)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hT).le
      calc |P (t₀ + T) - P t₀| ≤ |P (t₀ + T)| + |P t₀| := abs_sub _ _
        _ ≤ _ := by linarith [hP (t₀ + T), hP t₀]
    have h2 := h1.const_add (a / 2)
    rw [add_zero] at h2
    refine h2.congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
    refine Eq.trans ?_ (congrArg (T⁻¹ * ·) (hi T)).symm
    show a / 2 + T⁻¹ * (P (t₀ + T) - P t₀) = T⁻¹ * (a / 2 * T + (P (t₀ + T) - P t₀))
    field_simp

end Means

/-! ### The flow -/

variable {M : ℕ} {L : E3} {hL : ∀ k, 0 < L k} {t₀ W k ω : ℝ} {κ G : Fin M → ℝ}

/-- The amplitude of the scalar fluctuation. -/
noncomputable def shearAmp (W k ω κ G t : ℝ) : ℝ :=
  -(G * W * (κ * k ^ 2 * Real.cos (ω * t) + ω * Real.sin (ω * t))) / (ω ^ 2 + (κ * k ^ 2) ^ 2)

lemma shear_c (i : Fin M) (t : ℝ) : (shearFlow L hL t₀ W k ω κ G).c i t
    = fun x => shearAmp W k ω (κ i) (G i) t * Real.cos (k * x 0) := by
  funext x
  simp only [shearFlow, shearAmp]
  ring

lemma shear_u (t : ℝ) (i : Fin 3) : (fun x => (shearFlow L hL t₀ W k ω κ G).u t x i)
    = fun x => (if i = 2 then W * Real.cos (ω * t) else 0) * Real.cos (k * x 0) := by
  funext x
  fin_cases i <;> simp [shearFlow, vert]
  ring

lemma shearAmp_deriv (hk0 : k ≠ 0) {κ₁ : ℝ} (hκ : 0 < κ₁) (G₁ t : ℝ) :
    HasDerivAt (shearAmp W k ω κ₁ G₁)
      (-(κ₁ * k ^ 2 * shearAmp W k ω κ₁ G₁ t) - G₁ * W * Real.cos (ω * t)) t := by
  have h1 := (hasDerivAt_id' t).const_mul ω
  have h2 := ((((h1.cos.const_mul (κ₁ * k ^ 2)).fun_add (h1.sin.const_mul ω)).const_mul
    (G₁ * W)).fun_neg).div_const (ω ^ 2 + (κ₁ * k ^ 2) ^ 2)
  refine h2.congr_deriv ?_
  have : ω ^ 2 + (κ₁ * k ^ 2) ^ 2 ≠ 0 := by positivity
  simp only [shearAmp]
  field_simp
  ring

lemma shearAmp_sq_le (hk0 : k ≠ 0) {κ₁ : ℝ} (hκ : 0 < κ₁) (G₁ t : ℝ) :
    shearAmp W k ω κ₁ G₁ t ^ 2 ≤ (G₁ * W) ^ 2 / (ω ^ 2 + (κ₁ * k ^ 2) ^ 2) := by
  have hN : 0 < ω ^ 2 + (κ₁ * k ^ 2) ^ 2 := by positivity
  have h1 : (κ₁ * k ^ 2 * Real.cos (ω * t) + ω * Real.sin (ω * t)) ^ 2
      ≤ ω ^ 2 + (κ₁ * k ^ 2) ^ 2 := by
    have h2 := Real.sin_sq_add_cos_sq (ω * t)
    have h3 : (κ₁ * k ^ 2 * Real.cos (ω * t) + ω * Real.sin (ω * t)) ^ 2
        + (κ₁ * k ^ 2 * Real.sin (ω * t) - ω * Real.cos (ω * t)) ^ 2
        = ω ^ 2 + (κ₁ * k ^ 2) ^ 2 := by
      linear_combination (ω ^ 2 + (κ₁ * k ^ 2) ^ 2) * h2
    linarith [sq_nonneg (κ₁ * k ^ 2 * Real.sin (ω * t) - ω * Real.cos (ω * t))]
  rw [shearAmp, div_pow, div_le_div_iff₀ (by positivity) hN, neg_sq, mul_pow]
  calc (G₁ * W) ^ 2 * (κ₁ * k ^ 2 * Real.cos (ω * t) + ω * Real.sin (ω * t)) ^ 2
        * (ω ^ 2 + (κ₁ * k ^ 2) ^ 2)
      ≤ (G₁ * W) ^ 2 * (ω ^ 2 + (κ₁ * k ^ 2) ^ 2) * (ω ^ 2 + (κ₁ * k ^ 2) ^ 2) := by gcongr
    _ = _ := by ring

lemma shear_advection (t : ℝ) (x : E3) {A : ℝ} :
    dot ((shearFlow L hL t₀ W k ω κ G).u t x) (grad (fun y => A * Real.cos (k * y 0)) x) = 0 := by
  simp only [dot, grad, pd_cosk, Fin.sum_univ_three]
  simp [shearFlow, vert]

/-- The averages of the vertical flux. -/
lemma shear_flux {n : ℤ} (hk : k = 2 * Real.pi * n / L 0) (hk0 : k ≠ 0) (i : Fin M) :
    Tendsto (fun T => stAvg (Icc 0 L) t₀ T fun t x =>
      (shearFlow L hL t₀ W k ω κ G).u t x 2 * (shearFlow L hL t₀ W k ω κ G).c i t x) atTop
      (𝓝 (-(G i * ((if ω = 0 then W ^ 2 / 2 else W ^ 2 / 4)
        * (κ i * k ^ 2 / (ω ^ 2 + (κ i * k ^ 2) ^ 2)))))) := by
  have e : (fun (t : ℝ) (x : E3) => (shearFlow L hL t₀ W k ω κ G).u t x 2
        * (shearFlow L hL t₀ W k ω κ G).c i t x)
      = fun t x => (-(G i * W ^ 2 / (ω ^ 2 + (κ i * k ^ 2) ^ 2))
        * (κ i * k ^ 2 * Real.cos (ω * t) ^ 2 + ω * (Real.sin (ω * t) * Real.cos (ω * t))))
        * Real.cos (k * x 0) ^ 2 := by
    funext t x
    have h1 := congrFun (shear_u (L := L) (hL := hL) (t₀ := t₀) (W := W) (k := k) (ω := ω)
      (κ := κ) (G := G) t 2) x
    rw [h1, shear_c, ite_eq_left rfl, shearAmp]
    ring
  have hv : 0 < volume.real (Icc 0 L : Set E3) := (Geometry.box L hL).volume_pos
  rw [e]
  have h2 := ((time_mean (κ i * k ^ 2) ω t₀).const_mul
    (-(G i * W ^ 2 / (ω ^ 2 + (κ i * k ^ 2) ^ 2)))).mul_const
    ((volume.real (Icc 0 L : Set E3))⁻¹ * ∫ x in Icc 0 L, Real.cos (k * x 0) ^ 2)
  rw [integral_cosk_sq hL hk hk0] at h2
  refine Tendsto.congr (fun T => ?_) (h2.trans (le_of_eq ?_))
  · rw [stAvg_prod, intervalIntegral.integral_const_mul, integral_cosk_sq hL hk hk0]
    ring
  · congr 1
    split_ifs <;> field_simp
    ring


lemma shear_solves {n : ℤ} (hk : k = 2 * Real.pi * n / L 0) (hk0 : k ≠ 0) (hκ : ∀ i, 0 < κ i) :
    (shearFlow L hL t₀ W k ω κ G).SolvesOn (Ici t₀) := by
  refine ⟨hκ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine contDiff_pi.2 fun i => ?_
    have e : (fun p : ℝ × E3 => (shearFlow L hL t₀ W k ω κ G).u p.1 p.2 i) = fun p =>
        (if i = 2 then W * Real.cos (ω * p.1) else 0) * Real.cos (k * p.2 0) := by
      funext p; exact congrFun (shear_u p.1 i) p.2
    rw [e]
    split_ifs <;> fun_prop
  · intro i
    have e : (fun p : ℝ × E3 => (shearFlow L hL t₀ W k ω κ G).c i p.1 p.2)
        = fun p => shearAmp W k ω (κ i) (G i) p.1 * Real.cos (k * p.2 0) := by
      funext p; exact congrFun (shear_c i p.1) p.2
    have h1 : ContDiff ℝ 2 (shearAmp W k ω (κ i) (G i)) := by
      unfold shearAmp
      exact ContDiff.div_const (by fun_prop) _
    rw [e]
    exact (h1.comp contDiff_fst).mul (by fun_prop)
  · intro t _ x _
    simp only [dvg, shear_u, pd_cosk, Fin.sum_univ_three]
    simp
  · intro t _
    refine ⟨fun j x => ?_, trivial⟩
    funext i
    have e := shear_u (L := L) (hL := hL) (t₀ := t₀) (W := W) (k := k) (ω := ω) (κ := κ) (G := G) t i
    have e1 := congrFun e (x + Pi.single j (L j))
    have e2 := congrFun e x
    exact e1.trans ((congrArg ((if i = 2 then W * Real.cos (ω * t) else 0) * ·)
      (cosk_periodic hL hk j x).1).trans e2.symm)
  · intro i t _
    have h1 : (Geometry.box L hL).ScalarCondition
        (fun x => shearAmp W k ω (κ i) (G i) t * Real.cos (k * x 0)) :=
      ⟨fun j x => congrArg (shearAmp W k ω (κ i) (G i) t * ·) (cosk_periodic hL hk j x).1, trivial⟩
    rw [← shear_c (L := L) (hL := hL) (t₀ := t₀)] at h1
    exact h1
  · intro i t _ x _
    have e1 : deriv (fun s => (shearFlow L hL t₀ W k ω κ G).c i s x) t
        = (-(κ i * k ^ 2 * shearAmp W k ω (κ i) (G i) t) - G i * W * Real.cos (ω * t))
          * Real.cos (k * x 0) := by
      have e2 : (fun s => (shearFlow L hL t₀ W k ω κ G).c i s x)
          = fun s => shearAmp W k ω (κ i) (G i) s * Real.cos (k * x 0) := by
        funext s; exact congrFun (shear_c i s) x
      rw [e2]
      exact ((shearAmp_deriv hk0 (hκ i) (G i) t).mul_const _).deriv
    have e3 : dot ((shearFlow L hL t₀ W k ω κ G).u t x) ((shearFlow L hL t₀ W k ω κ G).g i)
        = W * Real.cos (k * x 0) * Real.cos (ω * t) * G i := dot_vert _ _
    have e4 : (shearFlow L hL t₀ W k ω κ G).κ i = κ i := rfl
    rw [e1, e3, e4, shear_c, shear_advection, lap_cosk]
    ring

lemma shear_stationary {n : ℤ} (hk : k = 2 * Real.pi * n / L 0) (hk0 : k ≠ 0)
    (hκ : ∀ i, 0 < κ i) : (shearFlow L hL t₀ W k ω κ G).Stationary := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine ⟨(G i * W) ^ 2 / (ω ^ 2 + (κ i * k ^ 2) ^ 2)
      * ∫ x in Icc 0 L, Real.cos (k * x 0) ^ 2, fun t _ => ?_⟩
    have e : ∫ x in Icc 0 L, (shearFlow L hL t₀ W k ω κ G).c i t x ^ 2
        = shearAmp W k ω (κ i) (G i) t ^ 2 * ∫ x in Icc 0 L, Real.cos (k * x 0) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show (shearFlow L hL t₀ W k ω κ G).c i t x ^ 2 = _
      rw [shear_c, mul_pow]
    show ∫ x in Icc 0 L, (shearFlow L hL t₀ W k ω κ G).c i t x ^ 2 ≤ _
    rw [e]
    exact mul_le_mul_of_nonneg_right (shearAmp_sq_le hk0 (hκ i) (G i) t)
      (integral_nonneg fun x => sq_nonneg _)
  · have h0 : ∀ j : Fin 3, j ≠ 2 → ∃ q, Tendsto (fun T => stAvg (Icc 0 L) t₀ T fun t x =>
        (shearFlow L hL t₀ W k ω κ G).u t x j * (shearFlow L hL t₀ W k ω κ G).c i t x) atTop
        (𝓝 q) := fun j hj => by
      refine ⟨0, tendsto_const_nhds.congr fun T => ?_⟩
      have e : (fun (t : ℝ) (x : E3) => (shearFlow L hL t₀ W k ω κ G).u t x j
          * (shearFlow L hL t₀ W k ω κ G).c i t x) = fun _ _ => 0 := by
        funext t x
        have h1 := congrFun (shear_u (L := L) (hL := hL) (t₀ := t₀) (W := W) (k := k) (ω := ω)
          (κ := κ) (G := G) t j) x
        rw [h1, ite_eq_right hj, zero_mul, zero_mul]
      rw [e]
      simp [stAvg]
    by_cases hj : j = 2
    · subst hj; exact ⟨_, shear_flux hk hk0 i⟩
    · exact h0 j hj

/-- The shear flow solves the equations and is stationary, with vertical gradients and without net
through-flow. Its eddy diffusivities are `W²/4 · κᵢk² / (ω² + (κᵢk²)²)` for `ω ≠ 0`, with `W²/2`
instead of `W²/4` for `ω = 0`. -/
theorem shearFlow_mixing {n : ℤ} (hn : n ≠ 0) (hk : k = 2 * Real.pi * n / L 0) (hW : W ≠ 0)
    (hκ : ∀ i, 0 < κ i) (hG : ∀ i, G i ≠ 0) :
    (shearFlow L hL t₀ W k ω κ G).Mixing ∧
    ∀ i, (shearFlow L hL t₀ W k ω κ G).K i
      = (if ω = 0 then W ^ 2 / 2 else W ^ 2 / 4) * (κ i * k ^ 2 / (ω ^ 2 + (κ i * k ^ 2) ^ 2)) := by
  have hk0 : k ≠ 0 := by
    rw [hk]
    have := (hL 0).ne'
    have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    positivity
  have hKi : ∀ i, (shearFlow L hL t₀ W k ω κ G).K i = (if ω = 0 then W ^ 2 / 2 else W ^ 2 / 4)
      * (κ i * k ^ 2 / (ω ^ 2 + (κ i * k ^ 2) ^ 2)) := fun i => by
    have h1 : (shearFlow L hL t₀ W k ω κ G).flux i 2 = _ :=
      (shear_flux (hL := hL) (t₀ := t₀) (W := W) (ω := ω) (κ := κ) (G := G) hk hk0 i).limUnder_eq
    have h2 : (shearFlow L hL t₀ W k ω κ G).g i 2 = G i := rfl
    rw [Flow.K, h1, h2, neg_neg, mul_div_cancel_left₀ _ (hG i)]
  refine ⟨⟨shear_solves hk hk0 hκ, shear_stationary hk hk0 hκ, fun i => ⟨rfl, hG i⟩, fun t _ => ?_,
    fun h => absurd h id, fun i => ?_⟩, hKi⟩
  · have e : ∀ x : E3, (shearFlow L hL t₀ W k ω κ G).u t x 2
        = W * Real.cos (ω * t) * Real.cos (k * x 0) := fun x =>
      congrFun (shear_u (L := L) (hL := hL) (t₀ := t₀) (W := W) (k := k) (ω := ω)
        (κ := κ) (G := G) t 2) x
    show ∫ x in Icc 0 L, (shearFlow L hL t₀ W k ω κ G).u t x 2 = 0
    simp only [e]
    rw [integral_const_mul, integral_cosk hL hk hk0, mul_zero]
  · rw [hKi]
    have := hκ i
    split_ifs <;> positivity

/-- The shear velocity solves the Navier-Stokes equations without pressure gradient and with the
divergence-free body force `W (-ω sin(ω t) + ν k² cos(ω t)) cos(k x) ẑ`. Its advection terms vanish.
-/
theorem shearFlow_navierStokes (ν t : ℝ) (x : E3) :
    let F := shearFlow L hL t₀ W k ω κ G
    let f : E3 → E3 := fun y =>
      vert (W * (-ω * Real.sin (ω * t) + ν * k ^ 2 * Real.cos (ω * t)) * Real.cos (k * y 0))
    (∀ i, dot (F.u t x) (grad (fun y => F.u t y i) x) = 0) ∧
    (∀ i, dot (F.u t x) (grad (F.c i t) x) = 0) ∧
    dvg f x = 0 ∧
    ∀ i, deriv (fun s => F.u s x i) t + dot (F.u t x) (grad (fun y => F.u t y i) x)
      = ν * lap (fun y => F.u t y i) x + f x i := by
  intro F f
  have h1 : ∀ i, dot (F.u t x) (grad (fun y => F.u t y i) x) = 0 := fun i => by
    show dot (F.u t x) (grad (fun y => (shearFlow L hL t₀ W k ω κ G).u t y i) x) = 0
    rw [shear_u]; exact shear_advection t x
  refine ⟨h1, fun i => ?_, ?_, fun i => ?_⟩
  · show dot (F.u t x) (grad ((shearFlow L hL t₀ W k ω κ G).c i t) x) = 0
    rw [shear_c]; exact shear_advection t x
  · have h0 : ∀ j : Fin 3, pd j (fun _ : E3 => (0 : ℝ)) x = 0 := fun j => by simp [pd]
    rw [dvg, Fin.sum_univ_three]
    show pd 0 (fun _ => (0 : ℝ)) x + pd 1 (fun _ => (0 : ℝ)) x + pd 2 (fun y => W
      * (-ω * Real.sin (ω * t) + ν * k ^ 2 * Real.cos (ω * t)) * Real.cos (k * y 0)) x = 0
    rw [h0, h0, pd_cosk]
    simp
  · rw [h1 i]
    show deriv (fun s => (shearFlow L hL t₀ W k ω κ G).u s x i) t + 0
      = ν * lap (fun y => (shearFlow L hL t₀ W k ω κ G).u t y i) x + f x i
    rw [shear_u, lap_cosk]
    have e : (fun s => (shearFlow L hL t₀ W k ω κ G).u s x i)
        = fun s => (if i = 2 then W * Real.cos (ω * s) else 0) * Real.cos (k * x 0) := by
      funext s; exact congrFun (shear_u s i) x
    rw [e]
    have hd : HasDerivAt (fun s => W * Real.cos (ω * s) * Real.cos (k * x 0))
        (-(W * ω * Real.sin (ω * t) * Real.cos (k * x 0))) t := by
      have h := (((hasDerivAt_id' t).const_mul ω).cos.const_mul W).mul_const (Real.cos (k * x 0))
      exact h.congr_deriv (by ring)
    fin_cases i
    · simp [f, vert]
    · simp [f, vert]
    · simp only [Fin.reduceFinMk, ite_true]
      rw [hd.deriv]
      show _ = _ + W * _ * _
      ring

end MixingLaw
