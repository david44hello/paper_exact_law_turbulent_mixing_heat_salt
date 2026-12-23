/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.Moments

@[expose] public section

/-!
# Lemma 2: the Nusselt numbers
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

namespace Flow

variable {M : ℕ} {F : Flow M}


/-- `∂ₖ` of the full scalar. -/
lemma pd_full (hF : F.SolvesOn (Ici F.t₀)) (hV : F.Vertical) (C₀ : Fin M → ℝ) (i : Fin M) (t : ℝ)
    (k : Fin 3) (x : E3) :
    pd k (F.full C₀ i t) x = (if k = 2 then F.g i 2 else 0) + pd k (F.c i t) x := by
  have hc : ContDiff ℝ 1 (F.c i t) := (slice_contDiff (hF.c_smooth i) t).of_le one_le_two
  have h1 : F.full C₀ i t = fun y => (C₀ i + F.g i 2 * y 2) + F.c i t y := by
    funext y
    rw [full, (hV i).1, dot_vert_left]
    rfl
  have h2 : ContDiff ℝ 1 fun y : E3 => F.g i 2 * y 2 := contDiff_const.mul height_contDiff
  have h3 : pd k (fun _ : E3 => C₀ i) x = 0 := by simp [pd]
  rw [h1, pd_add (contDiff_const.add h2) hc, pd_add contDiff_const h2,
    pd_const_mul _ height_contDiff, pd_height, h3]
  split_ifs <;> ring

/-- The space integral of the vertical flux of the full scalar. -/
lemma totalFlux_integral (hF : F.SolvesOn (Ici F.t₀)) (hV : F.Vertical) (hw : F.NoThroughFlow)
    (C₀ : Fin M → ℝ) (i : Fin M) {t : ℝ} (ht : t ≥ F.t₀) :
    ∫ x in F.geo.region, (F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x)
      = ∫ x in F.geo.region, (F.u t x 2 * F.c i t x - F.κ i * pd 2 (F.c i t) x
        - F.κ i * F.g i 2) := by
  have hΩ := F.geo.region_compact
  obtain ⟨m0, m1⟩ := velocity_moments hF hw ht
  have cu : Continuous fun x => F.u t x 2 :=
    (hF.u_comp 2).continuous.comp (continuous_const.prodMk continuous_id)
  have cz : Continuous fun x : E3 => x 2 * F.u t x 2 := (continuous_apply 2).mul cu
  have iu : IntegrableOn (fun x => C₀ i * F.u t x 2) F.geo.region :=
    (continuous_const.mul cu).continuousOn.integrableOn_compact hΩ
  have iz : IntegrableOn (fun x => F.g i 2 * (x 2 * F.u t x 2)) F.geo.region :=
    (continuous_const.mul cz).continuousOn.integrableOn_compact hΩ
  have iq : IntegrableOn (fun x => F.u t x 2 * F.c i t x - F.κ i * pd 2 (F.c i t) x
      - F.κ i * F.g i 2) F.geo.region :=
    slice_integrable hΩ (f := fun t x => F.u t x 2 * F.c i t x - F.κ i * pd 2 (F.c i t) x
      - F.κ i * F.g i 2) (((hF.flux_continuous i 2).sub
        (continuous_const.mul (hF.pd_joint i 2).continuous)).sub continuous_const) t
  have h : ∀ x, F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x
      = (C₀ i * F.u t x 2 + F.g i 2 * (x 2 * F.u t x 2))
        + (F.u t x 2 * F.c i t x - F.κ i * pd 2 (F.c i t) x - F.κ i * F.g i 2) := fun x => by
    rw [pd_full hF hV, full, (hV i).1, dot_vert_left, ite_eq_left rfl]
    show _ = _
    simp only [vert, Matrix.cons_val]
    ring
  simp only [h]
  have iuz : IntegrableOn (fun x => C₀ i * F.u t x 2 + F.g i 2 * (x 2 * F.u t x 2))
      F.geo.region := iu.add iz
  rw [integral_add iuz iq, integral_add iu iz, integral_const_mul, integral_const_mul, m0, m1]
  ring

/-- The averages of the vertical flux of the full scalar on a window. -/
lemma totalFlux_window (hF : F.SolvesOn (Ici F.t₀)) (hV : F.Vertical) (hw : F.NoThroughFlow)
    (C₀ : Fin M → ℝ) (i : Fin M) {T : ℝ} (hT : 0 < T) :
    stAvg F.geo.region F.t₀ T
        (fun t x => F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x)
      = stAvg F.geo.region F.t₀ T (fun t x => F.u t x 2 * F.c i t x - F.κ i * pd 2 (F.c i t) x)
        - F.κ i * F.g i 2 := by
  have hΩ := F.geo.region_compact
  rw [stAvg_congr hT.le fun t ht => totalFlux_integral hF hV hw C₀ i ht.1,
    stAvg_sub hΩ ((hF.flux_continuous i 2).sub
      (continuous_const.mul (hF.pd_joint i 2).continuous)) continuous_const,
    stAvg_const F.geo.volume_pos hT]

lemma noThroughFlow_of_neumann (hN : F.geo.IsNeumann) : F.NoThroughFlow := by
  unfold NoThroughFlow
  cases hg : F.geo with
  | box L hL => rw [hg] at hN; exact absurd hN id
  | layer plates side H hH => trivial

/-- The total flux in (P) and (D) is `-Gᵢ (Kᵢ + κᵢ)`. The averages converge. -/
theorem totalFlux_of_not_neumann (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary)
    (hV : F.Vertical) (hw : F.NoThroughFlow) (hN : ¬ F.geo.IsNeumann) (C₀ : Fin M → ℝ)
    (i : Fin M) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x) atTop
      (𝓝 (F.totalFlux C₀ i)) ∧
    F.totalFlux C₀ i = -(F.g i 2 * (F.K i + F.κ i)) := by
  have hΩ := F.geo.region_compact
  have h1 : Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x) atTop
      (𝓝 (F.flux i 2 - F.κ i * F.g i 2)) := by
    refine ((hS.flux_tendsto i 2).sub_const _).congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
    refine Eq.trans ?_ (totalFlux_window hF hV hw C₀ i hT).symm
    congr 1
    refine stAvg_congr hT.le fun t ht => ?_
    have i1 := slice_integrable hΩ (f := fun t x => F.u t x 2 * F.c i t x)
      (hF.flux_continuous i 2) t
    have i2 := slice_integrable hΩ (f := fun t x => pd 2 (F.c i t) x)
      (hF.pd_joint i 2).continuous t
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul, dz_mean_zero hF hN i ht.1]
    ring
  have h2 : F.totalFlux C₀ i = F.flux i 2 - F.κ i * F.g i 2 := h1.limUnder_eq
  refine ⟨h2 ▸ h1, ?_⟩
  rw [h2, flux_eq hV]
  ring

/-- The total flux in (N) is the fixed boundary flux `-κᵢ Gᵢ`. The averages converge. -/
theorem totalFlux_of_neumann (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary)
    (hV : F.Vertical) (hN : F.geo.IsNeumann) (C₀ : Fin M → ℝ) (i : Fin M) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x) atTop
      (𝓝 (F.totalFlux C₀ i)) ∧
    F.totalFlux C₀ i = -(F.κ i * F.g i 2) := by
  have h1 : Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x) atTop
      (𝓝 (0 - F.κ i * F.g i 2)) := by
    refine ((height_drift hF hS i).sub_const _).congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
    refine Eq.trans ?_ (totalFlux_window hF hV (noThroughFlow_of_neumann hN) C₀ i hT).symm
    rw [height_balance hF hV hN i hT.le]
  have h2 : F.totalFlux C₀ i = 0 - F.κ i * F.g i 2 := h1.limUnder_eq
  refine ⟨h2 ▸ h1, ?_⟩
  rw [h2]
  ring

/-- The averages of `∂_z c` in (N) tend to `-Gᵢ Kᵢ / κᵢ`. -/
lemma dz_tendsto (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    (hN : F.geo.IsNeumann) (i : Fin M) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x => pd 2 (F.c i t) x) atTop
      (𝓝 (-(F.g i 2 * F.K i) / F.κ i)) := by
  have hΩ := F.geo.region_compact
  have hκ := (hF.κ_pos i).ne'
  have h1 := ((hS.flux_tendsto i 2).sub (height_drift hF hS i)).div_const (F.κ i)
  rw [flux_eq hV, sub_zero] at h1
  refine h1.congr' ((eventually_ge_atTop 0).mono fun T hT => ?_)
  show (stAvg _ _ _ _ - drift _ _ _ _) / F.κ i = _
  rw [height_balance hF hV hN i hT, stAvg_sub hΩ (hF.flux_continuous i 2)
    (continuous_const.mul (hF.pd_joint i 2).continuous), stAvg_const_mul]
  field_simp
  ring

/-- The difference between the plates is the mean of the vertical derivative. -/
lemma plateGradient_eq (hF : F.SolvesOn (Ici F.t₀)) (hV : F.Vertical) (hN : F.geo.IsNeumann)
    (i : Fin M) (t : ℝ) :
    F.geo.plateGradient (F.full 0 i t)
      = F.g i 2 + (volume.real F.geo.region)⁻¹ * ∫ x in F.geo.region, pd 2 (F.c i t) x := by
  have hc : ContDiff ℝ 1 (F.c i t) := (slice_contDiff (hF.c_smooth i) t).of_le one_le_two
  cases hg : F.geo with
  | box L hL => rw [hg] at hN; exact absurd hN id
  | layer plates side H hH =>
    have hK := side.base_compact
    have hv : volume.real (layerRegion side.base H) = H * volume.real side.base := by
      have h2 := layer_fubini hK hH.le (f := fun _ => 1) continuous_const
      simpa only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const,
        sub_zero] using h2
    have hvp : 0 < volume.real (layerRegion side.base H) :=
      (Geometry.layer plates side H hH).volume_pos
    have hA : volume.real side.base ≠ 0 := by
      intro h0; rw [hv, h0, mul_zero] at hvp; exact lt_irrefl _ hvp
    have hd : IntegrableOn (fun y => F.c i t (atHeight y H) - F.c i t (atHeight y 0)) side.base :=
      ((hc.continuous.comp (atHeight_contDiff H).continuous).sub
        (hc.continuous.comp (atHeight_contDiff 0).continuous)).continuousOn.integrableOn_compact hK
    have h1 : ∀ y, (F.full 0 i t (atHeight y H) - F.full 0 i t (atHeight y 0)) / H
        = F.g i 2 + H⁻¹ * (F.c i t (atHeight y H) - F.c i t (atHeight y 0)) := fun y => by
      rw [full, full, (hV i).1, dot_vert_left, dot_vert_left, atHeight_two, atHeight_two]
      show (0 + F.g i 2 * H + _ - (0 + F.g i 2 * 0 + _)) / H = F.g i 2 + H⁻¹ * _
      field_simp
      ring
    show (volume.real side.base)⁻¹ * ∫ y in side.base,
      (F.full 0 i t (atHeight y H) - F.full 0 i t (atHeight y 0)) / H = F.g i 2
        + (volume.real (layerRegion side.base H))⁻¹
          * ∫ x in layerRegion side.base H, pd 2 (F.c i t) x
    simp only [h1]
    rw [layer_vertical hK hH.le hc, integral_add (continuousOn_const.integrableOn_compact hK)
      (hd.const_mul _), integral_const_mul, setIntegral_const, hv, smul_eq_mul]
    field_simp

lemma plateGradient_window (hF : F.SolvesOn (Ici F.t₀)) (hV : F.Vertical) (hN : F.geo.IsNeumann)
    (i : Fin M) {T : ℝ} (hT : 0 < T) :
    T⁻¹ * ∫ t in F.t₀..(F.t₀ + T), F.geo.plateGradient (F.full 0 i t)
      = F.g i 2 + stAvg F.geo.region F.t₀ T fun t x => pd 2 (F.c i t) x := by
  have hΩ := F.geo.region_compact
  simp only [plateGradient_eq hF hV hN]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((time_integrable hΩ (hF.pd_joint i 2).continuous _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, stAvg, mul_inv]
  simp only [add_sub_cancel_left, smul_eq_mul]
  field_simp

/-- The realized mean gradient in (N) exists as a long-time limit, and
`κᵢ Gᵢᵉᶠᶠ = Gᵢ (κᵢ - Kᵢ)`. -/
theorem Geff_eq (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    (hN : F.geo.IsNeumann) (i : Fin M) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in F.t₀..(F.t₀ + T), F.geo.plateGradient (F.full 0 i t)) atTop
      (𝓝 (F.Geff i)) ∧
    F.κ i * F.Geff i = F.g i 2 * (F.κ i - F.K i) := by
  have hκ := (hF.κ_pos i).ne'
  have h1 : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in F.t₀..(F.t₀ + T),
      F.geo.plateGradient (F.full 0 i t)) atTop
      (𝓝 (F.g i 2 + -(F.g i 2 * F.K i) / F.κ i)) :=
    ((dz_tendsto hF hS hV hN i).const_add _).congr' ((eventually_gt_atTop 0).mono fun T hT =>
      (plateGradient_window hF hV hN i hT).symm)
  have h2 : F.Geff i = F.g i 2 + -(F.g i 2 * F.K i) / F.κ i := h1.limUnder_eq
  refine ⟨h2 ▸ h1, ?_⟩
  rw [h2]
  field_simp
  ring

/-- The mean of the vertical derivative of the fluctuation in (N) is `Gᵢᵉᶠᶠ - Gᵢ`. -/
theorem dz_average_neumann (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    (hN : F.geo.IsNeumann) (i : Fin M) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x => pd 2 (F.c i t) x) atTop
      (𝓝 (F.Geff i - F.g i 2)) := by
  have hκ := (hF.κ_pos i).ne'
  have h1 := dz_tendsto hF hS hV hN i
  have h2 : F.Geff i - F.g i 2 = -(F.g i 2 * F.K i) / F.κ i := by
    have h3 := (Geff_eq hF hS hV hN i).2
    field_simp
    linear_combination h3
  rwa [h2]

/-- An elementary lower bound on an interval: a function with the value `G` at `0` and a controlled
derivative cannot be small in `L²`. -/
lemma interval_bound {φ φ' : ℝ → ℝ} (h : ∀ z, HasDerivAt φ (φ' z) z) (hc : Continuous φ') {δ : ℝ}
    (hδ : 0 ≤ δ) :
    δ * φ 0 ^ 2 / 2 ≤ ∫ z in (0 : ℝ)..δ, (φ z ^ 2 + δ ^ 2 * φ' z ^ 2) := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun z => (h z).continuousAt
  have h1 : ∀ z, HasDerivAt (fun z => -(φ 0 * (δ - z) * φ z) - φ 0 ^ 2 / 2 * z)
      (φ 0 * φ z - φ 0 * (δ - z) * φ' z - φ 0 ^ 2 / 2) z := fun z => by
    have h2 := (((((hasDerivAt_id' z).const_sub δ).const_mul (φ 0)).fun_mul (h z)).fun_neg).fun_sub
      ((hasDerivAt_id' z).const_mul (φ 0 ^ 2 / 2))
    refine h2.congr_deriv ?_
    ring
  have c1 : Continuous fun z => φ 0 * φ z - φ 0 * (δ - z) * φ' z - φ 0 ^ 2 / 2 := by fun_prop
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := δ) (fun z _ => h1 z)
    (c1.intervalIntegrable _ _)
  have h4 : ∫ z in (0 : ℝ)..δ, (φ 0 * φ z - φ 0 * (δ - z) * φ' z - φ 0 ^ 2 / 2)
      ≤ ∫ z in (0 : ℝ)..δ, (φ z ^ 2 + δ ^ 2 * φ' z ^ 2) := by
    refine intervalIntegral.integral_mono_on hδ (c1.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun z hz => ?_
    have h5 : (δ - z) ^ 2 ≤ δ ^ 2 := by nlinarith [hz.1, hz.2]
    have h6 : (δ - z) ^ 2 * φ' z ^ 2 ≤ δ ^ 2 * φ' z ^ 2 :=
      mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
    nlinarith [sq_nonneg (φ 0 / 2 - φ z), sq_nonneg (φ 0 / 2 + (δ - z) * φ' z)]
  rw [h3] at h4
  refine le_trans (le_of_eq ?_) h4
  ring

/-- In (N) the gradient energy of the full scalar has a positive lower bound at all times. -/
lemma gradient_lower_bound (hF : F.SolvesOn (Ici F.t₀)) (hV : F.Vertical)
    (hN : F.geo.IsNeumann) (hH : F.BoundedH2) (i : Fin M) :
    ∃ m > 0, ∀ t ≥ F.t₀, m ≤ ∫ x in F.geo.region,
      dot (grad (F.full 0 i t) x) (grad (F.full 0 i t) x) := by
  obtain ⟨C, hC⟩ := hH i
  have hΩ := F.geo.region_compact
  have hG := (hV i).2
  have cf : ∀ t k, Continuous (pd k (F.full 0 i t)) := fun t k => by
    rw [show pd k (F.full 0 i t) = fun x => (if k = 2 then F.g i 2 else 0) + pd k (F.c i t) x from
      funext fun x => pd_full hF hV 0 i t k x]
    exact continuous_const.add (pd_continuous ((slice_contDiff (hF.c_smooth i) t).of_le one_le_two) k)
  have bound : ∀ t, F.geo.ScalarCondition (F.c i t) → ∀ δ, 0 < δ → δ ≤ (match F.geo with
      | .box _ _ => 1
      | .layer _ _ H _ => H) → (match F.geo with
      | .box _ _ => 1
      | .layer _ side _ _ => volume.real side.base) * (δ * F.g i 2 ^ 2 / 2)
        ≤ (∫ x in F.geo.region, dot (grad (F.full 0 i t) x) (grad (F.full 0 i t) x))
          + δ ^ 2 * ∫ x in F.geo.region, pd 2 (pd 2 (F.c i t)) x ^ 2 := by
    intro t hs δ hδ hδH
    have hc2 : ContDiff ℝ 2 (F.c i t) := slice_contDiff (hF.c_smooth i) t
    have hp : ContDiff ℝ 1 (pd 2 (F.c i t)) := pd_contDiff hc2 2
    have cp : Continuous (pd 2 (pd 2 (F.c i t))) := pd_continuous hp 2
    have cg : Continuous fun x => dot (grad (F.full 0 i t) x) (grad (F.full 0 i t) x) :=
      continuous_finsetSum _ fun k _ => (cf t k).mul (cf t k)
    cases hg : F.geo with
    | box L hL => rw [hg] at hN; exact absurd hN id
    | layer plates side H hH =>
      rw [hg] at hδH hs hN
      cases plates with
      | dirichlet => exact absurd hN id
      | neumann =>
        have hK := side.base_compact
        have hR := layerRegion_compact hK H
        have hf : Continuous fun x => (F.g i 2 + pd 2 (F.c i t) x) ^ 2
            + δ ^ 2 * pd 2 (pd 2 (F.c i t)) x ^ 2 :=
          ((continuous_const.add hp.continuous).pow 2).add (continuous_const.mul (cp.pow 2))
        have h0 : ∀ y ∈ side.base, pd 2 (F.c i t) (atHeight y 0) = 0 := fun y hy =>
          (hs.2.1 y hy).1
        have s1 : volume.real side.base * (δ * F.g i 2 ^ 2 / 2)
            ≤ ∫ x in layerRegion side.base δ, ((F.g i 2 + pd 2 (F.c i t) x) ^ 2
              + δ ^ 2 * pd 2 (pd 2 (F.c i t)) x ^ 2) := by
          rw [layer_fubini' hK hδ.le hf]
          have hint : IntegrableOn (fun y => ∫ z in (0 : ℝ)..δ,
              ((F.g i 2 + pd 2 (F.c i t) (atHeight y z)) ^ 2
                + δ ^ 2 * pd 2 (pd 2 (F.c i t)) (atHeight y z) ^ 2)) side.base := by
            refine Continuous.continuousOn ?_ |>.integrableOn_compact hK
            exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun y z => (F.g i 2 + pd 2 (F.c i t) (atHeight y z)) ^ 2
                + δ ^ 2 * pd 2 (pd 2 (F.c i t)) (atHeight y z) ^ 2)
              (hf.comp atHeight_continuous) 0 δ
          have h1 := setIntegral_mono_on (continuousOn_const (c := δ * F.g i 2 ^ 2 / 2)
            |>.integrableOn_compact hK) hint hK.measurableSet fun y hy => ?_
          · rwa [setIntegral_const, smul_eq_mul] at h1
          · have h2 : ∀ z, HasDerivAt (fun z => F.g i 2 + pd 2 (F.c i t) (atHeight y z))
                (pd 2 (pd 2 (F.c i t)) (atHeight y z)) z := fun z =>
              ((hp.differentiable one_ne_zero (atHeight y z)).hasFDerivAt.comp_hasDerivAt z
                (hasDerivAt_atHeight y z)).const_add _
            have h3 := interval_bound h2 (cp.comp (atHeight_continuous.comp
              (continuous_const.prodMk continuous_id))) hδ.le
            simp only [h0 y hy, add_zero] at h3
            exact h3
        have s2 : ∫ x in layerRegion side.base δ, ((F.g i 2 + pd 2 (F.c i t) x) ^ 2
              + δ ^ 2 * pd 2 (pd 2 (F.c i t)) x ^ 2)
            ≤ ∫ x in layerRegion side.base H, ((F.g i 2 + pd 2 (F.c i t) x) ^ 2
              + δ ^ 2 * pd 2 (pd 2 (F.c i t)) x ^ 2) := by
          refine setIntegral_mono_set (hf.continuousOn.integrableOn_compact hR)
            (Eventually.of_forall fun x => by positivity) (Eventually.of_forall fun x hx => ?_)
          exact ⟨hx.1, hx.2.1, hx.2.2.trans hδH⟩
        have s3 : ∫ x in layerRegion side.base H, ((F.g i 2 + pd 2 (F.c i t) x) ^ 2
              + δ ^ 2 * pd 2 (pd 2 (F.c i t)) x ^ 2)
            ≤ (∫ x in layerRegion side.base H,
                dot (grad (F.full 0 i t) x) (grad (F.full 0 i t) x))
              + δ ^ 2 * ∫ x in layerRegion side.base H, pd 2 (pd 2 (F.c i t)) x ^ 2 := by
          have i1 : IntegrableOn (fun x => (F.g i 2 + pd 2 (F.c i t) x) ^ 2)
              (layerRegion side.base H) :=
            ((continuous_const.add hp.continuous).pow 2).continuousOn.integrableOn_compact hR
          have i2 : IntegrableOn (fun x => pd 2 (pd 2 (F.c i t)) x ^ 2)
              (layerRegion side.base H) := (cp.pow 2).continuousOn.integrableOn_compact hR
          rw [integral_add i1 (i2.const_mul _), integral_const_mul]
          have h4 := integral_mono i1 (cg.continuousOn.integrableOn_compact hR) fun x => ?_
          · linarith
          · show (F.g i 2 + pd 2 (F.c i t) x) ^ 2 ≤ dot (grad (F.full 0 i t) x) (grad _ x)
            simp only [dot, grad, Fin.sum_univ_three]
            rw [pd_full hF hV 0 i t 2 x, ite_eq_left rfl]
            nlinarith [mul_self_nonneg (pd 0 (F.full 0 i t) x),
              mul_self_nonneg (pd 1 (F.full 0 i t) x)]
        exact (s1.trans s2).trans s3
  -- the second derivative is bounded
  have hB : ∀ t ≥ F.t₀, ∫ x in F.geo.region, pd 2 (pd 2 (F.c i t)) x ^ 2 ≤ C := by
    intro t ht
    have hc2 : ContDiff ℝ 2 (F.c i t) := slice_contDiff (hF.c_smooth i) t
    have cp : ∀ k, Continuous (pd k (F.c i t)) := fun k => pd_continuous (hc2.of_le one_le_two) k
    have cpp : ∀ j k, Continuous (pd j (pd k (F.c i t))) := fun j k =>
      pd_continuous (pd_contDiff hc2 k) j
    refine le_trans (integral_mono (((cpp 2 2).pow 2).continuousOn.integrableOn_compact hΩ)
      (Continuous.continuousOn (((hc2.continuous.pow 2).add (continuous_finsetSum _ fun k _ =>
        (cp k).pow 2)).add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        (cpp j k).pow 2)) |>.integrableOn_compact hΩ) fun x => ?_) (hC t ht)
    show pd 2 (pd 2 (F.c i t)) x ^ 2 ≤ F.c i t x ^ 2 + ∑ k, pd k (F.c i t) x ^ 2
      + ∑ j, ∑ k, pd j (pd k (F.c i t)) x ^ 2
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (F.c i t x), sq_nonneg (pd 0 (F.c i t) x), sq_nonneg (pd 1 (F.c i t) x),
      sq_nonneg (pd 2 (F.c i t) x), sq_nonneg (pd 0 (pd 0 (F.c i t)) x),
      sq_nonneg (pd 0 (pd 1 (F.c i t)) x), sq_nonneg (pd 0 (pd 2 (F.c i t)) x),
      sq_nonneg (pd 1 (pd 0 (F.c i t)) x), sq_nonneg (pd 1 (pd 1 (F.c i t)) x),
      sq_nonneg (pd 1 (pd 2 (F.c i t)) x), sq_nonneg (pd 2 (pd 0 (F.c i t)) x),
      sq_nonneg (pd 2 (pd 1 (F.c i t)) x)]
  -- choose `δ`
  have hC0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg _).trans (hB F.t₀ le_rfl)
  obtain ⟨A, hA, H, hH0, hbound⟩ : ∃ A > 0, ∃ H > 0, ∀ t, F.geo.ScalarCondition (F.c i t) →
      ∀ δ, 0 < δ → δ ≤ H → A * (δ * F.g i 2 ^ 2 / 2)
        ≤ (∫ x in F.geo.region, dot (grad (F.full 0 i t) x) (grad (F.full 0 i t) x))
          + δ ^ 2 * ∫ x in F.geo.region, pd 2 (pd 2 (F.c i t)) x ^ 2 := by
    refine ⟨_, ?_, _, ?_, bound⟩
    · cases hg : F.geo with
      | box L hL => exact one_pos
      | layer plates side H hH =>
        have h1 := (Geometry.layer plates side H hH).volume_pos
        have h2 := layer_fubini side.base_compact hH.le (f := fun _ => 1) continuous_const
        simp only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const,
          sub_zero] at h2
        have h3 : 0 < H * volume.real side.base := h2 ▸ h1
        exact pos_of_mul_pos_right h3 hH.le
    · cases hg : F.geo with
      | box L hL => exact one_pos
      | layer plates side H hH => exact hH
  have hG2 : 0 < F.g i 2 ^ 2 := by positivity
  let δ := min H (A * F.g i 2 ^ 2 / (4 * (C + 1)))
  have hδ : 0 < δ := lt_min hH0 (by positivity)
  have hδ2 : δ * (4 * (C + 1)) ≤ A * F.g i 2 ^ 2 := by
    have := min_le_right H (A * F.g i 2 ^ 2 / (4 * (C + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨δ * (A * F.g i 2 ^ 2) / 4, by positivity, fun t ht => ?_⟩
  have h1 := hbound t (hF.c_boundary i t ht) δ hδ (min_le_left _ _)
  have h2 : δ ^ 2 * ∫ x in F.geo.region, pd 2 (pd 2 (F.c i t)) x ^ 2 ≤ δ ^ 2 * C :=
    mul_le_mul_of_nonneg_left (hB t ht) (sq_nonneg _)
  have h3 : δ * (δ * (4 * (C + 1))) ≤ δ * (A * F.g i 2 ^ 2) :=
    mul_le_mul_of_nonneg_left hδ2 hδ.le
  nlinarith [sq_nonneg δ]

/-- In (N) with uniform `H²` bounds the gradient of the full scalar cannot vanish:
`⟨|∇Cᵢ|²⟩ = Gᵢ Gᵢᵉᶠᶠ > 0`. -/
theorem full_gradient_neumann (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    (hN : F.geo.IsNeumann) (hH : F.BoundedH2) (i : Fin M) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (F.full 0 i t) x) (grad (F.full 0 i t) x)) atTop (𝓝 (F.g i 2 * F.Geff i)) ∧
    0 < F.g i 2 * F.Geff i := by
  have hΩ := F.geo.region_compact
  have hκ := (hF.κ_pos i).ne'
  have cd := (hF.pd_joint i 2).continuous
  have e1 : ∀ t x, dot (grad (F.full 0 i t) x) (grad (F.full 0 i t) x)
      = (dot (grad (F.c i t) x) (grad (F.c i t) x) + 2 * F.g i 2 * pd 2 (F.c i t) x)
        + F.g i 2 ^ 2 := fun t x => by
    simp only [dot, grad, Fin.sum_univ_three, pd_full hF hV]
    simp
    ring
  have c1 : Continuous (fun p : ℝ × E3 => dot (grad (F.c i p.1) p.2) (grad (F.c i p.1) p.2)
      + 2 * F.g i 2 * pd 2 (F.c i p.1) p.2) :=
    (hF.grad_continuous i i).add (continuous_const.mul cd)
  have h1 : Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (F.full 0 i t) x) (grad (F.full 0 i t) x)) atTop
      (𝓝 (F.gradCorr i i + 2 * F.g i 2 * (F.Geff i - F.g i 2) + F.g i 2 ^ 2)) := by
    refine ((((gradCorr_tendsto hF hS i i).1).add ((dz_average_neumann hF hS hV hN i).const_mul
      (2 * F.g i 2))).add_const (F.g i 2 ^ 2)).congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
    simp only [e1]
    rw [stAvg_add hΩ c1 continuous_const, stAvg_const F.geo.volume_pos hT,
      stAvg_add hΩ (hF.grad_continuous i i) (continuous_const.mul cd), stAvg_const_mul]
  have h2 : F.gradCorr i i + 2 * F.g i 2 * (F.Geff i - F.g i 2) + F.g i 2 ^ 2
      = F.g i 2 * F.Geff i := by
    have h3 := (Geff_eq hF hS hV hN i).2
    rw [gradCorr_eq hF hS hV i i, kernel_diag hF.κ_pos]
    field_simp
    linear_combination F.g i 2 * h3
  rw [h2] at h1
  refine ⟨h1, ?_⟩
  obtain ⟨m, hm, hb⟩ := gradient_lower_bound hF hV hN hH i
  refine lt_of_lt_of_le (div_pos hm F.geo.volume_pos)
    (ge_of_tendsto h1 ((eventually_gt_atTop 0).mono fun T hT => ?_))
  refine le_stAvg hΩ F.geo.volume_pos hT ?_ fun t ht => hb t ht.1
  simp only [e1]
  exact c1.add continuous_const

end Flow

end MixingLaw
