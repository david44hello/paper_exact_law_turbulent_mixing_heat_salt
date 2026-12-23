/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Defs.All

@[expose] public section

/-!
# The divergence theorem in the three geometries

For the periodic box and for layers with horizontal periods it follows from the divergence theorem
on boxes in Mathlib. For a layer with side walls it follows from the divergence theorem in the
plane for the cross-section, which is part of `CrossSection`.
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-! ### Period boxes in any dimension -/

lemma contDiff_div_continuous {n : ℕ} {F : (Fin n → ℝ) → Fin n → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous fun x => ∑ i, fderiv ℝ (fun y => F y i) x (Pi.single i 1) :=
  continuous_finsetSum _ fun k _ =>
    ((contDiff_pi.1 hF k).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The integral of a divergence over a period box is zero. -/
lemma integral_div_periodic {n : ℕ} {L : Fin (n + 1) → ℝ} (hL : ∀ k, 0 < L k)
    {F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hF : ContDiff ℝ 1 F)
    (hp : ∀ k x, F (x + Pi.single k (L k)) = F x) :
    ∫ x in Icc 0 L, ∑ i, fderiv ℝ (fun y => F y i) x (Pi.single i 1) = 0 := by
  have h0 : (0 : Fin (n + 1) → ℝ) ≤ L := fun k => (hL k).le
  have hFi : ∀ i, ContDiff ℝ 1 (fun x => F x i) := fun i => contDiff_pi.1 hF i
  rw [integral_divergence_of_hasFDerivAt_off_countable' 0 L h0 (fun i x => F x i)
    (fun i x => fderiv ℝ (fun y => F y i) x) ∅ countable_empty
    (fun i => (hFi i).continuous.continuousOn)
    (fun x _ i => ((hFi i).differentiable one_ne_zero x).hasFDerivAt)
    ((contDiff_div_continuous hF).continuousOn.integrableOn_compact isCompact_Icc)]
  refine Finset.sum_eq_zero fun i _ => sub_eq_zero.2 ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h : (i.insertNth (L i) x : Fin (n + 1) → ℝ)
      = i.insertNth ((0 : Fin (n + 1) → ℝ) i) x + Pi.single i (L i) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun j => ?_) j
    · simp
    · simp
  show F (i.insertNth (L i) x) i = F (i.insertNth ((0 : Fin (n + 1) → ℝ) i) x) i
  rw [h, hp i]

/-! ### Coordinates of a layer -/

lemma atHeight_two (y : Fin 2 → ℝ) (z : ℝ) : atHeight y z 2 = z := rfl

lemma atHeight_hor (y : Fin 2 → ℝ) (z : ℝ) : ![atHeight y z 0, atHeight y z 1] = y := by
  funext k; fin_cases k <;> rfl

lemma atHeight_self (x : E3) : atHeight ![x 0, x 1] (x 2) = x := by
  funext k; fin_cases k <;> rfl

lemma atHeight_continuous : Continuous fun p : (Fin 2 → ℝ) × ℝ => atHeight p.1 p.2 := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · show Continuous fun p : (Fin 2 → ℝ) × ℝ => p.1 0; fun_prop
  · show Continuous fun p : (Fin 2 → ℝ) × ℝ => p.1 1; fun_prop
  · exact continuous_snd

lemma Side.base_compact (side : Side) : IsCompact side.base := by
  cases side with
  | periodic ℓ hℓ => exact isCompact_Icc
  | walls S => exact S.isCompact

/-- The region of a layer. -/
def layerRegion (K : Set (Fin 2 → ℝ)) (H : ℝ) : Set E3 := {x | ![x 0, x 1] ∈ K ∧ x 2 ∈ Icc 0 H}

lemma layerRegion_eq_image (K : Set (Fin 2 → ℝ)) (H : ℝ) :
    layerRegion K H = (fun p : (Fin 2 → ℝ) × ℝ => atHeight p.1 p.2) '' (K ×ˢ Icc 0 H) := by
  ext x
  constructor
  · intro hx
    exact ⟨(![x 0, x 1], x 2), ⟨hx.1, hx.2⟩, atHeight_self x⟩
  · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
    exact ⟨by simpa only [atHeight_hor] using hy, hz⟩

lemma layerRegion_compact {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (H : ℝ) :
    IsCompact (layerRegion K H) := by
  rw [layerRegion_eq_image]
  exact (hK.prod isCompact_Icc).image atHeight_continuous

lemma Geometry.region_compact (Γ : Geometry) : IsCompact Γ.region := by
  cases Γ with
  | box L hL => exact isCompact_Icc
  | layer plates side H hH => exact layerRegion_compact side.base_compact H

/-- The splitting of a point into its height and its horizontal part. -/
def split : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 2

lemma split_atHeight (y : Fin 2 → ℝ) (z : ℝ) : split (atHeight y z) = (z, y) := by
  refine Prod.ext rfl ?_
  funext k; fin_cases k <;> rfl

lemma split_symm (z : ℝ) (y : Fin 2 → ℝ) : split.symm (z, y) = atHeight y z := by
  rw [MeasurableEquiv.symm_apply_eq, split_atHeight]

lemma layerRegion_eq_preimage (K : Set (Fin 2 → ℝ)) (H : ℝ) :
    layerRegion K H = split ⁻¹' (Icc 0 H ×ˢ K) := by
  ext x
  rw [← atHeight_self x, mem_preimage, split_atHeight]
  show (_ ∈ K ∧ _) ↔ _
  rw [atHeight_hor]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

lemma layer_integrable {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (H : ℝ) {f : E3 → ℝ}
    (hf : Continuous f) :
    IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => f (atHeight p.2 p.1)) (Icc 0 H ×ˢ K)
      (volume.prod volume) :=
  (hf.comp (atHeight_continuous.comp continuous_swap)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod hK)

lemma layer_integral_prod (K : Set (Fin 2 → ℝ)) (H : ℝ) (f : E3 → ℝ) :
    ∫ x in layerRegion K H, f x
      = ∫ p in Icc 0 H ×ˢ K, f (atHeight p.2 p.1) ∂((volume : Measure ℝ).prod volume) := by
  have hmp : MeasurePreserving split volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h := hmp.setIntegral_preimage_emb split.measurableEmbedding
    (fun p => f (split.symm p)) (Icc 0 H ×ˢ K)
  simp only [MeasurableEquiv.symm_apply_apply] at h
  rw [layerRegion_eq_preimage, h]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show f (split.symm (p.1, p.2)) = _
  rw [split_symm]

/-- Integration over a layer, first horizontally. -/
lemma layer_fubini {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) {H : ℝ} (hH : 0 ≤ H) {f : E3 → ℝ}
    (hf : Continuous f) :
    ∫ x in layerRegion K H, f x = ∫ z in (0 : ℝ)..H, ∫ y in K, f (atHeight y z) := by
  rw [layer_integral_prod, setIntegral_prod _ (layer_integrable hK H hf),
    intervalIntegral.integral_of_le hH, integral_Icc_eq_integral_Ioc]

/-- Integration over a layer, first vertically. -/
lemma layer_fubini' {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) {H : ℝ} (hH : 0 ≤ H) {f : E3 → ℝ}
    (hf : Continuous f) :
    ∫ x in layerRegion K H, f x = ∫ y in K, ∫ z in (0 : ℝ)..H, f (atHeight y z) := by
  have hi := layer_integrable hK H hf
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  rw [layer_integral_prod, setIntegral_prod _ (layer_integrable hK H hf),
    integral_integral_swap (f := fun z y => f (atHeight y z)) hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show ∫ z in Icc 0 H, f (atHeight y z) = ∫ z in (0 : ℝ)..H, f (atHeight y z)
  rw [intervalIntegral.integral_of_le hH, integral_Icc_eq_integral_Ioc]

lemma Geometry.volume_pos (Γ : Geometry) : 0 < volume.real Γ.region := by
  cases Γ with
  | box L hL =>
    have h0 : (0 : E3) ≤ L := fun k => (hL k).le
    show 0 < volume.real (Icc 0 L)
    rw [measureReal_def, Real.volume_Icc_pi_toReal h0]
    exact Finset.prod_pos fun k _ => by simpa using hL k
  | layer plates side H hH =>
    have h1 : 0 < volume.real side.base := by
      cases side with
      | periodic ℓ hℓ =>
        have h0 : (0 : Fin 2 → ℝ) ≤ ℓ := fun k => (hℓ k).le
        show 0 < volume.real (Icc 0 ℓ)
        rw [measureReal_def, Real.volume_Icc_pi_toReal h0]
        exact Finset.prod_pos fun k _ => by simpa using hℓ k
      | walls S => exact S.area_pos
    have h2 := layer_fubini side.base_compact hH.le (f := fun _ => 1) continuous_const
    simp only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const,
      sub_zero] at h2
    show 0 < volume.real (layerRegion side.base H)
    rw [h2]
    positivity

/-! ### The divergence theorem in a layer -/

lemma hasDerivAt_atHeight (y : Fin 2 → ℝ) (z : ℝ) :
    HasDerivAt (fun r => atHeight y r) (Pi.single 2 1) z := by
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · exact (hasDerivAt_const z (y 0)).congr_deriv (by simp)
  · exact (hasDerivAt_const z (y 1)).congr_deriv (by simp)
  · exact (hasDerivAt_id' z).congr_deriv (by simp)

/-- The horizontal inclusion as a linear map. -/
def horIncl : (Fin 2 → ℝ) →L[ℝ] E3 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0]

lemma hasFDerivAt_atHeight (y : Fin 2 → ℝ) (z : ℝ) :
    HasFDerivAt (fun y' => atHeight y' z) horIncl y := by
  refine hasFDerivAt_pi.2 fun k => ?_
  fin_cases k
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  · exact hasFDerivAt_const z y

lemma horIncl_single (k : Fin 2) : horIncl (Pi.single k 1) = Pi.single k.castSucc 1 := by
  funext j
  fin_cases k <;> fin_cases j <;> simp [horIncl]

lemma atHeight_contDiff (z : ℝ) : ContDiff ℝ 1 fun y : Fin 2 → ℝ => atHeight y z := by
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · show ContDiff ℝ 1 fun y : Fin 2 → ℝ => y 0; fun_prop
  · show ContDiff ℝ 1 fun y : Fin 2 → ℝ => y 1; fun_prop
  · exact contDiff_const

lemma fderiv_hor {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (y : Fin 2 → ℝ) (z : ℝ) (k : Fin 2) :
    fderiv ℝ (fun y' => f (atHeight y' z)) y (Pi.single k 1) = pd k.castSucc f (atHeight y z) := by
  have h := (hf.differentiable one_ne_zero (atHeight y z)).hasFDerivAt.comp y
    (hasFDerivAt_atHeight y z)
  rw [show (fun y' => f (atHeight y' z)) = f ∘ fun y' => atHeight y' z from rfl, h.fderiv]
  simp [horIncl_single, pd]

lemma pd_continuous {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (k : Fin 3) : Continuous (pd k f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The vertical part of the divergence theorem in a layer. -/
lemma layer_vertical {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) {H : ℝ} (hH : 0 ≤ H) {f : E3 → ℝ}
    (hf : ContDiff ℝ 1 f) :
    ∫ x in layerRegion K H, pd 2 f x = ∫ y in K, (f (atHeight y H) - f (atHeight y 0)) := by
  rw [layer_fubini' hK hH (pd_continuous hf 2)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => f (atHeight y z))
    (fun z _ => ?_) ?_
  · exact (hf.differentiable one_ne_zero (atHeight y z)).hasFDerivAt.comp_hasDerivAt z
      (hasDerivAt_atHeight y z)
  · exact ((pd_continuous hf 2).comp (atHeight_continuous.comp
      (continuous_const.prodMk continuous_id))).intervalIntegrable _ _

/-- The horizontal part of the divergence theorem in a layer. -/
lemma layer_horizontal {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) {H : ℝ} (hH : 0 ≤ H)
    {F : E3 → E3} (hF : ContDiff ℝ 1 F) :
    ∫ x in layerRegion K H, (pd 0 (fun y => F y 0) x + pd 1 (fun y => F y 1) x)
      = ∫ z in (0 : ℝ)..H, ∫ y in K,
        (fderiv ℝ (fun y' => F (atHeight y' z) 0) y (Pi.single 0 1)
          + fderiv ℝ (fun y' => F (atHeight y' z) 1) y (Pi.single 1 1)) := by
  have h0 := contDiff_pi.1 hF 0
  have h1 := contDiff_pi.1 hF 1
  have hc : Continuous fun x => pd 0 (fun y => F y 0) x + pd 1 (fun y => F y 1) x :=
    (pd_continuous h0 0).add (pd_continuous h1 1)
  rw [layer_fubini hK hH hc]
  refine intervalIntegral.integral_congr fun z _ => integral_congr_ae
    (Eventually.of_forall fun y => ?_)
  have e0 := fderiv_hor h0 y z 0
  have e1 := fderiv_hor h1 y z 1
  exact (congrArg₂ (· + ·) e0 e1).symm

lemma dvg_continuous {F : E3 → E3} (hF : ContDiff ℝ 1 F) : Continuous (dvg F) :=
  continuous_finsetSum _ fun k _ => pd_continuous (contDiff_pi.1 hF k) k

/-- **The divergence theorem** in each of the three geometries. -/
theorem Geometry.integral_dvg (Γ : Geometry) {F : E3 → E3} (hF : ContDiff ℝ 1 F)
    (hp : Γ.Periodic F) : ∫ x in Γ.region, dvg F x = Γ.outflux F := by
  cases Γ with
  | box L hL => exact integral_div_periodic hL hF hp
  | layer plates side H hH =>
    have hK := side.base_compact
    have hc := layerRegion_compact hK H
    have hk := contDiff_pi.1 hF
    have e1 : ∫ x in layerRegion side.base H, dvg F x
        = (∫ x in layerRegion side.base H, (pd 0 (fun y => F y 0) x + pd 1 (fun y => F y 1) x))
          + ∫ x in layerRegion side.base H, pd 2 (fun y => F y 2) x := by
      rw [← integral_add]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact Fin.sum_univ_three _
      · exact ((pd_continuous (hk 0) 0).add
          (pd_continuous (hk 1) 1)).continuousOn.integrableOn_compact hc
      · exact (pd_continuous (hk 2) 2).continuousOn.integrableOn_compact hc
    show ∫ x in layerRegion side.base H, dvg F x = _
    rw [e1, layer_vertical hK hH.le (hk 2), layer_horizontal hK hH.le hF, add_comm]
    cases side with
    | periodic ℓ hℓ =>
      show _ = (∫ y in Icc 0 ℓ, (F (atHeight y H) 2 - F (atHeight y 0) 2)) + 0
      congr 1
      refine (intervalIntegral.integral_congr (g := fun _ => 0) fun z _ => ?_).trans (by simp)
      have hV : ContDiff ℝ 1 fun (y : Fin 2 → ℝ) (k : Fin 2) => F (atHeight y z) k.castSucc :=
        contDiff_pi.2 fun k => (hk k.castSucc).comp (atHeight_contDiff z)
      have h := integral_div_periodic hℓ hV fun k y => by
        funext j
        have e : atHeight (y + Pi.single k (ℓ k)) z
            = atHeight y z + Pi.single k.castSucc (ℓ k) := by
          funext i; fin_cases k <;> fin_cases i <;> simp [atHeight]
        show F (atHeight (y + Pi.single k (ℓ k)) z) _ = _
        rw [e, hp k]
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) h
      exact (Fin.sum_univ_two (fun i : Fin 2 =>
        fderiv ℝ (fun y' => F (atHeight y' z) i.castSucc) y (Pi.single i 1))).symm
    | walls S =>
      show _ = (∫ y in S.carrier, (F (atHeight y H) 2 - F (atHeight y 0) 2)) + _
      congr 1
      refine intervalIntegral.integral_congr fun z _ => ?_
      exact S.divergence_theorem (fun y => ![F (atHeight y z) 0, F (atHeight y z) 1])
        (contDiff_pi.2 fun k => by
          fin_cases k
          · exact (hk 0).comp (atHeight_contDiff z)
          · exact (hk 1).comp (atHeight_contDiff z))

lemma dot_vert (a : E3) (r : ℝ) : dot a (vert r) = a 2 * r := by
  simp [dot, vert, Fin.sum_univ_three]

/-- A field without normal component on the boundary has no total outflux. -/
theorem Geometry.outflux_eq_zero (Γ : Geometry) {F : E3 → E3}
    (h : Γ.OnBoundary fun n x => dot (F x) n = 0) : Γ.outflux F = 0 := by
  cases Γ with
  | box L hL => rfl
  | layer plates side H hH =>
    have h1 : ∫ y in side.base, (F (atHeight y H) 2 - F (atHeight y 0) 2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have := h.1 y hy
      simp only [dot_vert, mul_one] at this
      rw [this.1, this.2, sub_zero]
    cases side with
    | periodic ℓ hℓ =>
      show (∫ y in Icc 0 ℓ, (F (atHeight y H) 2 - F (atHeight y 0) 2)) + 0 = 0
      rw [add_zero]; exact h1
    | walls S =>
      have h2 : ∀ᵐ y ∂S.arc, ∀ z ∈ Icc 0 H,
          dot (F (atHeight y z)) ![S.normal y 0, S.normal y 1, 0] = 0 := h.2
      show (∫ y in S.carrier, (F (atHeight y H) 2 - F (atHeight y 0) 2)) + _ = 0
      rw [show (∫ y in S.carrier, (F (atHeight y H) 2 - F (atHeight y 0) 2)) = 0 from h1, zero_add]
      refine (intervalIntegral.integral_congr (g := fun _ => 0) fun z hz => ?_).trans (by simp)
      rw [uIcc_of_le hH.le] at hz
      refine integral_eq_zero_of_ae (h2.mono fun y hy => ?_)
      have := hy z hz
      simpa [dot, Fin.sum_univ_three] using this

/-- A field without normal component on the boundary has a divergence of integral zero. -/
theorem Geometry.integral_dvg_eq_zero (Γ : Geometry) {F : E3 → E3} (hF : ContDiff ℝ 1 F)
    (hp : Γ.Periodic F) (h : Γ.OnBoundary fun n x => dot (F x) n = 0) :
    ∫ x in Γ.region, dvg F x = 0 := by
  rw [Γ.integral_dvg hF hp, Γ.outflux_eq_zero h]

end MixingLaw
