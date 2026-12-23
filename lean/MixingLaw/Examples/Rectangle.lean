/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.Geometry

@[expose] public section

/-!
# A rectangle is a cross-section

So layers with side walls exist, and for rectangular ones nothing is assumed: the divergence theorem
in the plane is proved here from the one for boxes in Mathlib.
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

namespace Rectangle

/-- The arc length on an edge `φ` that is parametrized by its arc length in `(0, r]`. -/
noncomputable def edge (r : ℝ) (φ : ℝ → Fin 2 → ℝ) : Measure (Fin 2 → ℝ) :=
  (volume.restrict (Ioc 0 r)).map φ

/-- The arc length on the boundary of `[0, a] × [0, b]`: bottom, top, left and right edge. -/
noncomputable def arc (a b : ℝ) : Measure (Fin 2 → ℝ) :=
  edge a (fun s => ![s, 0]) + edge a (fun s => ![s, b])
    + (edge b (fun s => ![0, s]) + edge b (fun s => ![a, s]))

/-- The outer unit normal on the boundary of `[0, a] × [0, b]`. -/
noncomputable def normal (b : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if y 1 = 0 then ![0, -1] else if y 1 = b then ![0, 1] else if y 0 = 0 then ![-1, 0] else ![1, 0]

lemma normal_measurable (b : ℝ) : Measurable (normal b) :=
  Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const) measurable_const
    (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
      measurable_const
      (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
        measurable_const measurable_const))

lemma normal_unit (b : ℝ) (y : Fin 2 → ℝ) : normal b y 0 ^ 2 + normal b y 1 ^ 2 = 1 := by
  unfold normal
  split_ifs <;> simp

instance edge_finite (r : ℝ) (φ : ℝ → Fin 2 → ℝ) : IsFiniteMeasure (edge r φ) := by
  unfold edge
  infer_instance

instance arc_finite (a b : ℝ) : IsFiniteMeasure (arc a b) := by
  unfold arc
  infer_instance

lemma continuous_hor (c : ℝ) : Continuous fun s : ℝ => (![s, c] : Fin 2 → ℝ) := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact continuous_id
  · exact continuous_const

lemma continuous_ver (c : ℝ) : Continuous fun s : ℝ => (![c, s] : Fin 2 → ℝ) := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact continuous_const
  · exact continuous_id

/-! ### The boundary -/

lemma mem_rect {a b : ℝ} {y : Fin 2 → ℝ} :
    y ∈ Icc 0 ![a, b] ↔ (0 ≤ y 0 ∧ y 0 ≤ a) ∧ (0 ≤ y 1 ∧ y 1 ≤ b) := by
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  tauto

lemma mem_frontier {a b : ℝ} {y : Fin 2 → ℝ} (hy : y ∈ Icc 0 ![a, b])
    (h : y 0 = 0 ∨ y 0 = a ∨ y 1 = 0 ∨ y 1 = b) : y ∈ frontier (Icc 0 ![a, b]) := by
  refine ⟨subset_closure hy, fun hi => ?_⟩
  rw [← pi_univ_Icc, interior_pi_set finite_univ] at hi
  have h0 := hi 0 (mem_univ _)
  have h1 := hi 1 (mem_univ _)
  simp only [interior_Icc, mem_Ioo, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  rcases h with h | h | h | h <;> linarith [h0.1, h0.2, h1.1, h1.2]

lemma edge_null {r : ℝ} {φ : ℝ → Fin 2 → ℝ} (hφ : Continuous φ) {A : Set (Fin 2 → ℝ)}
    (hA : MeasurableSet A) (h : ∀ s ∈ Ioc 0 r, φ s ∈ A) : edge r φ Aᶜ = 0 := by
  rw [edge, Measure.map_apply hφ.measurable hA.compl,
    Measure.restrict_apply (hφ.measurable hA.compl)]
  convert measure_empty (μ := (volume : Measure ℝ))
  refine eq_empty_of_forall_notMem fun s hs => hs.1 (h s hs.2)

lemma arc_frontier {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    arc a b (frontier (Icc 0 ![a, b]))ᶜ = 0 := by
  have hA : MeasurableSet (frontier (Icc 0 ![a, b])) := isClosed_frontier.measurableSet
  simp only [arc, Measure.add_apply]
  rw [edge_null (continuous_hor 0) hA, edge_null (continuous_hor b) hA,
    edge_null (continuous_ver 0) hA, edge_null (continuous_ver a) hA]
  · simp
  · exact fun s hs => mem_frontier (mem_rect.2 ⟨⟨ha.le, le_rfl⟩, hs.1.le, hs.2⟩) (by simp)
  · exact fun s hs => mem_frontier (mem_rect.2 ⟨⟨le_rfl, ha.le⟩, hs.1.le, hs.2⟩) (by simp)
  · exact fun s hs => mem_frontier (mem_rect.2 ⟨⟨hs.1.le, hs.2⟩, hb.le, le_rfl⟩) (by simp)
  · exact fun s hs => mem_frontier (mem_rect.2 ⟨⟨hs.1.le, hs.2⟩, le_rfl, hb.le⟩) (by simp)

/-! ### The flux through an edge -/

lemma flux_measurable {V : (Fin 2 → ℝ) → Fin 2 → ℝ} (hV : Continuous V) (b : ℝ) :
    Measurable fun y => V y 0 * normal b y 0 + V y 1 * normal b y 1 := by
  have h0 : Measurable fun y => V y 0 := ((continuous_apply 0).comp hV).measurable
  have h1 : Measurable fun y => V y 1 := ((continuous_apply 1).comp hV).measurable
  have n0 : Measurable fun y => normal b y 0 := (measurable_pi_apply 0).comp (normal_measurable b)
  have n1 : Measurable fun y => normal b y 1 := (measurable_pi_apply 1).comp (normal_measurable b)
  exact (h0.mul n0).add (h1.mul n1)

/-- The flux through an edge on which the normal is `n`. -/
lemma edge_flux {V : (Fin 2 → ℝ) → Fin 2 → ℝ} (hV : Continuous V) (b : ℝ) {r : ℝ} (hr : 0 ≤ r)
    {φ : ℝ → Fin 2 → ℝ} (hφ : Continuous φ) (n : Fin 2 → ℝ)
    (hn : ∀ᵐ s ∂volume.restrict (Ioc 0 r), normal b (φ s) = n) :
    Integrable (fun y => V y 0 * normal b y 0 + V y 1 * normal b y 1) (edge r φ) ∧
    ∫ y, (V y 0 * normal b y 0 + V y 1 * normal b y 1) ∂edge r φ
      = ∫ s in (0 : ℝ)..r, (V (φ s) 0 * n 0 + V (φ s) 1 * n 1) := by
  have hm := (flux_measurable hV b).aestronglyMeasurable (μ := edge r φ)
  have he : (fun s => V (φ s) 0 * normal b (φ s) 0 + V (φ s) 1 * normal b (φ s) 1)
      =ᵐ[volume.restrict (Ioc 0 r)] fun s => V (φ s) 0 * n 0 + V (φ s) 1 * n 1 :=
    hn.mono fun s hs => by simp only [hs]
  have hc : Continuous fun s => V (φ s) 0 * n 0 + V (φ s) 1 * n 1 :=
    ((((continuous_apply 0).comp hV).comp hφ).mul continuous_const).add
      ((((continuous_apply 1).comp hV).comp hφ).mul continuous_const)
  constructor
  · refine (integrable_map_measure hm hφ.aemeasurable).2 (Integrable.congr ?_ he.symm)
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · rw [edge, integral_map hφ.aemeasurable hm, integral_congr_ae he,
      intervalIntegral.integral_of_le hr]

lemma ae_edge {r : ℝ} {p : ℝ → Prop} (h : ∀ s, 0 < s → s < r → p s) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 r), p s := by
  have h1 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ r := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h1] with s hs hne
  exact h s hs.1 (lt_of_le_of_ne hs.2 hne)

/-- The total flux through the boundary of a rectangle. -/
lemma arc_flux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {V : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hV : Continuous V) :
    ∫ y, (V y 0 * normal b y 0 + V y 1 * normal b y 1) ∂arc a b
      = (((∫ s in (0 : ℝ)..a, V ![s, b] 1) - ∫ s in (0 : ℝ)..a, V ![s, 0] 1)
        + ∫ s in (0 : ℝ)..b, V ![a, s] 0) - ∫ s in (0 : ℝ)..b, V ![0, s] 0 := by
  obtain ⟨i1, e1⟩ := edge_flux hV b ha.le (continuous_hor 0) ![0, -1]
    (ae_edge fun s _ _ => by simp [normal])
  obtain ⟨i2, e2⟩ := edge_flux hV b ha.le (continuous_hor b) ![0, 1]
    (ae_edge fun s _ _ => by simp [normal, hb.ne'])
  obtain ⟨i3, e3⟩ := edge_flux hV b hb.le (continuous_ver 0) ![-1, 0]
    (ae_edge fun s h0 h1 => by simp [normal, h0.ne', h1.ne])
  obtain ⟨i4, e4⟩ := edge_flux hV b hb.le (continuous_ver a) ![1, 0]
    (ae_edge fun s h0 h1 => by simp [normal, h0.ne', h1.ne, ha.ne'])
  rw [arc, integral_add_measure (i1.add_measure i2) (i3.add_measure i4),
    integral_add_measure i1 i2, integral_add_measure i3 i4, e1, e2, e3, e4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, mul_neg, zero_add,
    add_zero, intervalIntegral.integral_neg]
  ring

/-! ### The divergence theorem -/

/-- The plane as a product. -/
noncomputable def pair : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

lemma pair_apply (p : ℝ × ℝ) : pair p = ![p.1, p.2] := rfl

lemma pair_fst : pair (1, 0) = Pi.single 0 1 := by
  rw [pair_apply]; funext k; fin_cases k <;> simp

lemma pair_snd : pair (0, 1) = Pi.single 1 1 := by
  rw [pair_apply]; funext k; fin_cases k <;> simp

lemma integral_rect (a b : ℝ) (f : (Fin 2 → ℝ) → ℝ) :
    ∫ y in Icc 0 ![a, b], f y = ∫ p in Icc ((0, 0) : ℝ × ℝ) (a, b), f (pair p) := by
  have h := ((volume_preserving_finTwoArrow ℝ).symm _).setIntegral_preimage_emb
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding f (Icc 0 ![a, b])
  rw [← h]
  have hs : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ⁻¹' Icc 0 ![a, b]
      = Icc ((0, 0) : ℝ × ℝ) (a, b) := by
    ext p
    have : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm p = ![p.1, p.2] := rfl
    rw [mem_preimage, this, mem_rect]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc, Prod.le_def]
    tauto
  rw [hs]
  rfl

lemma divergence {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {V : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hV : ContDiff ℝ 1 V) :
    ∫ y in Icc 0 ![a, b], (fderiv ℝ (fun y' => V y' 0) y (Pi.single 0 1)
        + fderiv ℝ (fun y' => V y' 1) y (Pi.single 1 1))
      = (((∫ s in (0 : ℝ)..a, V ![s, b] 1) - ∫ s in (0 : ℝ)..a, V ![s, 0] 1)
        + ∫ s in (0 : ℝ)..b, V ![a, s] 0) - ∫ s in (0 : ℝ)..b, V ![0, s] 0 := by
  have hk : ∀ k, ContDiff ℝ 1 fun y => V y k := contDiff_pi.1 hV
  have hd : ∀ k (p : ℝ × ℝ), HasFDerivAt (fun q => V (pair q) k)
      ((fderiv ℝ (fun y => V y k) (pair p)).comp (pair : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ))) p :=
    fun k p => (((hk k).differentiable one_ne_zero (pair p)).hasFDerivAt).comp p pair.hasFDerivAt
  have hc : ∀ k, Continuous fun q => V (pair q) k := fun k => (hk k).continuous.comp pair.continuous
  have hD : ∀ k (v : Fin 2 → ℝ), Continuous fun p => fderiv ℝ (fun y => V y k) (pair p) v :=
    fun k v => (((hk k).continuous_fderiv one_ne_zero).comp pair.continuous).clm_apply
      continuous_const
  have key := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun q => V (pair q) 0) (fun q => V (pair q) 1)
    (fun p => (fderiv ℝ (fun y => V y 0) (pair p)).comp (pair : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ)))
    (fun p => (fderiv ℝ (fun y => V y 1) (pair p)).comp (pair : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ)))
    (0, 0) (a, b) (Prod.mk_le_mk.2 ⟨ha.le, hb.le⟩) (hc 0).continuousOn (hc 1).continuousOn
    (fun p _ => hd 0 p) (fun p _ => hd 1 p)
    (((hD 0 (pair (1, 0))).add (hD 1 (pair (0, 1)))).continuousOn.integrableOn_compact
      isCompact_Icc)
  rw [integral_rect]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, pair_fst,
    pair_snd] at key
  exact key

lemma area_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < volume.real (Icc 0 ![a, b]) := by
  have h0 : (0 : Fin 2 → ℝ) ≤ ![a, b] := (mem_rect.2 ⟨⟨le_rfl, ha.le⟩, le_rfl, hb.le⟩).2
  rw [measureReal_def, Real.volume_Icc_pi_toReal h0, Fin.prod_univ_two]
  simpa using mul_pos ha hb

end Rectangle

/-- The rectangle `[0, a] × [0, b]` with `a, b > 0` is a cross-section in the sense of
`CrossSection`. -/
theorem exists_rectangle_crossSection {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ S : CrossSection, S.carrier = Icc 0 ![a, b] :=
  ⟨{ carrier := Icc 0 ![a, b]
     isCompact := isCompact_Icc
     area_pos := Rectangle.area_pos ha hb
     arc := Rectangle.arc a b
     arc_finite := Rectangle.arc_finite a b
     arc_frontier := Rectangle.arc_frontier ha hb
     normal := Rectangle.normal b
     normal_measurable := Rectangle.normal_measurable b
     normal_unit := Eventually.of_forall (Rectangle.normal_unit b)
     divergence_theorem := fun _ hV =>
      (Rectangle.divergence ha hb hV).trans (Rectangle.arc_flux ha hb hV.continuous).symm }, rfl⟩

end MixingLaw
