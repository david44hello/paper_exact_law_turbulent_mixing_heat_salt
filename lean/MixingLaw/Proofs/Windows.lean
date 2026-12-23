/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.Gram

@[expose] public section

/-!
# Correlations of non-parallel gradients and on finite windows
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-- A positive semidefinite matrix stays so after division by the square roots of its diagonal, and
the resulting correlations are at most `1`. -/
lemma correlation_posSemidef {M : ℕ} {D : Fin M → Fin M → ℝ}
    (hD : (Matrix.of D).PosSemidef) (hp : ∀ i, 0 < D i i) :
    (Matrix.of fun i j => D i j / (√(D i i) * √(D j j))).PosSemidef ∧
    ∀ i j, |D i j / (√(D i i) * √(D j j))| ≤ 1 := by
  have h1 : (Matrix.of fun i j => D i j / (√(D i i) * √(D j j))).PosSemidef := by
    have h := hD.conjTranspose_mul_mul_same (Matrix.diagonal fun i => (√(D i i))⁻¹)
    convert h using 1
    ext i j
    simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      star_trivial, Matrix.of_apply]
    rw [div_eq_mul_inv, mul_inv]
    ring
  refine ⟨h1, fun i j => ?_⟩
  have h2 := (h1.submatrix ![i, j]).det_nonneg
  have hs : D j i = D i j := by simpa using hD.isHermitian.apply i j
  have si := (Real.sqrt_pos.2 (hp i)).ne'
  have sj := (Real.sqrt_pos.2 (hp j)).ne'
  have e : ∀ m, D m m / (√(D m m) * √(D m m)) = 1 := fun m => by
    rw [Real.mul_self_sqrt (hp m).le, div_self (hp m).ne']
  rw [Matrix.det_fin_two] at h2
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
    e, hs, mul_comm √(D j j)] at h2
  exact abs_le_one_iff_mul_self_le_one.2 (by linarith)

namespace Flow

variable {M : ℕ} {F : Flow M}


/-- The Gram matrix of the gradients on a finite window is positive semidefinite. -/
lemma windowCorr_posSemidef {T : ℝ} (hT : 0 ≤ T) {J : Set ℝ} (hF : F.SolvesOn J) :
    (Matrix.of (F.windowCorr T)).PosSemidef := by
  have hΩ := F.geo.region_compact
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, windowCorr]
    congr 1
    funext t x
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · have cij : ∀ i j : Fin M, Continuous (fun p : ℝ × E3 =>
        v i * v j * dot (grad (F.c i p.1) p.2) (grad (F.c j p.1) p.2)) := fun i j =>
      continuous_const.mul (hF.grad_continuous i j)
    have e : star v ⬝ᵥ (Matrix.of (F.windowCorr T)).mulVec v
        = stAvg F.geo.region F.t₀ T fun t x =>
          ∑ i, ∑ j, v i * v j * dot (grad (F.c i t) x) (grad (F.c j t) x) := by
      rw [stAvg_sum _ hΩ fun i => continuous_finsetSum _ fun j _ => cij i j]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Pi.star_apply,
        star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [stAvg_sum _ hΩ fun j => cij i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [stAvg_const_mul, windowCorr]
      ring
    rw [e]
    refine stAvg_nonneg hT fun t x => ?_
    have h3 : ∑ k, (∑ i, v i * grad (F.c i t) x k) ^ 2
        = ∑ i, ∑ j, v i * v j * dot (grad (F.c i t) x) (grad (F.c j t) x) := by
      simp only [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [← h3]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- A gradient that is not zero somewhere in the closure of the interior of the region during the
window has a positive mean square. -/
lemma windowCorr_pos {T : ℝ} (hT : 0 < T) {J : Set ℝ} (hF : F.SolvesOn J) (i : Fin M)
    (h : ∃ t ∈ Icc F.t₀ (F.t₀ + T), ∃ x ∈ closure (interior F.geo.region),
      grad (F.c i t) x ≠ 0) : 0 < F.windowCorr T i i := by
  have hΩ := F.geo.region_compact
  have cg := hF.grad_continuous i i
  have nn : ∀ a : E3, 0 ≤ dot a a := fun a => Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have pos : ∀ a : E3, a ≠ 0 → 0 < dot a a := fun a ha => by
    refine lt_of_le_of_ne (nn a) fun h0 => ha ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (a k)).1 h0.symm
    funext k
    exact mul_self_eq_zero.1 (this k (Finset.mem_univ k))
  obtain ⟨t₁, ht₁, x₁, hx₁, hne⟩ := h
  -- an interior point of the region where the gradient does not vanish
  have ct : Continuous fun x => dot (grad (F.c i t₁) x) (grad (F.c i t₁) x) :=
    cg.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x₂, hx₂, hx₂'⟩ := mem_closure_iff.1 hx₁ _ (isOpen_lt continuous_const ct)
    (show (0 : ℝ) < _ from pos _ hne)
  have h1 : 0 < ∫ x in F.geo.region, dot (grad (F.c i t₁) x) (grad (F.c i t₁) x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => nn _)
      (ct.continuousOn.integrableOn_compact hΩ)]
    have ho : IsOpen (interior F.geo.region ∩
        {x | (0 : ℝ) < dot (grad (F.c i t₁) x) (grad (F.c i t₁) x)}) :=
      isOpen_interior.inter (isOpen_lt continuous_const ct)
    refine lt_of_lt_of_le (ho.measure_pos volume ⟨x₂, hx₂', hx₂⟩) (measure_mono fun x hx => ?_)
    exact ⟨(show (0 : ℝ) < _ from hx.2).ne', interior_subset hx.1⟩
  have c2 : Continuous fun t => ∫ x in F.geo.region, dot (grad (F.c i t) x) (grad (F.c i t) x) :=
    continuous_parametric_integral_of_continuous
      (f := fun t x => dot (grad (F.c i t) x) (grad (F.c i t) x)) cg hΩ
  have h2 : 0 < ∫ t in F.t₀..(F.t₀ + T), ∫ x in F.geo.region,
      dot (grad (F.c i t) x) (grad (F.c i t) x) :=
    intervalIntegral.integral_pos (by linarith) c2.continuousOn
      (fun t _ => integral_nonneg fun x => nn _) ⟨t₁, ht₁, h1⟩
  exact mul_pos (inv_pos.2 (mul_pos hT F.geo.volume_pos)) h2

/-! ### Finite windows -/

section Window

variable {T : ℝ} (hT : 0 < T) (hF : F.SolvesOn (Icc F.t₀ (F.t₀ + T))) (hV : F.Vertical)
include hT hF hV

/-- `(κᵢ + κⱼ) ⟨∇cᵢ · ∇cⱼ⟩_T = Gᵢ Gⱼ (Kᵢ^(T) + Kⱼ^(T) + δᵢⱼ^(T))`. -/
lemma windowCorr_eq (i j : Fin M) : (F.κ i + F.κ j) * F.windowCorr T i j
    = F.g i 2 * F.g j 2 * (F.windowK T i + F.windowK T j + F.windowδ T i j) := by
  have h := F.balance hT hF i j
  have hi := (hV i).2
  have hj := (hV j).2
  rw [(hV i).1, (hV j).1, dot_vert_left, dot_vert_left] at h
  simp only [windowCorr, windowK, windowδ]
  field_simp
  linear_combination h

/-- `Kᵢ^(diss,T) = κᵢ ⟨|∇cᵢ|²⟩_T / Gᵢ²`. -/
lemma windowKdiss_eq (i : Fin M) :
    F.windowKdiss T i = F.κ i * F.windowCorr T i i / F.g i 2 ^ 2 := by
  have h := windowCorr_eq hT hF hV i i
  have hi := (hV i).2
  have e : (fun (t : ℝ) (x : E3) => F.c i t x ^ 2) = fun t x => F.c i t x * F.c i t x := by
    funext t x; ring
  simp only [windowKdiss, windowδ, e] at h ⊢
  field_simp at h ⊢
  linear_combination -h

/-- The finite-window correlation identity. -/
theorem windowρ_eq (hp : ∀ i, 0 < F.windowCorr T i i) (i j : Fin M) :
    F.windowρ T i j = Real.sign (F.g i 2 * F.g j 2) * (√(F.κ i * F.κ j) / (F.κ i + F.κ j))
      * ((F.windowK T i + F.windowK T j + F.windowδ T i j)
        / √(F.windowKdiss T i * F.windowKdiss T j)) := by
  have hi := (hV i).2
  have hj := (hV j).2
  have ki := hF.κ_pos i
  have kj := hF.κ_pos j
  have s : ∀ m, √(F.windowCorr T m m) = |F.g m 2| * √(F.windowKdiss T m) / √(F.κ m) := fun m => by
    have hm := (hV m).2
    have km := hF.κ_pos m
    have : F.windowCorr T m m = F.g m 2 ^ 2 * F.windowKdiss T m / F.κ m := by
      rw [windowKdiss_eq hT hF hV]; field_simp
    rw [this, Real.sqrt_div' _ km.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have pd : ∀ m, 0 < F.windowKdiss T m := fun m => by
    rw [windowKdiss_eq hT hF hV]
    have := (hV m).2
    exact div_pos (mul_pos (hF.κ_pos m) (hp m)) (by positivity)
  have e := windowCorr_eq hT hF hV i j
  have e' : F.windowCorr T i j = F.g i 2 * F.g j 2
      * (F.windowK T i + F.windowK T j + F.windowδ T i j) / (F.κ i + F.κ j) := by
    rw [eq_div_iff (add_pos ki kj).ne', ← e]; ring
  have sg : Real.sign (F.g i 2 * F.g j 2) = F.g i 2 * F.g j 2 / (|F.g i 2| * |F.g j 2|) := by
    rw [← abs_mul]
    rcases lt_or_gt_of_ne (mul_ne_zero hi hj) with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, div_neg, div_self h.ne]
    · rw [Real.sign_of_pos h, abs_of_pos h, div_self h.ne']
  have ai := abs_ne_zero.2 hi
  have aj := abs_ne_zero.2 hj
  have ri := (Real.sqrt_pos.2 (pd i)).ne'
  have rj := (Real.sqrt_pos.2 (pd j)).ne'
  have qi := (Real.sqrt_pos.2 ki).ne'
  have qj := (Real.sqrt_pos.2 kj).ne'
  rw [windowρ, s, s, e', sg, Real.sqrt_mul (pd i).le, Real.sqrt_mul ki.le]
  field_simp

end Window

/-! ### Non-parallel gradients -/

lemma len_pos {a : E3} (ha : a ≠ 0) : 0 < len a := by
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
    fun h0 => ha ?_)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (a k)).1 h0.symm
  funext k
  exact mul_self_eq_zero.1 (this k (Finset.mem_univ k))

section NonParallel

variable (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hg : ∀ i, F.g i ≠ 0)
include hF hS hg

/-- `(κᵢ + κⱼ) ⟨∇cᵢ · ∇cⱼ⟩ = 2 ‖gᵢ‖ ‖gⱼ‖ Kᵢⱼ`. -/
lemma gradCorr_cross (i j : Fin M) : F.gradCorr i j
    = 2 * (len (F.g i) * len (F.g j)) * F.Kcross i j / (F.κ i + F.κ j) := by
  have h := (gradCorr_tendsto hF hS i j).2
  have li := (len_pos (hg i)).ne'
  have lj := (len_pos (hg j)).ne'
  have hκ := (add_pos (hF.κ_pos i) (hF.κ_pos j)).ne'
  rw [Kcross]
  field_simp
  linear_combination -h

lemma gradCorr_cross_self (i : Fin M) :
    F.gradCorr i i = len (F.g i) ^ 2 * (F.Kcross i i / F.κ i) := by
  have := (hF.κ_pos i).ne'
  rw [gradCorr_cross hF hS hg]
  field_simp
  ring

/-- The correlation for non-parallel gradients. -/
theorem ρ_cross (hK : ∀ i, 0 < F.Kcross i i) (i j : Fin M) :
    F.ρ i j = 2 * √(F.κ i * F.κ j) / (F.κ i + F.κ j)
      * (F.Kcross i j / √(F.Kcross i i * F.Kcross j j)) := by
  have ki := hF.κ_pos i
  have kj := hF.κ_pos j
  have s : ∀ m, √(F.gradCorr m m) = len (F.g m) * (√(F.Kcross m m) / √(F.κ m)) := fun m => by
    rw [gradCorr_cross_self hF hS hg, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (len_pos (hg m)).le, Real.sqrt_div' _ (hF.κ_pos m).le]
  have li := (len_pos (hg i)).ne'
  have lj := (len_pos (hg j)).ne'
  have ri := (Real.sqrt_pos.2 (hK i)).ne'
  have rj := (Real.sqrt_pos.2 (hK j)).ne'
  have qi := (Real.sqrt_pos.2 ki).ne'
  have qj := (Real.sqrt_pos.2 kj).ne'
  rw [ρ, s, s, gradCorr_cross hF hS hg, Real.sqrt_mul (hK i).le, Real.sqrt_mul ki.le]
  field_simp

theorem ρ_cross_posSemidef (hK : ∀ i, 0 < F.Kcross i i) :
    (Matrix.of F.ρ).PosSemidef ∧ ∀ i j, |F.ρ i j| ≤ 1 := by
  refine correlation_posSemidef (gradMatrix_posSemidef hF hS) fun i => ?_
  rw [gradCorr_cross_self hF hS hg]
  have := len_pos (hg i)
  have := hK i
  have := hF.κ_pos i
  positivity

/-- The ceiling for the cross-gradient diffusivity. -/
theorem Kcross_ceiling (hK : ∀ i, 0 < F.Kcross i i) (i j : Fin M) :
    |F.Kcross i j| ≤ (F.κ i + F.κ j) / (2 * √(F.κ i * F.κ j)) * √(F.Kcross i i * F.Kcross j j) := by
  have h := (ρ_cross_posSemidef hF hS hg hK).2 i j
  have ki := hF.κ_pos i
  have kj := hF.κ_pos j
  have p1 : 0 < √(F.κ i * F.κ j) := Real.sqrt_pos.2 (mul_pos ki kj)
  have p2 : 0 < √(F.Kcross i i * F.Kcross j j) := Real.sqrt_pos.2 (mul_pos (hK i) (hK j))
  have p3 : 0 < 2 * √(F.κ i * F.κ j) / (F.κ i + F.κ j) := by positivity
  rw [ρ_cross hF hS hg hK, abs_mul, abs_of_pos p3, abs_div, abs_of_pos p2, ← mul_div_assoc,
    div_le_one p2] at h
  calc |F.Kcross i j| = (F.κ i + F.κ j) / (2 * √(F.κ i * F.κ j))
        * (2 * √(F.κ i * F.κ j) / (F.κ i + F.κ j) * |F.Kcross i j|) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end NonParallel

end Flow

end MixingLaw
