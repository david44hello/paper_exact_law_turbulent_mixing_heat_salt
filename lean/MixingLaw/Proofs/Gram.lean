/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.VarianceBalance

@[expose] public section

/-!
# The Gram matrix of the gradients and the envelope for the diffusivities
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-! ### Algebra of the matrices `A` and `G̃` -/

section Algebra

variable {M : ℕ} {κ K : Fin M → ℝ}

lemma kernel_diag (hκ : ∀ i, 0 < κ i) (i : Fin M) : kernelMatrix κ K i i = K i / κ i := by
  have := (hκ i).ne'
  simp only [kernelMatrix, Matrix.of_apply]
  field_simp

lemma kernel_nonneg (hκ : ∀ i, 0 < κ i) (hA : (kernelMatrix κ K).PosSemidef) (i : Fin M) :
    0 ≤ K i := by
  have h := hA.diag_nonneg (i := i)
  rw [kernel_diag hκ] at h
  exact (div_nonneg_iff.1 h).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 (hκ i))

/-- The `2 × 2` determinant condition. -/
lemma kernel_pair (hκ : ∀ i, 0 < κ i) (hA : (kernelMatrix κ K).PosSemidef) (i j : Fin M) :
    (K i + K j) ^ 2 * (κ i * κ j) ≤ K i * K j * (κ i + κ j) ^ 2 := by
  have h := (hA.submatrix ![i, j]).det_nonneg
  have hi := hκ i
  have hj := hκ j
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, kernel_diag hκ]
    at h
  simp only [kernelMatrix, Matrix.of_apply] at h
  have h2 : K i / κ i * (K j / κ j) - (K i + K j) / (κ i + κ j) * ((K j + K i) / (κ j + κ i))
      = (K i * K j * (κ i + κ j) ^ 2 - (K i + K j) ^ 2 * (κ i * κ j))
        / (κ i * κ j * (κ i + κ j) ^ 2) := by
    rw [add_comm (K j) (K i), add_comm (κ j) (κ i)]
    field_simp
  rw [h2] at h
  have h3 : 0 < κ i * κ j * (κ i + κ j) ^ 2 := by positivity
  have h4 := (div_nonneg_iff.1 h).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 h3)
  linarith

/-- If one diffusivity vanishes, all do. -/
lemma kernel_zero (hκ : ∀ i, 0 < κ i) (hA : (kernelMatrix κ K).PosSemidef) {i : Fin M}
    (hi : K i = 0) (j : Fin M) : K j = 0 := by
  have h := kernel_pair hκ hA i j
  rw [hi, zero_add, zero_mul, zero_mul] at h
  have h1 : 0 < κ i * κ j := mul_pos (hκ i) (hκ j)
  have h2 : K j ^ 2 ≤ 0 := by
    by_contra h3
    exact absurd h (not_le.2 (mul_pos (not_le.1 h3) h1))
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))

/-- The envelope `κⱼ / κᵢ ≤ Kⱼ / Kᵢ ≤ κᵢ / κⱼ` for `κⱼ ≤ κᵢ`. -/
lemma kernel_envelope (hκ : ∀ i, 0 < κ i) (hA : (kernelMatrix κ K).PosSemidef) {i j : Fin M}
    (hij : κ j ≤ κ i) (hi : 0 < K i) (hj : 0 < K j) :
    κ j / κ i ≤ K j / K i ∧ K j / K i ≤ κ i / κ j := by
  have h := kernel_pair hκ hA i j
  have ki := hκ i
  have kj := hκ j
  have hf : (κ i * K i - κ j * K j) * (κ j * K i - κ i * K j) ≤ 0 := by nlinarith
  have h1 : κ j * K i ≤ κ i * K j := by
    by_contra hc
    rw [not_le] at hc
    have h2 : κ i * K i ≤ κ j * K j := by
      by_contra hd
      rw [not_le] at hd
      exact absurd hf (not_le.2 (mul_pos (sub_pos.2 hd) (sub_pos.2 hc)))
    have h3 : κ j * K i ≤ κ i * K i := mul_le_mul_of_nonneg_right hij hi.le
    have h4 : κ j * K j ≤ κ i * K j := mul_le_mul_of_nonneg_right hij hj.le
    linarith
  have h2 : κ j * K j ≤ κ i * K i := by
    by_contra hc
    rw [not_le] at hc
    have h3 : κ i * K j ≤ κ j * K i := by
      by_contra hd
      rw [not_le] at hd
      exact absurd hf (not_le.2 (mul_pos_of_neg_of_neg (sub_neg.2 hc) (sub_neg.2 hd)))
    have h4 : κ j * K i ≤ κ i * K i := mul_le_mul_of_nonneg_right hij hi.le
    have h5 : κ j * K j ≤ κ i * K j := mul_le_mul_of_nonneg_right hij hj.le
    linarith
  constructor
  · rw [div_le_div_iff₀ ki hi]; linarith
  · rw [div_le_div_iff₀ hi kj]; linarith

end Algebra

/-! ### The Gram matrix of a flow -/

namespace Flow

variable {M : ℕ} {F : Flow M}

lemma gradCorr_comm (i j : Fin M) : F.gradCorr i j = F.gradCorr j i := by
  unfold gradCorr
  congr 1
  funext t x
  simp only [dot]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma gradMatrix_posSemidef (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) :
    (Matrix.of fun i j => F.gradCorr i j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp [gradCorr_comm j i]
  · refine (gradCorr_psd hF hS v).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
    ring

lemma dot_vert_left (r : ℝ) (a : E3) : dot (vert r) a = r * a 2 := by
  simp [dot, vert, Fin.sum_univ_three]

lemma flux_eq (hV : F.Vertical) (i : Fin M) : F.flux i 2 = -(F.g i 2 * F.K i) := by
  have := (hV i).2
  unfold K
  field_simp

/-- `⟨∇cᵢ · ∇cⱼ⟩ = Gᵢ Gⱼ (Kᵢ + Kⱼ) / (κᵢ + κⱼ)`. -/
lemma gradCorr_eq (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    (i j : Fin M) : F.gradCorr i j = F.g i 2 * F.g j 2 * kernelMatrix F.κ F.K i j := by
  have h := (gradCorr_tendsto hF hS i j).2
  have hκ : F.κ i + F.κ j ≠ 0 := (add_pos (hF.κ_pos i) (hF.κ_pos j)).ne'
  rw [(hV i).1, (hV j).1, dot_vert_left, dot_vert_left, flux_eq hV, flux_eq hV] at h
  simp only [kernelMatrix, Matrix.of_apply]
  field_simp
  linear_combination -h

/-- `A = ((Kᵢ + Kⱼ) / (κᵢ + κⱼ))` is positive semidefinite. -/
theorem kernel_posSemidef (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical) :
    (kernelMatrix F.κ F.K).PosSemidef := by
  have h := (gradMatrix_posSemidef hF hS).conjTranspose_mul_mul_same
    (Matrix.diagonal fun i => (F.g i 2)⁻¹)
  convert h using 1
  ext i j
  have hi := (hV i).2
  have hj := (hV j).2
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.of_apply, gradCorr_eq hF hS hV, star_trivial]
  field_simp

end Flow

end MixingLaw
