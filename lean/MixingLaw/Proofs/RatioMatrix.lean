/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.Gram

@[expose] public section

/-!
# Algebra of the diffusivity-ratio matrix `G̃`
-/

open Set Filter Topology

namespace MixingLaw

variable {M : ℕ} {κ K : Fin M → ℝ}

lemma ratio_eq_kernel {a b k l : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hl : 0 < l) :
    √(a * b) / (a + b) * (√(k / l) + √(l / k)) = (√(a / k) * √(b / l)) * ((k + l) / (a + b)) := by
  obtain ⟨p, hp, rfl⟩ : ∃ p > 0, p ^ 2 = a := ⟨√a, Real.sqrt_pos.2 ha, Real.sq_sqrt ha.le⟩
  obtain ⟨q, hq, rfl⟩ : ∃ p > 0, p ^ 2 = b := ⟨√b, Real.sqrt_pos.2 hb, Real.sq_sqrt hb.le⟩
  obtain ⟨r, hr, rfl⟩ : ∃ p > 0, p ^ 2 = k := ⟨√k, Real.sqrt_pos.2 hk, Real.sq_sqrt hk.le⟩
  obtain ⟨s, hs, rfl⟩ : ∃ p > 0, p ^ 2 = l := ⟨√l, Real.sqrt_pos.2 hl, Real.sq_sqrt hl.le⟩
  have e : ∀ x y : ℝ, 0 < x → 0 < y → √(x ^ 2 / y ^ 2) = x / y := fun x y hx hy => by
    rw [← div_pow, Real.sqrt_sq (div_pos hx hy).le]
  have e' : √(p ^ 2 * q ^ 2) = p * q := by rw [← mul_pow, Real.sqrt_sq (mul_pos hp hq).le]
  rw [e r s hr hs, e s r hs hr, e p r hp hr, e q s hq hs, e']
  field_simp

/-- `G̃ᵢⱼ = √(κᵢ/Kᵢ) √(κⱼ/Kⱼ) Aᵢⱼ`, also on the diagonal. -/
lemma ratioMatrix_eq (hκ : ∀ i, 0 < κ i) (hK : ∀ i, 0 < K i) (i j : Fin M) :
    ratioMatrix κ K i j = √(κ i / K i) * √(κ j / K j) * kernelMatrix κ K i j := by
  by_cases h : i = j
  · subst h
    rw [kernel_diag hκ, Real.mul_self_sqrt (div_pos (hκ i) (hK i)).le]
    have := (hκ i).ne'
    have := (hK i).ne'
    simp only [ratioMatrix, Matrix.of_apply, ite_true]
    field_simp
  · simp only [ratioMatrix, Matrix.of_apply, ite_eq_right h, kernelMatrix]
    exact ratio_eq_kernel (hκ i) (hκ j) (hK i) (hK j)

/-- `G̃` is congruent to `A`. -/
lemma ratioMatrix_congr (hκ : ∀ i, 0 < κ i) (hK : ∀ i, 0 < K i) :
    ratioMatrix κ K = (Matrix.diagonal fun i => √(κ i / K i)).conjTranspose * kernelMatrix κ K
      * Matrix.diagonal fun i => √(κ i / K i) := by
  ext i j
  rw [ratioMatrix_eq hκ hK]
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, star_trivial]
  ring

lemma ratio_posSemidef (hκ : ∀ i, 0 < κ i) (hK : ∀ i, 0 < K i)
    (hA : (kernelMatrix κ K).PosSemidef) : (ratioMatrix κ K).PosSemidef := by
  rw [ratioMatrix_congr hκ hK]
  exact hA.conjTranspose_mul_mul_same _

lemma kernel_of_ratio (hκ : ∀ i, 0 < κ i) (hK : ∀ i, 0 < K i)
    (hG : (ratioMatrix κ K).PosSemidef) : (kernelMatrix κ K).PosSemidef := by
  have h := hG.conjTranspose_mul_mul_same (Matrix.diagonal fun i => (√(κ i / K i))⁻¹)
  convert h using 1
  ext i j
  have hi := (Real.sqrt_pos.2 (div_pos (hκ i) (hK i))).ne'
  have hj := (Real.sqrt_pos.2 (div_pos (hκ j) (hK j))).ne'
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    star_trivial, ratioMatrix_eq hκ hK]
  field_simp

lemma ratioMatrix_self (i : Fin M) : ratioMatrix κ K i i = 1 := by simp [ratioMatrix]

lemma ratioMatrix_comm (i j : Fin M) : ratioMatrix κ K i j = ratioMatrix κ K j i := by
  simp only [ratioMatrix, Matrix.of_apply, eq_comm (a := i), mul_comm (κ i), add_comm (κ i),
    add_comm (√(K i / K j))]

lemma ratioMatrix_pos (hκ : ∀ i, 0 < κ i) (hK : ∀ i, 0 < K i) (i j : Fin M) :
    0 < ratioMatrix κ K i j := by
  rw [ratioMatrix_eq hκ hK]
  have := hκ i
  have := hκ j
  have := hK i
  have := hK j
  simp only [kernelMatrix, Matrix.of_apply]
  positivity

/-- `G̃ᵢⱼ² = κᵢ κⱼ (Kᵢ + Kⱼ)² / (Kᵢ Kⱼ (κᵢ + κⱼ)²)`. -/
lemma ratioMatrix_sq (hκ : ∀ i, 0 < κ i) (hK : ∀ i, 0 < K i) (i j : Fin M) :
    ratioMatrix κ K i j ^ 2
      = κ i * κ j * (K i + K j) ^ 2 / (K i * K j * (κ i + κ j) ^ 2) := by
  have h1 := Real.sq_sqrt (div_pos (hκ i) (hK i)).le
  have h2 := Real.sq_sqrt (div_pos (hκ j) (hK j)).le
  rw [ratioMatrix_eq hκ hK, mul_pow, mul_pow, h1, h2]
  simp only [kernelMatrix, Matrix.of_apply]
  field_simp

/-- The entry in terms of `τ = κⱼ / κᵢ`. -/
lemma ratio_tau {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(a * b) / (a + b) = √(b / a) / (1 + b / a) := by
  have h1 : √(a * b) = a * √(b / a) := by
    rw [show a * b = a ^ 2 * (b / a) from by field_simp, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq ha.le]
  rw [h1]
  field_simp

lemma sqrt_ratio_two_le {k l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    2 ≤ √(k / l) + √(l / k) ∧ (√(k / l) + √(l / k) = 2 ↔ k = l) := by
  have hx : 0 < √(k / l) := Real.sqrt_pos.2 (div_pos hk hl)
  have h1 : √(l / k) = (√(k / l))⁻¹ := by rw [← Real.sqrt_inv, inv_div]
  have h2 : √(k / l) + (√(k / l))⁻¹ - 2 = (√(k / l) - 1) ^ 2 / √(k / l) := by
    field_simp; ring
  rw [h1]
  constructor
  · have : 0 ≤ (√(k / l) - 1) ^ 2 / √(k / l) := by positivity
    linarith
  · constructor
    · intro h
      have h3 : (√(k / l) - 1) ^ 2 / √(k / l) = 0 := by rw [← h2, h, sub_self]
      have h4 : √(k / l) = 1 := by
        have := (div_eq_zero_iff.1 h3).resolve_right hx.ne'
        linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
      rw [Real.sqrt_eq_one] at h4
      exact (div_eq_one_iff_eq hl.ne').1 h4
    · rintro rfl
      rw [div_self hk.ne', Real.sqrt_one, inv_one]
      norm_num

/-! ### Three scalars -/

section Three

variable {κ K : Fin 3 → ℝ}

lemma ratio_det_three (κ K : Fin 3 → ℝ) : (ratioMatrix κ K).det
    = 1 + 2 * ratioMatrix κ K 0 1 * ratioMatrix κ K 1 2 * ratioMatrix κ K 0 2
      - ratioMatrix κ K 0 1 ^ 2 - ratioMatrix κ K 1 2 ^ 2 - ratioMatrix κ K 0 2 ^ 2 := by
  rw [Matrix.det_fin_three, ratioMatrix_self, ratioMatrix_self, ratioMatrix_self,
    ratioMatrix_comm 1 0, ratioMatrix_comm 2 0, ratioMatrix_comm 2 1]
  ring

/-- A symmetric `3 × 3` matrix with unit diagonal is positive semidefinite exactly when its entries
are at most `1` in absolute value and its determinant is not negative. -/
lemma posSemidef_three_iff (κ K : Fin 3 → ℝ) : (ratioMatrix κ K).PosSemidef ↔
    (∀ i j, |ratioMatrix κ K i j| ≤ 1) ∧ 0 ≤ (ratioMatrix κ K).det := by
  constructor
  · intro h
    refine ⟨fun i j => ?_, h.det_nonneg⟩
    have h1 := (h.submatrix ![i, j]).det_nonneg
    rw [Matrix.det_fin_two] at h1
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ratioMatrix_self, ratioMatrix_comm j i] at h1
    exact abs_le_one_iff_mul_self_le_one.2 (by linarith)
  · rintro ⟨h1, h2⟩
    rw [ratio_det_three] at h2
    have b1 := abs_le_one_iff_mul_self_le_one.1 (h1 0 1)
    set a := ratioMatrix κ K 0 1 with ha
    set b := ratioMatrix κ K 1 2 with hb
    set c := ratioMatrix κ K 0 2 with hc
    have b2 : c * c ≤ 1 := abs_le_one_iff_mul_self_le_one.1 (h1 0 2)
    have b3 : b * b ≤ 1 := abs_le_one_iff_mul_self_le_one.1 (h1 1 2)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · ext i j
      simp [ratioMatrix_comm j i]
    · have e : star v ⬝ᵥ (ratioMatrix κ K).mulVec v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
          + 2 * a * v 0 * v 1 + 2 * b * v 1 * v 2 + 2 * c * v 0 * v 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ratioMatrix_self,
          ratioMatrix_comm 1 0, ratioMatrix_comm 2 0, ratioMatrix_comm 2 1, Pi.star_apply,
          star_trivial, ← ha, ← hb, ← hc]
        ring
      rw [e]
      rcases eq_or_lt_of_le b1 with h3 | h3
      · -- `a = ±1`: then `c = a b`
        have h4 : c = a * b := by
          have h5 : (c - a * b) ^ 2 ≤ 0 := by nlinarith
          have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
          linarith
        have h6 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 2 * a * v 0 * v 1 + 2 * b * v 1 * v 2
            + 2 * c * v 0 * v 2 = (v 0 + a * v 1 + a * b * v 2) ^ 2 + (1 - b * b) * v 2 ^ 2
              + (1 - a * a) * (v 1 ^ 2 + 2 * b * v 1 * v 2 + b * b * v 2 ^ 2) := by
          rw [h4]; ring
        rw [h6, h3]
        nlinarith [sq_nonneg (v 0 + a * v 1 + a * b * v 2), sq_nonneg (v 2),
          mul_nonneg (sub_nonneg.2 b3) (sq_nonneg (v 2))]
      · have h7 : 0 < 1 - a * a := by linarith
        have h8 : (1 - a * a) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 2 * a * v 0 * v 1
            + 2 * b * v 1 * v 2 + 2 * c * v 0 * v 2)
            = (1 - a * a) * (v 0 + a * v 1 + c * v 2) ^ 2
              + ((1 - a * a) * v 1 + (b - a * c) * v 2) ^ 2
              + (1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) * v 2 ^ 2 := by ring
        have h9 : 0 ≤ (1 - a * a) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 2 * a * v 0 * v 1
            + 2 * b * v 1 * v 2 + 2 * c * v 0 * v 2) := by
          rw [h8]; positivity
        exact nonneg_of_mul_nonneg_right h9 h7

/-- The product of the three entries, without square roots. -/
lemma ratio_prod (hκ : ∀ i, 0 < κ i) (hK : ∀ i, 0 < K i) :
    ratioMatrix κ K 0 1 * ratioMatrix κ K 1 2 * ratioMatrix κ K 0 2
      = κ 0 * κ 1 * κ 2 * ((K 0 + K 1) * (K 1 + K 2) * (K 0 + K 2))
        / (K 0 * K 1 * K 2 * ((κ 0 + κ 1) * (κ 1 + κ 2) * (κ 0 + κ 2))) := by
  have h0 := Real.mul_self_sqrt (div_pos (hκ 0) (hK 0)).le
  have h1 := Real.mul_self_sqrt (div_pos (hκ 1) (hK 1)).le
  have h2 := Real.mul_self_sqrt (div_pos (hκ 2) (hK 2)).le
  have p0 := hκ 0
  have p1 := hκ 1
  have p2 := hκ 2
  have q0 := hK 0
  have q1 := hK 1
  have q2 := hK 2
  rw [ratioMatrix_eq hκ hK, ratioMatrix_eq hκ hK, ratioMatrix_eq hκ hK]
  calc _ = (√(κ 0 / K 0) * √(κ 0 / K 0)) * (√(κ 1 / K 1) * √(κ 1 / K 1))
        * (√(κ 2 / K 2) * √(κ 2 / K 2)) * (kernelMatrix κ K 0 1 * kernelMatrix κ K 1 2
        * kernelMatrix κ K 0 2) := by ring
    _ = _ := by
      rw [h0, h1, h2]
      simp only [kernelMatrix, Matrix.of_apply]
      field_simp

/-- The factorization of the determinant for `κ = (1, 1/10, 1/100)` and `K = (1, x, y)`. -/
lemma ratio_det_factor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, x, y]).det
      = -(81 * (101 * x - 10 * y - 10) * (10 * x * y + 10 * x - 101 * y))
        / (1234321 * x * y) := by
  have hκ : ∀ i, 0 < (![1, 1 / 10, 1 / 100] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have hK : ∀ i, 0 < (![1, x, y] : Fin 3 → ℝ) i := fun i => by
    fin_cases i
    · exact one_pos
    · exact hx
    · exact hy
  have hp := ratio_prod hκ hK
  rw [ratio_det_three, mul_assoc 2, mul_assoc 2, hp, ratioMatrix_sq hκ hK, ratioMatrix_sq hκ hK,
    ratioMatrix_sq hκ hK]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-- `(K₁, K₂, K₃) = (1, 10, 1)` satisfies the pairwise bounds with equality for the pairs (1,2) and
(2,3), and has the determinant `-6561/10201`. -/
lemma ratio_det_forbidden :
    (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 10, 1]).det = -6561 / 10201 := by
  rw [ratio_det_factor (by norm_num) one_pos]
  norm_num

/-- A saturated pair locks the entries with every third index. -/
lemma ratio_locking {M : ℕ} {κ K : Fin M → ℝ} (h : (ratioMatrix κ K).PosSemidef) {i j : Fin M}
    (hij : ratioMatrix κ K i j = 1) (k : Fin M) : ratioMatrix κ K i k = ratioMatrix κ K j k := by
  have h1 := (h.submatrix ![i, j, k]).det_nonneg
  rw [Matrix.det_fin_three] at h1
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ratioMatrix_self, ratioMatrix_comm j i, ratioMatrix_comm k i, ratioMatrix_comm k j, hij] at h1
  have h2 : (ratioMatrix κ K i k - ratioMatrix κ K j k) ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))

end Three

end MixingLaw
