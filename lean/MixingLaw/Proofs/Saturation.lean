/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Examples.ShearFlow
public import MixingLaw.Proofs.Envelope

@[expose] public section

/-!
# Saturation of the bounds by the oscillating shear, and the region for three scalars
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-! ### The function `ω ↦ Kⱼ(ω) / Kᵢ(ω)` -/

section Ratio

variable {a b : ℝ}

/-- `r(ω) = (b/a) (ω² + a²) / (ω² + b²)` for `0 < b < a`. -/
noncomputable def shearRatio (a b ω : ℝ) : ℝ := b / a * ((ω ^ 2 + a ^ 2) / (ω ^ 2 + b ^ 2))

lemma shearRatio_zero (ha : 0 < a) (hb : 0 < b) : shearRatio a b 0 = 1 / (b / a) := by
  rw [shearRatio]; field_simp; ring

lemma shearRatio_gt (hb : 0 < b) (hab : b < a) (ω : ℝ) : b / a < shearRatio a b ω := by
  have ha := hb.trans hab
  have h1 : 1 < (ω ^ 2 + a ^ 2) / (ω ^ 2 + b ^ 2) := by
    rw [one_lt_div (by positivity)]
    have : b ^ 2 < a ^ 2 := by nlinarith
    linarith
  calc b / a = b / a * 1 := (mul_one _).symm
    _ < _ := mul_lt_mul_of_pos_left h1 (by positivity)

lemma shearRatio_le (hb : 0 < b) (hab : b < a) (ω : ℝ) : shearRatio a b ω ≤ 1 / (b / a) := by
  have ha := hb.trans hab
  rw [shearRatio, one_div_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) hb]
  have : b ^ 2 ≤ a ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 this) (sq_nonneg ω)]

lemma shearRatio_tendsto (hb : 0 < b) (hab : b < a) :
    Tendsto (shearRatio a b) atTop (𝓝[>] (b / a)) := by
  have ha := hb.trans hab
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun ω => shearRatio_gt hb hab ω⟩
  have h1 : Tendsto (fun ω : ℝ => ω ^ 2 + b ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun ω : ℝ => b / a * (1 + (a ^ 2 - b ^ 2) * (ω ^ 2 + b ^ 2)⁻¹)) atTop
      (𝓝 (b / a * (1 + (a ^ 2 - b ^ 2) * 0))) :=
    (((tendsto_inv_atTop_zero.comp h1).const_mul _).const_add _).const_mul _
  rw [mul_zero, add_zero, mul_one] at h2
  refine h2.congr fun ω => ?_
  have : ω ^ 2 + b ^ 2 ≠ 0 := by positivity
  rw [shearRatio]
  field_simp
  ring

/-- The ratio takes exactly the values in `(b/a, a/b]`. -/
lemma shearRatio_image (hb : 0 < b) (hab : b < a) :
    shearRatio a b '' Ici 0 = Ioc (b / a) (1 / (b / a)) := by
  have ha := hb.trans hab
  ext y
  constructor
  · rintro ⟨ω, -, rfl⟩
    exact ⟨shearRatio_gt hb hab ω, shearRatio_le hb hab ω⟩
  · rintro ⟨h1, h2⟩
    rw [one_div_div, le_div_iff₀ hb] at h2
    rw [div_lt_iff₀ ha] at h1
    have h3 : 0 < y * a - b := by linarith
    have h3' : y * a - b ≠ 0 := h3.ne'
    have h4 : 0 ≤ (b * a ^ 2 - y * a * b ^ 2) / (y * a - b) := by
      refine div_nonneg ?_ h3.le
      have : b * a ^ 2 - y * a * b ^ 2 = a * b * (a - y * b) := by ring
      rw [this]
      exact mul_nonneg (mul_pos ha hb).le (by linarith)
    refine ⟨√((b * a ^ 2 - y * a * b ^ 2) / (y * a - b)), Real.sqrt_nonneg _, ?_⟩
    rw [shearRatio, Real.sq_sqrt h4]
    have h5 : (b * a ^ 2 - y * a * b ^ 2) / (y * a - b) + b ^ 2 ≠ 0 := by positivity
    have h6 : (b * a ^ 2 - y * a * b ^ 2) / (y * a - b) + a ^ 2
        = y * a * (a ^ 2 - b ^ 2) / (y * a - b) := by
      rw [div_add' _ _ _ h3']; congr 1; ring
    have h7 : (b * a ^ 2 - y * a * b ^ 2) / (y * a - b) + b ^ 2
        = b * (a ^ 2 - b ^ 2) / (y * a - b) := by
      rw [div_add' _ _ _ h3']; congr 1; ring
    have h8 : a ^ 2 - b ^ 2 ≠ 0 := by nlinarith
    rw [h6, h7, div_div_div_cancel_right₀ h3']
    field_simp

end Ratio

/-! ### The shear flow -/

section Shear

variable {M : ℕ} {L : E3} {hL : ∀ k, 0 < L k} {t₀ W k : ℝ} {κ G : Fin M → ℝ} {n : ℤ}

lemma shear_k_ne (hL : ∀ k, 0 < L k) (hn : n ≠ 0) (hk : k = 2 * Real.pi * n / L 0) : k ≠ 0 := by
  rw [hk]
  have := (hL 0).ne'
  have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  positivity

lemma shear_K_ratio (hn : n ≠ 0) (hk : k = 2 * Real.pi * n / L 0) (hW : W ≠ 0)
    (hκ : ∀ i, 0 < κ i) (hG : ∀ i, G i ≠ 0) (i j : Fin M) (ω : ℝ) :
    (shearFlow L hL t₀ W k ω κ G).K j / (shearFlow L hL t₀ W k ω κ G).K i
      = shearRatio (κ i * k ^ 2) (κ j * k ^ 2) ω := by
  have hk0 := shear_k_ne hL hn hk
  have h := (shearFlow_mixing (hL := hL) (t₀ := t₀) (ω := ω) hn hk hW hκ hG).2
  have ki := hκ i
  have kj := hκ j
  have p : 0 < (if ω = 0 then W ^ 2 / 2 else W ^ 2 / 4) := by split_ifs <;> positivity
  have ni : 0 < ω ^ 2 + (κ i * k ^ 2) ^ 2 := by positivity
  have nj : 0 < ω ^ 2 + (κ j * k ^ 2) ^ 2 := by positivity
  rw [h i, h j, shearRatio]
  generalize (if ω = 0 then W ^ 2 / 2 else W ^ 2 / 4) = c at p
  field_simp

/-- The matrix `A` of the shear flow is a sum of two matrices of rank one. -/
lemma shear_kernel (hn : n ≠ 0) (hk : k = 2 * Real.pi * n / L 0) (hW : W ≠ 0)
    (hκ : ∀ i, 0 < κ i) (hG : ∀ i, G i ≠ 0) (ω : ℝ) :
    ∃ p q r s : Fin M → ℝ, kernelMatrix κ (shearFlow L hL t₀ W k ω κ G).K
      = Matrix.vecMulVec p q + Matrix.vecMulVec r s := by
  have hk0 := shear_k_ne hL hn hk
  have h := (shearFlow_mixing (hL := hL) (t₀ := t₀) (ω := ω) hn hk hW hκ hG).2
  let N : Fin M → ℝ := fun i => ω ^ 2 + (κ i * k ^ 2) ^ 2
  let c : ℝ := if ω = 0 then W ^ 2 / 2 else W ^ 2 / 4
  refine ⟨fun i => c * k ^ 2 * ω ^ 2 / N i, fun j => 1 / N j,
    fun i => c * k ^ 2 * (κ i * k ^ 2) / N i, fun j => κ j * k ^ 2 / N j, ?_⟩
  ext i j
  have ki := hκ i
  have kj := hκ j
  have ni : 0 < ω ^ 2 + (κ i * k ^ 2) ^ 2 := by positivity
  have nj : 0 < ω ^ 2 + (κ j * k ^ 2) ^ 2 := by positivity
  simp only [kernelMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply, h, N]
  change (c * _ + c * _) / _ = _
  field_simp
  ring

/-- `G̃` has rank at most two along the shear family, so its determinant vanishes for three or more
scalars. -/
theorem shear_rank (hn : n ≠ 0) (hk : k = 2 * Real.pi * n / L 0) (hW : W ≠ 0)
    (hκ : ∀ i, 0 < κ i) (hG : ∀ i, G i ≠ 0) (ω : ℝ) :
    (ratioMatrix κ (shearFlow L hL t₀ W k ω κ G).K).rank ≤ 2 ∧
    (3 ≤ M → (ratioMatrix κ (shearFlow L hL t₀ W k ω κ G).K).det = 0) := by
  have hM := (shearFlow_mixing (hL := hL) (t₀ := t₀) (ω := ω) hn hk hW hκ hG).1
  obtain ⟨p, q, r, s, h⟩ := shear_kernel (hL := hL) (t₀ := t₀) hn hk hW hκ hG ω
  have h1 : (ratioMatrix κ (shearFlow L hL t₀ W k ω κ G).K).rank ≤ 2 := by
    rw [ratioMatrix_congr hκ hM.K_pos]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    rw [h]
    have e : Matrix.vecMulVec p q + Matrix.vecMulVec r s
        = (Matrix.of fun (i : Fin M) (m : Fin 2) => ![p i, r i] m)
          * Matrix.of fun (m : Fin 2) (j : Fin M) => ![q j, s j] m := by
      ext i j
      simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
    simp
  refine ⟨h1, fun h3 => ?_⟩
  by_contra hd
  have h4 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
  rw [Fintype.card_fin] at h4
  omega

end Shear

/-! ### Three scalars -/

/-- The pairwise condition `G̃ᵢⱼ ≤ 1` is the envelope for `Kⱼ / Kᵢ`. -/
lemma ratio_le_one_iff {M : ℕ} {κ K : Fin M → ℝ} (hκ : ∀ i, 0 < κ i) (hK : ∀ i, 0 < K i)
    {i j : Fin M} (hij : κ j ≤ κ i) : |ratioMatrix κ K i j| ≤ 1 ↔
      κ j / κ i ≤ K j / K i ∧ K j / K i ≤ 1 / (κ j / κ i) := by
  have ki := hκ i
  have kj := hκ j
  have pi := hK i
  have pj := hK j
  have h0 : |ratioMatrix κ K i j| ≤ 1 ↔
      κ i * κ j * (K i + K j) ^ 2 ≤ K i * K j * (κ i + κ j) ^ 2 := by
    rw [← sq_le_one_iff_abs_le_one, ratioMatrix_sq hκ hK, div_le_one (by positivity)]
  rw [h0, one_div_div]
  constructor
  · intro h
    have hf : (κ i * K i - κ j * K j) * (κ j * K i - κ i * K j) ≤ 0 := by nlinarith
    have h1 : κ j * K i ≤ κ i * K j := by
      by_contra hc
      rw [not_le] at hc
      have h2 : κ i * K i ≤ κ j * K j := by
        by_contra hd
        rw [not_le] at hd
        exact absurd hf (not_le.2 (mul_pos (sub_pos.2 hd) (sub_pos.2 hc)))
      nlinarith
    have h2 : κ j * K j ≤ κ i * K i := by
      by_contra hc
      rw [not_le] at hc
      have h3 : κ i * K j ≤ κ j * K i := by
        by_contra hd
        rw [not_le] at hd
        exact absurd hf (not_le.2 (mul_pos_of_neg_of_neg (sub_neg.2 hc) (sub_neg.2 hd)))
      nlinarith
    constructor
    · rw [div_le_div_iff₀ ki pi]; linarith
    · rw [div_le_div_iff₀ pi kj]; linarith
  · rintro ⟨h1, h2⟩
    rw [div_le_div_iff₀ ki pi] at h1
    rw [div_le_div_iff₀ pi kj] at h2
    have h3 : 0 ≤ (κ i * K i - κ j * K j) * (κ i * K j - κ j * K i) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- `G̃` depends only on the ratios of the diffusivities. -/
lemma ratioMatrix_scale {M : ℕ} {κ K : Fin M → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ratioMatrix (fun i => r * κ i) (fun i => s * K i) = ratioMatrix κ K := by
  ext i j
  simp only [ratioMatrix, Matrix.of_apply]
  have e1 : √(r * κ i * (r * κ j)) = r * √(κ i * κ j) := by
    rw [show r * κ i * (r * κ j) = r ^ 2 * (κ i * κ j) by ring, Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq hr.le]
  rw [e1, mul_div_mul_left _ _ hs.ne', mul_div_mul_left _ _ hs.ne', ← mul_add,
    mul_div_mul_left _ _ hr.ne']

/-- The point `K = (1, 1, 9.1)` at `κ = (1, 0.1, 0.01)` lies on the singular boundary and is
feasible. -/
lemma complementary_point : (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 1, 91 / 10]).PosSemidef ∧
    (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 1, 91 / 10]).det = 0 := by
  have hκ : ∀ i, 0 < (![1, 1 / 10, 1 / 100] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have hK : ∀ i, 0 < (![1, 1, 91 / 10] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have hd : (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 1, 91 / 10]).det = 0 := by
    rw [ratio_det_factor one_pos (by norm_num)]; norm_num
  refine ⟨(posSemidef_three_iff _ _).2 ⟨?_, hd.ge⟩, hd⟩
  have h : ∀ i j : Fin 3, ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 1, 91 / 10] i j ^ 2 ≤ 1 := by
    intro i j
    rw [ratioMatrix_sq hκ hK]
    fin_cases i <;> fin_cases j <;> norm_num
  exact fun i j => sq_le_one_iff_abs_le_one _ |>.1 (h i j)

/-- The point `(x, y) = (11, 110.1)` lies on the zero locus of the determinant but violates a
pairwise bound: `1 - G̃₁₂² = -109/1331`. -/
lemma outside_point : (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 11, 1101 / 10]).det = 0 ∧
    1 - ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 11, 1101 / 10] 0 1 ^ 2 = -109 / 1331 ∧
    ¬ (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 11, 1101 / 10]).PosSemidef := by
  have hκ : ∀ i, 0 < (![1, 1 / 10, 1 / 100] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have hK : ∀ i, 0 < (![1, 11, 1101 / 10] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have h2 : 1 - ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 11, 1101 / 10] 0 1 ^ 2 = -109 / 1331 := by
    rw [ratioMatrix_sq hκ hK]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨?_, h2, fun h => ?_⟩
  · rw [ratio_det_factor (by norm_num) (by norm_num)]; norm_num
  · have h3 := ((posSemidef_three_iff _ _).1 h).1 0 1
    have h4 := (sq_le_one_iff_abs_le_one _).2 h3
    linarith

end MixingLaw
