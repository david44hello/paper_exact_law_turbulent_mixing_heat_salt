/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.Nusselt
public import MixingLaw.Proofs.RatioMatrix

@[expose] public section

/-!
# Gradient correlations, Nusselt numbers and the envelope
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

lemma sign_eq_div_abs {x : ℝ} (hx : x ≠ 0) : Real.sign x = x / |x| := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, div_neg, div_self hx]
  · rw [Real.sign_of_pos h, abs_of_pos h, div_self hx]

lemma abs_sign {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rw [sign_eq_div_abs hx, abs_div, abs_abs, div_self (abs_ne_zero.2 hx)]

/-- The envelope for `K` turned into the one for `K / κ`. -/
lemma envelope_div {a b k l : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (h : b / a ≤ l / k ∧ l / k ≤ a / b) :
    1 ≤ l / b / (k / a) ∧ l / b / (k / a) ≤ 1 / (b / a) ^ 2 := by
  have e1 : l / b / (k / a) = l / k * (a / b) := by field_simp
  have hab : 0 < a / b := div_pos ha hb
  rw [e1]
  constructor
  · calc (1 : ℝ) = b / a * (a / b) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h.1 hab.le
  · calc l / k * (a / b) ≤ a / b * (a / b) := mul_le_mul_of_nonneg_right h.2 hab.le
      _ = _ := by field_simp

namespace Flow

variable {M : ℕ} {F : Flow M}

/-- `⟨|∇cᵢ|²⟩ = Gᵢ² Kᵢ / κᵢ`. -/
lemma gradCorr_self (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    (i : Fin M) : F.gradCorr i i = F.g i 2 ^ 2 * (F.K i / F.κ i) := by
  rw [gradCorr_eq hF hS hV, kernel_diag hF.κ_pos, sq]

/-- The exact cross-dissipation identity. -/
theorem ρ_eq' (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    (hK : ∀ i, 0 < F.K i) (i j : Fin M) :
    F.ρ i j = Real.sign (F.g i 2 * F.g j 2) *
      (√(F.κ i * F.κ j) / (F.κ i + F.κ j) * (√(F.K i / F.K j) + √(F.K j / F.K i))) := by
  have hi := (hV i).2
  have hj := (hV j).2
  have s : ∀ m, √(F.gradCorr m m) = |F.g m 2| * √(F.K m / F.κ m) := fun m => by
    rw [gradCorr_self hF hS hV, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs]
  have inv : ∀ m, √(F.κ m / F.K m) = (√(F.K m / F.κ m))⁻¹ := fun m => by
    rw [← Real.sqrt_inv, inv_div]
  have pi := (Real.sqrt_pos.2 (div_pos (hK i) (hF.κ_pos i))).ne'
  have pj := (Real.sqrt_pos.2 (div_pos (hK j) (hF.κ_pos j))).ne'
  have ai := abs_ne_zero.2 hi
  have aj := abs_ne_zero.2 hj
  rw [ρ, s, s, gradCorr_eq hF hS hV, sign_eq_div_abs (mul_ne_zero hi hj),
    ratio_eq_kernel (hF.κ_pos i) (hF.κ_pos j) (hK i) (hK j), inv, inv, abs_mul]
  simp only [kernelMatrix, Matrix.of_apply]
  field_simp

theorem ρ_eq (hM : F.Mixing) (i j : Fin M) :
    F.ρ i j = Real.sign (F.g i 2 * F.g j 2) *
      (√(F.κ i * F.κ j) / (F.κ i + F.κ j) * (√(F.K i / F.K j) + √(F.K j / F.K i))) :=
  ρ_eq' hM.solves hM.stationary hM.vertical hM.K_pos i j

lemma ρ_abs (hM : F.Mixing) (i j : Fin M) : |F.ρ i j|
    = √(F.κ i * F.κ j) / (F.κ i + F.κ j) * (√(F.K i / F.K j) + √(F.K j / F.K i)) := by
  have h := mul_ne_zero (hM.vertical i).2 (hM.vertical j).2
  have := hM.solves.κ_pos i
  have := hM.solves.κ_pos j
  rw [ρ_eq hM, abs_mul, abs_sign h, one_mul, abs_of_nonneg (by positivity)]

/-- The envelope for the diffusivities. -/
theorem envelope (hM : F.Mixing) {i j : Fin M} (hij : F.κ j < F.κ i) :
    F.κ j / F.κ i ≤ F.K j / F.K i ∧ F.K j / F.K i ≤ 1 / (F.κ j / F.κ i) := by
  rw [one_div_div]
  exact kernel_envelope hM.solves.κ_pos
    (kernel_posSemidef hM.solves hM.stationary hM.vertical) hij.le (hM.K_pos i) (hM.K_pos j)

/-- The gradient-alignment floor. -/
theorem alignment_floor (hM : F.Mixing) (i j : Fin M) :
    0 < 2 * √(F.κ j / F.κ i) / (1 + F.κ j / F.κ i) ∧
    2 * √(F.κ j / F.κ i) / (1 + F.κ j / F.κ i) ≤ |F.ρ i j| ∧
    (|F.ρ i j| = 2 * √(F.κ j / F.κ i) / (1 + F.κ j / F.κ i) ↔ F.K i = F.K j) := by
  have ki := hM.solves.κ_pos i
  have kj := hM.solves.κ_pos j
  obtain ⟨h1, h2⟩ := sqrt_ratio_two_le (hM.K_pos i) (hM.K_pos j)
  have hp : 0 < √(F.κ j / F.κ i) / (1 + F.κ j / F.κ i) := by positivity
  rw [ρ_abs hM, ratio_tau ki kj, mul_div_assoc, mul_comm 2]
  refine ⟨by positivity, mul_le_mul_of_nonneg_left h1 hp.le, ?_⟩
  rw [mul_right_inj' hp.ne', h2]

/-! ### Nusselt numbers -/

/-- `Nuᵢ = 1 + Kᵢ / κᵢ` in (P) and (D). -/
theorem Nu_of_not_neumann (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    (hw : F.NoThroughFlow) (hN : ¬ F.geo.IsNeumann) (C₀ : Fin M → ℝ) (i : Fin M) :
    F.Nu C₀ i = 1 + F.K i / F.κ i := by
  have hκ := (hF.κ_pos i).ne'
  have hG := (hV i).2
  have h : F.Nu C₀ i = F.totalFlux C₀ i / (-F.κ i * F.g i 2) := by
    unfold Nu
    split
    · rename_i hg; rw [hg] at hN; exact absurd trivial hN
    · rfl
  rw [h, (totalFlux_of_not_neumann hF hS hV hw hN C₀ i).2]
  field_simp
  ring

lemma Nu_of_neumann (hN : F.geo.IsNeumann) (C₀ : Fin M → ℝ) (i : Fin M) :
    F.Nu C₀ i = F.g i 2 / F.Geff i := by
  unfold Nu
  split
  · rfl
  · rename_i h
    cases hg : F.geo with
    | box L hL => rw [hg] at hN; exact absurd hN id
    | layer plates side H hH =>
      cases plates with
      | dirichlet => rw [hg] at hN; exact absurd hN id
      | neumann => exact absurd hg (h side H hH)

/-- In (N): `Kᵢ < κᵢ`, `Nuᵢ = κᵢ / (κᵢ - Kᵢ)` and `Kᵢᵉᶠᶠ = κᵢ Kᵢ / (κᵢ - Kᵢ)`. -/
theorem neumann_relations (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    (hN : F.geo.IsNeumann) (hH : F.BoundedH2) (C₀ : Fin M → ℝ) (i : Fin M) :
    F.K i < F.κ i ∧ F.Nu C₀ i = F.κ i / (F.κ i - F.K i) ∧
    F.Keff i = F.κ i * F.K i / (F.κ i - F.K i) ∧ F.Geff i ≠ 0 := by
  have hκ := hF.κ_pos i
  have hG := (hV i).2
  have h1 := (Geff_eq hF hS hV hN i).2
  have h2 := (full_gradient_neumann hF hS hV hN hH i).2
  have h3 : 0 < F.g i 2 ^ 2 * (F.κ i - F.K i) := by
    have : F.g i 2 ^ 2 * (F.κ i - F.K i) = F.κ i * (F.g i 2 * F.Geff i) := by
      linear_combination -F.g i 2 * h1
    rw [this]; exact mul_pos hκ h2
  have h4 : 0 < F.κ i - F.K i := pos_of_mul_pos_right h3 (sq_nonneg _)
  have hE : F.Geff i ≠ 0 := fun h0 => by rw [h0, mul_zero] at h2; exact lt_irrefl _ h2
  refine ⟨by linarith, ?_, ?_, hE⟩
  · rw [Nu_of_neumann hN, div_eq_div_iff hE h4.ne']
    linear_combination -h1
  · rw [Keff, flux_eq hV, neg_neg, div_eq_div_iff hE h4.ne']
    linear_combination -F.K i * h1

/-- `Nuᵢ - 1 = Kᵢ' / κᵢ` with a matrix `(Kᵢ' + Kⱼ') / (κᵢ + κⱼ)` that is positive semidefinite, where
`K' = K` in (P) and (D), and `K' = Kᵉᶠᶠ` in (N). This is the centered Gram matrix. -/
theorem kernel_Keff (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (hV : F.Vertical)
    (hN : F.geo.IsNeumann) (hH : F.BoundedH2) : (kernelMatrix F.κ F.Keff).PosSemidef := by
  have hΩ := F.geo.region_compact
  have rel := neumann_relations hF hS hV hN hH 0
  -- the centered matrix
  have hB : (Matrix.of fun i j => F.gradCorr i j
      - (F.Geff i - F.g i 2) * (F.Geff j - F.g j 2)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · ext i j
      simp [gradCorr_comm j i, mul_comm]
    · let z : Fin M → ℝ := fun i => F.Geff i - F.g i 2
      let s : ℝ := -∑ i, v i * z i
      have lim : Tendsto (fun T => (∑ i, ∑ j, v i * v j * stAvg F.geo.region F.t₀ T fun t x =>
          dot (grad (F.c i t) x) (grad (F.c j t) x))
          + 2 * s * (∑ i, v i * stAvg F.geo.region F.t₀ T fun t x => pd 2 (F.c i t) x) + s ^ 2)
          atTop (𝓝 ((∑ i, ∑ j, v i * v j * F.gradCorr i j) + 2 * s * (∑ i, v i * z i) + s ^ 2)) :=
        ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          (gradCorr_tendsto hF hS i j).1.const_mul _).add
          ((tendsto_finsetSum _ fun i _ =>
            (dz_average_neumann hF hS hV hN i).const_mul _).const_mul _)).add_const _
      have nn := ge_of_tendsto (b := 0) lim ((eventually_gt_atTop 0).mono fun T hT => ?_)
      · have e : star v ⬝ᵥ (Matrix.of fun i j => F.gradCorr i j
            - (F.Geff i - F.g i 2) * (F.Geff j - F.g j 2)).mulVec v
            = (∑ i, ∑ j, v i * v j * F.gradCorr i j) - (∑ i, v i * z i) * ∑ j, v j * z j := by
          rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Pi.star_apply,
            star_trivial, ← Finset.sum_sub_distrib, z]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [e]
        have : (∑ i, ∑ j, v i * v j * F.gradCorr i j) + 2 * s * (∑ i, v i * z i) + s ^ 2
            = (∑ i, ∑ j, v i * v j * F.gradCorr i j) - (∑ i, v i * z i) * ∑ j, v j * z j := by
          simp only [s]; ring
        rw [← this]; exact nn
      · -- the average of a square
        have cij : ∀ i j : Fin M, Continuous (fun p : ℝ × E3 =>
            v i * v j * dot (grad (F.c i p.1) p.2) (grad (F.c j p.1) p.2)) := fun i j =>
          continuous_const.mul (hF.grad_continuous i j)
        have ci : ∀ i : Fin M, Continuous (fun p : ℝ × E3 => v i * pd 2 (F.c i p.1) p.2) :=
          fun i => continuous_const.mul (hF.pd_joint i 2).continuous
        have c1 : Continuous (fun p : ℝ × E3 =>
            ∑ i, ∑ j, v i * v j * dot (grad (F.c i p.1) p.2) (grad (F.c j p.1) p.2)) :=
          continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => cij i j
        have c2 : Continuous (fun p : ℝ × E3 => 2 * s * ∑ i, v i * pd 2 (F.c i p.1) p.2) :=
          continuous_const.mul (continuous_finsetSum _ fun i _ => ci i)
        have e2 : (stAvg F.geo.region F.t₀ T fun t x =>
              ∑ i, ∑ j, v i * v j * dot (grad (F.c i t) x) (grad (F.c j t) x))
            = ∑ i, ∑ j, v i * v j * stAvg F.geo.region F.t₀ T fun t x =>
              dot (grad (F.c i t) x) (grad (F.c j t) x) := by
          rw [stAvg_sum _ hΩ fun i => continuous_finsetSum _ fun j _ => cij i j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [stAvg_sum _ hΩ fun j => cij i j]
          exact Finset.sum_congr rfl fun j _ => stAvg_const_mul _
        have e : (∑ i, ∑ j, v i * v j * stAvg F.geo.region F.t₀ T fun t x =>
              dot (grad (F.c i t) x) (grad (F.c j t) x))
            + 2 * s * (∑ i, v i * stAvg F.geo.region F.t₀ T fun t x => pd 2 (F.c i t) x) + s ^ 2
            = stAvg F.geo.region F.t₀ T fun t x =>
              (∑ i, ∑ j, v i * v j * dot (grad (F.c i t) x) (grad (F.c j t) x))
                + 2 * s * (∑ i, v i * pd 2 (F.c i t) x) + s ^ 2 := by
          rw [stAvg_add hΩ (c1.add c2) continuous_const, stAvg_const F.geo.volume_pos hT,
            stAvg_add hΩ c1 c2, stAvg_const_mul,
            stAvg_sum (F := fun i t x => v i * pd 2 (F.c i t) x) _ hΩ ci, e2]
          simp only [stAvg_const_mul]
        rw [e]
        refine stAvg_nonneg hT.le fun t x => ?_
        have h3 : (∑ i, ∑ j, v i * v j * dot (grad (F.c i t) x) (grad (F.c j t) x))
            + 2 * s * (∑ i, v i * pd 2 (F.c i t) x) + s ^ 2
            = (∑ i, v i * grad (F.c i t) x 0) ^ 2 + (∑ i, v i * grad (F.c i t) x 1) ^ 2
              + (∑ i, v i * grad (F.c i t) x 2 + s) ^ 2 := by
          have h4 : ∑ i, ∑ j, v i * v j * dot (grad (F.c i t) x) (grad (F.c j t) x)
              = (∑ i, v i * grad (F.c i t) x 0) ^ 2 + (∑ i, v i * grad (F.c i t) x 1) ^ 2
                + (∑ i, v i * grad (F.c i t) x 2) ^ 2 := by
            simp only [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [dot, Fin.sum_univ_three]
            ring
          rw [h4]
          simp only [grad]
          ring
        rw [h3]
        positivity
  have h := hB.conjTranspose_mul_mul_same (Matrix.diagonal fun i => (F.Geff i)⁻¹)
  convert h using 1
  ext i j
  have hE := fun m => (Geff_eq hF hS hV hN m).2
  have ki := hF.κ_pos i
  have kj := hF.κ_pos j
  have hi := (rel i).2.2.2
  have hj := (rel j).2.2.2
  have gi := (hV i).2
  have gj := (hV j).2
  have keff : ∀ m, F.Keff m = F.g m 2 * F.K m / F.Geff m := fun m => by
    rw [Keff, flux_eq hV, neg_neg]
  have Ki : F.K i = F.κ i - F.κ i * F.Geff i / F.g i 2 := by
    field_simp; linear_combination hE i
  have Kj : F.K j = F.κ j - F.κ j * F.Geff j / F.g j 2 := by
    field_simp; linear_combination hE j
  have kij : F.κ i + F.κ j ≠ 0 := (add_pos ki kj).ne'
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    star_trivial, Matrix.of_apply, gradCorr_eq hF hS hV, kernelMatrix, keff, Ki, Kj]
  field_simp
  ring

/-- The unified envelope for the excess Nusselt numbers. -/
theorem Nu_envelope (hM : F.Mixing) (C₀ : Fin M → ℝ) {i j : Fin M} (hij : F.κ j < F.κ i) :
    0 < F.Nu C₀ i - 1 ∧ 1 ≤ (F.Nu C₀ j - 1) / (F.Nu C₀ i - 1) ∧
    (F.Nu C₀ j - 1) / (F.Nu C₀ i - 1) ≤ 1 / (F.κ j / F.κ i) ^ 2 := by
  have hF := hM.solves
  have ki := hF.κ_pos i
  have kj := hF.κ_pos j
  by_cases hN : F.geo.IsNeumann
  · have hH := hM.bounded_H2 hN
    have rel := neumann_relations hF hM.stationary hM.vertical hN hH C₀
    have e : ∀ m, F.Nu C₀ m - 1 = F.Keff m / F.κ m := fun m => by
      have h1 : F.κ m - F.K m ≠ 0 := (sub_pos.2 (rel m).1).ne'
      have := (hF.κ_pos m).ne'
      rw [(rel m).2.1, (rel m).2.2.1]
      field_simp
      ring
    have hp : ∀ m, 0 < F.Keff m := fun m => by
      rw [(rel m).2.2.1]
      exact div_pos (mul_pos (hF.κ_pos m) (hM.K_pos m)) (sub_pos.2 (rel m).1)
    rw [e, e]
    exact ⟨div_pos (hp i) ki, envelope_div ki kj (hp i) (kernel_envelope hF.κ_pos
      (kernel_Keff hF hM.stationary hM.vertical hN hH) hij.le (hp i) (hp j))⟩
  · have e : ∀ m, F.Nu C₀ m - 1 = F.K m / F.κ m := fun m => by
      rw [Nu_of_not_neumann hF hM.stationary hM.vertical hM.noThroughFlow hN]; ring
    rw [e, e]
    exact ⟨div_pos (hM.K_pos i) ki, envelope_div ki kj (hM.K_pos i) (kernel_envelope hF.κ_pos
      (kernel_posSemidef hF hM.stationary hM.vertical) hij.le (hM.K_pos i) (hM.K_pos j))⟩

end Flow

end MixingLaw
