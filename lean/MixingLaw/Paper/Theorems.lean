/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.DoubleDiffusive
public import MixingLaw.Proofs.Saturation
public import MixingLaw.Proofs.Windows

@[expose] public section

/-!
# The statements of the paper

Lemmas 1 and 2, the energy budget and Theorems 1 to 7, for flows in the geometries (P), (D) and (N).
Besides the equations, the boundary conditions and statistical stationarity, the hypotheses are the
printed ones: mean gradients that are vertical and not zero (in Theorem 6 not zero, in any
directions), `Kᵢ > 0` in Theorems 1 and 2, `Kᵢᵢ > 0` in Theorem 6, no net through-flow in (P), the
`H²` bound in (N), and in Theorem 7 `∇cᵢ` not identically zero on the window. The energy budget and
Theorems 3 and 4 are about unforced flows with zero net Poynting flux and bounded kinetic and
magnetic energy. Theorems 3 and 4, and Theorem 5 where it speaks of salt fingering, have the printed
signs of the mean gradients, a density ratio above 1 and `ε_tot > 0`. Theorem 7 needs no
stationarity. No balance, budget or sign that the paper derives is assumed.
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-! ## Section 2: exact balances -/

/-- **Lemma 1**, cross-variance balance on a finite window. -/
theorem cross_variance_balance {M : ℕ} (F : Flow M) {T : ℝ} (hT : 0 < T)
    (hF : F.SolvesOn (Icc F.t₀ (F.t₀ + T))) (i j : Fin M) :
    drift F.geo.region F.t₀ T (fun t x => F.c i t x * F.c j t x)
      + dot (F.g i) (fun k => stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c j t x)
      + dot (F.g j) (fun k => stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c i t x)
      = -(F.κ i + F.κ j) *
        stAvg F.geo.region F.t₀ T fun t x => dot (grad (F.c i t) x) (grad (F.c j t) x) :=
  F.balance hT hF i j

/-- **Lemma 1**, variance balance on a finite window. -/
theorem variance_balance {M : ℕ} (F : Flow M) {T : ℝ} (hT : 0 < T)
    (hF : F.SolvesOn (Icc F.t₀ (F.t₀ + T))) (i : Fin M) :
    1 / 2 * drift F.geo.region F.t₀ T (fun t x => F.c i t x ^ 2)
      + dot (F.g i) (fun k => stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c i t x)
      = -F.κ i *
        stAvg F.geo.region F.t₀ T fun t x => dot (grad (F.c i t) x) (grad (F.c i t) x) := by
  have h := F.balance hT hF i i
  have e : (fun (t : ℝ) (x : E3) => F.c i t x ^ 2) = fun t x => F.c i t x * F.c i t x := by
    funext t x; ring
  rw [e]
  linear_combination h / 2

/-- **Lemma 1**, stationary balances. The averages of `∇cᵢ · ∇cⱼ` converge, and
`-gᵢ · ⟨u cⱼ⟩ - gⱼ · ⟨u cᵢ⟩ = (κᵢ + κⱼ) ⟨∇cᵢ · ∇cⱼ⟩`, in particular
`-gᵢ · ⟨u cᵢ⟩ = κᵢ ⟨|∇cᵢ|²⟩`. -/
theorem stationary_balance {M : ℕ} (F : Flow M) (hF : F.SolvesOn (Ici F.t₀))
    (hS : F.Stationary) (i j : Fin M) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (F.c i t) x) (grad (F.c j t) x)) atTop (𝓝 (F.gradCorr i j)) ∧
    -dot (F.g i) (F.flux j) - dot (F.g j) (F.flux i) = (F.κ i + F.κ j) * F.gradCorr i j ∧
    -dot (F.g i) (F.flux i) = F.κ i * F.gradCorr i i := by
  obtain ⟨h1, h2⟩ := Flow.gradCorr_tendsto hF hS i j
  exact ⟨h1, h2, by linear_combination (Flow.gradCorr_tendsto hF hS i i).2 / 2⟩

/-- **Lemma 2 (i)**, geometries (P) with zero net through-flow and (D), for vertical nonzero mean
gradients. The averages of the total flux converge, and
`Kᵢ = κᵢ (Nuᵢ - 1) = κᵢ ⟨|∇cᵢ|²⟩ / Gᵢ² ≥ 0`, `Nuᵢ ≥ 1`. -/
theorem nusselt_periodic_dirichlet {M : ℕ} (F : Flow M) (hF : F.SolvesOn (Ici F.t₀))
    (hS : F.Stationary) (hV : F.Vertical) (hw : F.NoThroughFlow) (hN : ¬ F.geo.IsNeumann)
    (C₀ : Fin M → ℝ) (i : Fin M) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x) atTop
      (𝓝 (F.totalFlux C₀ i)) ∧
    F.K i = F.κ i * (F.Nu C₀ i - 1) ∧ F.K i = F.κ i * F.gradCorr i i / F.g i 2 ^ 2 ∧
    0 ≤ F.K i ∧ 1 ≤ F.Nu C₀ i := by
  have hκ := hF.κ_pos i
  have hG := (hV i).2
  have h1 := Flow.Nu_of_not_neumann hF hS hV hw hN C₀ i
  have h2 := kernel_nonneg hF.κ_pos (Flow.kernel_posSemidef hF hS hV) i
  refine ⟨(Flow.totalFlux_of_not_neumann hF hS hV hw hN C₀ i).1, ?_, ?_, h2, ?_⟩
  · rw [h1]; field_simp; ring
  · rw [Flow.gradCorr_self hF hS hV]; field_simp
  · rw [h1]
    have : 0 ≤ F.K i / F.κ i := div_nonneg h2 hκ.le
    linarith

/-- **Lemma 2 (ii)**, geometry (N) with uniform `H²` bounds, for vertical nonzero mean gradients.
The averages of the total flux converge to the fixed boundary flux `-κᵢ Gᵢ`, the realized mean
gradient exists, the gradient energy of the full scalar is positive, and all printed relations
between `Kᵢᴺ`, `Kᵢᵉᶠᶠ` and `Nuᵢᴺ` hold. -/
theorem nusselt_neumann {M : ℕ} (F : Flow M) (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary)
    (hV : F.Vertical) (hN : F.geo.IsNeumann) (hH : F.BoundedH2) (C₀ : Fin M → ℝ) (i : Fin M) :
    (Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      F.u t x 2 * F.full C₀ i t x - F.κ i * pd 2 (F.full C₀ i t) x) atTop
      (𝓝 (F.totalFlux C₀ i)) ∧ F.totalFlux C₀ i = -(F.κ i * F.g i 2)) ∧
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in F.t₀..(F.t₀ + T), F.geo.plateGradient (F.full 0 i t)) atTop
      (𝓝 (F.Geff i)) ∧
    F.Nu C₀ i = F.g i 2 / F.Geff i ∧
    F.K i = F.κ i * (1 - (F.Nu C₀ i)⁻¹) ∧ F.K i = F.κ i * F.gradCorr i i / F.g i 2 ^ 2 ∧
    F.Keff i = F.Nu C₀ i * F.K i ∧ F.Keff i = F.κ i * (F.Nu C₀ i - 1) ∧
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (F.full 0 i t) x) (grad (F.full 0 i t) x)) atTop (𝓝 (F.g i 2 * F.Geff i)) ∧
    F.g i 2 * F.Geff i = F.g i 2 ^ 2 / F.Nu C₀ i ∧ 0 < F.g i 2 * F.Geff i ∧
    1 ≤ F.Nu C₀ i ∧ 0 ≤ F.K i ∧ F.K i < F.κ i := by
  have hκ := hF.κ_pos i
  have hG := (hV i).2
  obtain ⟨h1, h2, h3, h4⟩ := Flow.neumann_relations hF hS hV hN hH C₀ i
  obtain ⟨g1, g2⟩ := Flow.full_gradient_neumann hF hS hV hN hH i
  have hK := kernel_nonneg hF.κ_pos (Flow.kernel_posSemidef hF hS hV) i
  have hd : 0 < F.κ i - F.K i := by linarith
  have hd' := hd.ne'
  have hNu := Flow.Nu_of_neumann hN C₀ i
  refine ⟨Flow.totalFlux_of_neumann hF hS hV hN C₀ i, (Flow.Geff_eq hF hS hV hN i).1, hNu,
    ?_, ?_, ?_, ?_, g1, ?_, g2, ?_, hK, h1⟩
  · rw [h2]; field_simp; ring
  · rw [Flow.gradCorr_self hF hS hV]; field_simp
  · rw [h2, h3]; ring
  · rw [h2, h3]; field_simp; ring
  · rw [hNu]; field_simp
  · rw [h2, le_div_iff₀ hd]; linarith

/-! ## Section 3: the envelope and the Gram elliptope -/

/-- **Theorem 1 (i)**, the exact cross-dissipation identity. -/
theorem cross_dissipation_identity {M : ℕ} (F : Flow M) (hF : F.Mixing) (i j : Fin M) :
    F.ρ i j = Real.sign (F.g i 2 * F.g j 2) *
      (√(F.κ i * F.κ j) / (F.κ i + F.κ j) * (√(F.K i / F.K j) + √(F.K j / F.K i))) :=
  Flow.ρ_eq hF i j

/-- **Theorem 1 (ii)**, the universal envelope. For equal molecular diffusivities it collapses to
`Kⱼ = Kᵢ`. -/
theorem diffusivity_envelope {M : ℕ} (F : Flow M) (hF : F.Mixing) (i j : Fin M) :
    (F.κ j < F.κ i → F.κ j / F.κ i ≤ F.K j / F.K i ∧ F.K j / F.K i ≤ 1 / (F.κ j / F.κ i)) ∧
    (F.κ j = F.κ i → F.K j = F.K i) := by
  refine ⟨Flow.envelope hF, fun h => ?_⟩
  have h1 := kernel_envelope hF.solves.κ_pos
    (Flow.kernel_posSemidef hF.solves hF.stationary hF.vertical) h.le (hF.K_pos i) (hF.K_pos j)
  rw [h, div_self (hF.solves.κ_pos i).ne'] at h1
  exact (div_eq_one_iff_eq (hF.K_pos i).ne').1 (le_antisymm h1.2 h1.1)

/-- **Theorem 1 (iii)**, the envelope for the excess Nusselt numbers and their monotonicity, in all
three geometries. -/
theorem nusselt_envelope {M : ℕ} (F : Flow M) (hF : F.Mixing) (C₀ : Fin M → ℝ) {i j : Fin M}
    (hij : F.κ j < F.κ i) :
    1 ≤ (F.Nu C₀ j - 1) / (F.Nu C₀ i - 1) ∧
    (F.Nu C₀ j - 1) / (F.Nu C₀ i - 1) ≤ 1 / (F.κ j / F.κ i) ^ 2 ∧ F.Nu C₀ i ≤ F.Nu C₀ j := by
  obtain ⟨h0, h1, h2⟩ := Flow.Nu_envelope hF C₀ hij
  refine ⟨h1, h2, ?_⟩
  rw [one_le_div h0] at h1
  linarith

/-- **Theorem 1 (iii)** in (N): the envelope for the uncentered flux ratio, the envelope for the
realized-gradient diffusivities, and the full matrix `G̃(Kᵉᶠᶠ) ⪰ 0`. -/
theorem neumann_envelope {M : ℕ} (F : Flow M) (hF : F.Mixing) (hN : F.geo.IsNeumann)
    (C₀ : Fin M → ℝ) :
    (∀ i j, F.κ j < F.κ i →
      1 ≤ (1 - (F.Nu C₀ j)⁻¹) / (1 - (F.Nu C₀ i)⁻¹) ∧
      (1 - (F.Nu C₀ j)⁻¹) / (1 - (F.Nu C₀ i)⁻¹) ≤ 1 / (F.κ j / F.κ i) ^ 2 ∧
      F.κ j / F.κ i ≤ F.Keff j / F.Keff i ∧ F.Keff j / F.Keff i ≤ 1 / (F.κ j / F.κ i)) ∧
    (ratioMatrix F.κ F.Keff).PosSemidef := by
  have hs := hF.solves
  have hH := hF.bounded_H2 hN
  have rel := Flow.neumann_relations hs hF.stationary hF.vertical hN hH C₀
  have hA := Flow.kernel_Keff hs hF.stationary hF.vertical hN hH
  have hp : ∀ m, 0 < F.Keff m := fun m => by
    rw [(rel m).2.2.1]
    exact div_pos (mul_pos (hs.κ_pos m) (hF.K_pos m)) (sub_pos.2 (rel m).1)
  have e : ∀ m, 1 - (F.Nu C₀ m)⁻¹ = F.K m / F.κ m := fun m => by
    have := (hs.κ_pos m).ne'
    rw [(rel m).2.1, inv_div]; field_simp; ring
  refine ⟨fun i j hij => ?_, ratio_posSemidef hs.κ_pos hp hA⟩
  have h1 := envelope_div (hs.κ_pos i) (hs.κ_pos j) (hF.K_pos i)
    (kernel_envelope hs.κ_pos (Flow.kernel_posSemidef hs hF.stationary hF.vertical) hij.le
      (hF.K_pos i) (hF.K_pos j))
  have h2 := kernel_envelope hs.κ_pos hA hij.le (hp i) (hp j)
  rw [e, e, one_div_div]
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- **Theorem 1 (iv)**, the gradient-alignment floor, with equality exactly for `Kᵢ = Kⱼ`, and its
value `20/101` for `τ = 1/100`. -/
theorem gradient_alignment_floor {M : ℕ} (F : Flow M) (hF : F.Mixing) (i j : Fin M) :
    0 < 2 * √(F.κ j / F.κ i) / (1 + F.κ j / F.κ i) ∧
    2 * √(F.κ j / F.κ i) / (1 + F.κ j / F.κ i) ≤ |F.ρ i j| ∧
    (|F.ρ i j| = 2 * √(F.κ j / F.κ i) / (1 + F.κ j / F.κ i) ↔ F.K i = F.K j) ∧
    (F.κ j / F.κ i = 1 / 100 → 20 / 101 ≤ |F.ρ i j|) := by
  obtain ⟨h1, h2, h3⟩ := Flow.alignment_floor hF i j
  refine ⟨h1, h2, h3, fun h => ?_⟩
  rw [h, show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
  norm_num at h2 ⊢
  exact h2

/-- **Theorem 1 (v)**, the oscillating shear, for `W ≠ 0`, `Gᵢ ≠ 0` and `k` a nonzero integer
multiple of `2π / L₁`. It satisfies all hypotheses, solves the forced Navier-Stokes equations, has
the printed diffusivities, attains the upper endpoint for `ω = 0`, approaches the lower one for `ω →
∞`, sweeps the interval `(τ, 1/τ]`, and attains Reynolds analogy and the floor of (iv) at `ω = k²
√(κᵢ κⱼ)`. -/
theorem shear_saturation {M : ℕ} {L : E3} {hL : ∀ k, 0 < L k} {t₀ W k : ℝ} {κ G : Fin M → ℝ}
    {n : ℤ} (hn : n ≠ 0) (hk : k = 2 * Real.pi * n / L 0) (hW : W ≠ 0) (hκ : ∀ i, 0 < κ i)
    (hG : ∀ i, G i ≠ 0) :
    (∀ ω, (shearFlow L hL t₀ W k ω κ G).Mixing) ∧
    (∀ ω ν t x, let F := shearFlow L hL t₀ W k ω κ G
      let f : E3 → E3 := fun y =>
        vert (W * (-ω * Real.sin (ω * t) + ν * k ^ 2 * Real.cos (ω * t)) * Real.cos (k * y 0))
      (∀ i, dot (F.u t x) (grad (fun y => F.u t y i) x) = 0) ∧
      (∀ i, dot (F.u t x) (grad (F.c i t) x) = 0) ∧ dvg f x = 0 ∧
      ∀ i, deriv (fun s => F.u s x i) t + dot (F.u t x) (grad (fun y => F.u t y i) x)
        = ν * lap (fun y => F.u t y i) x + f x i) ∧
    (∀ ω i, (shearFlow L hL t₀ W k ω κ G).K i = (if ω = 0 then W ^ 2 / 2 else W ^ 2 / 4)
      * (κ i * k ^ 2 / (ω ^ 2 + (κ i * k ^ 2) ^ 2))) ∧
    ∀ i j, κ j < κ i →
      (shearFlow L hL t₀ W k 0 κ G).K j / (shearFlow L hL t₀ W k 0 κ G).K i = 1 / (κ j / κ i) ∧
      Tendsto (fun ω => (shearFlow L hL t₀ W k ω κ G).K j / (shearFlow L hL t₀ W k ω κ G).K i) atTop
        (𝓝[>] (κ j / κ i)) ∧
      (fun ω => (shearFlow L hL t₀ W k ω κ G).K j / (shearFlow L hL t₀ W k ω κ G).K i) '' Ici 0
        = Ioc (κ j / κ i) (1 / (κ j / κ i)) ∧
      (shearFlow L hL t₀ W k (k ^ 2 * √(κ i * κ j)) κ G).K i
        = (shearFlow L hL t₀ W k (k ^ 2 * √(κ i * κ j)) κ G).K j ∧
      |(shearFlow L hL t₀ W k (k ^ 2 * √(κ i * κ j)) κ G).ρ i j|
        = 2 * √(κ j / κ i) / (1 + κ j / κ i) := by
  have hk0 := shear_k_ne hL hn hk
  have hm := fun ω => shearFlow_mixing (hL := hL) (t₀ := t₀) (ω := ω) hn hk hW hκ hG
  refine ⟨fun ω => (hm ω).1, fun ω ν t x => shearFlow_navierStokes ν t x, fun ω => (hm ω).2,
    fun i j hij => ?_⟩
  have ki := hκ i
  have kj := hκ j
  have k2 : 0 < k ^ 2 := by positivity
  have hb : 0 < κ j * k ^ 2 := mul_pos kj k2
  have hab : κ j * k ^ 2 < κ i * k ^ 2 := mul_lt_mul_of_pos_right hij k2
  have hr : κ j * k ^ 2 / (κ i * k ^ 2) = κ j / κ i := mul_div_mul_right _ _ k2.ne'
  have r := shear_K_ratio (hL := hL) (t₀ := t₀) hn hk hW hκ hG i j
  have hs : (shearFlow L hL t₀ W k (k ^ 2 * √(κ i * κ j)) κ G).K i
      = (shearFlow L hL t₀ W k (k ^ 2 * √(κ i * κ j)) κ G).K j := by
    have h1 := r (k ^ 2 * √(κ i * κ j))
    have h2 : shearRatio (κ i * k ^ 2) (κ j * k ^ 2) (k ^ 2 * √(κ i * κ j)) = 1 := by
      rw [shearRatio, mul_pow, Real.sq_sqrt (mul_pos ki kj).le]
      field_simp
      ring
    rw [h2] at h1
    exact ((div_eq_one_iff_eq ((hm _).1.K_pos i).ne').1 h1).symm
  refine ⟨?_, ?_, ?_, hs, ?_⟩
  · rw [r, shearRatio_zero (hb.trans hab) hb, hr]
  · simp only [r]; rw [← hr]; exact shearRatio_tendsto hb hab
  · simp only [r]; rw [← hr]; exact shearRatio_image hb hab
  · exact (gradient_alignment_floor _ (hm _).1 i j).2.2.1.2 hs

/-- **Theorem 2 (i)**. `G̃ ⪰ 0` and `A ⪰ 0`, where `Aᵢⱼ = ⟨(∇cᵢ/Gᵢ) · (∇cⱼ/Gⱼ)⟩`. -/
theorem gram_elliptope {M : ℕ} (F : Flow M) (hF : F.Mixing) :
    (ratioMatrix F.κ F.K).PosSemidef ∧ (kernelMatrix F.κ F.K).PosSemidef ∧
    ∀ i j, Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (fun k => grad (F.c i t) x k / F.g i 2) (fun k => grad (F.c j t) x k / F.g j 2)) atTop
      (𝓝 (kernelMatrix F.κ F.K i j)) := by
  have hA := Flow.kernel_posSemidef hF.solves hF.stationary hF.vertical
  refine ⟨ratio_posSemidef hF.solves.κ_pos hF.K_pos hA, hA, fun i j => ?_⟩
  have hi := (hF.vertical i).2
  have hj := (hF.vertical j).2
  have h := (Flow.gradCorr_tendsto hF.solves hF.stationary i j).1.const_mul
    ((F.g i 2)⁻¹ * (F.g j 2)⁻¹)
  rw [Flow.gradCorr_eq hF.solves hF.stationary hF.vertical] at h
  refine Tendsto.congr (fun T => ?_) (h.trans (le_of_eq ?_))
  · rw [← stAvg_const_mul]
    congr 1
    funext t x
    simp only [dot, Fin.sum_univ_three]
    ring
  · congr 1; field_simp

/-- **Theorem 2 (ii)**, the feasible region for `κ₁ > κ₂ > κ₃ > 0` and `Kᵢ > 0`: `G̃ ⪰ 0` holds
exactly when all pairs satisfy the envelope and `det G̃ = 1 + 2 G̃₁₂ G̃₂₃ G̃₁₃ - G̃₁₂² - G̃₂₃² -
G̃₁₃² ≥ 0`. For `κ = (1, 1/10, 1/100)` and `K = (1, x, y)` with `x, y > 0` the determinant factors
as printed. -/
theorem three_scalar_region {κ K : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i) (hK : ∀ i, 0 < K i)
    (h01 : κ 1 < κ 0) (h12 : κ 2 < κ 1) :
    ((ratioMatrix κ K).PosSemidef ↔
      (∀ i j, κ j < κ i → κ j / κ i ≤ K j / K i ∧ K j / K i ≤ 1 / (κ j / κ i)) ∧
      0 ≤ 1 + 2 * ratioMatrix κ K 0 1 * ratioMatrix κ K 1 2 * ratioMatrix κ K 0 2
        - ratioMatrix κ K 0 1 ^ 2 - ratioMatrix κ K 1 2 ^ 2 - ratioMatrix κ K 0 2 ^ 2) ∧
    (ratioMatrix κ K).det
      = 1 + 2 * ratioMatrix κ K 0 1 * ratioMatrix κ K 1 2 * ratioMatrix κ K 0 2
        - ratioMatrix κ K 0 1 ^ 2 - ratioMatrix κ K 1 2 ^ 2 - ratioMatrix κ K 0 2 ^ 2 ∧
    ∀ x y : ℝ, 0 < x → 0 < y → (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, x, y]).det
      = -(81 * (101 * x - 10 * y - 10) * (10 * x * y + 10 * x - 101 * y))
        / (1234321 * x * y) := by
  refine ⟨?_, ratio_det_three κ K, fun x y hx hy => ratio_det_factor hx hy⟩
  rw [posSemidef_three_iff, ratio_det_three]
  refine and_congr_left fun _ => ⟨fun h i j hij => (ratio_le_one_iff hκ hK hij.le).1 (h i j),
    fun h i j => ?_⟩
  rcases lt_trichotomy (κ j) (κ i) with h1 | h1 | h1
  · exact (ratio_le_one_iff hκ hK h1.le).2 (h i j h1)
  · have : i = j := by
      by_contra hne
      fin_cases i <;> fin_cases j <;> simp at hne h1 <;> linarith
    rw [this, ratioMatrix_self, abs_one]
  · rw [ratioMatrix_comm]
    exact (ratio_le_one_iff hκ hK h1.le).2 (h j i h1)

/-- **Theorem 2 (ii)**, the forbidden triple for `κ = (1, 1/10, 1/100)`. `(K₁, K₂, K₃) = (1, 10, 1)`
satisfies all pairwise bounds and has `det G̃ = -6561/10201 < 0`. No flow as in Theorem 1 whose `κᵢ`
are in the ratio `1 : 1/10 : 1/100` has `Kᵢ` in the ratio `1 : 10 : 1`. The point `(11, 110.1)` of
the zero locus violates a pairwise bound. -/
theorem forbidden_triple :
    (let κ : Fin 3 → ℝ := ![1, 1 / 10, 1 / 100]
      let K : Fin 3 → ℝ := ![1, 10, 1]
      ∀ i j, κ j < κ i → κ j / κ i ≤ K j / K i ∧ K j / K i ≤ 1 / (κ j / κ i)) ∧
    (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 10, 1]).det = -6561 / 10201 ∧
    (∀ F : Flow 3, F.Mixing → ∀ r > 0, ∀ s > 0, F.κ = (fun i => r * ![1, 1 / 10, 1 / 100] i) →
      F.K ≠ fun i => s * ![1, 10, 1] i) ∧
    ((ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 11, 1101 / 10]).det = 0 ∧
      1 - ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 11, 1101 / 10] 0 1 ^ 2 = -109 / 1331 ∧
      ¬ (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 11, 1101 / 10]).PosSemidef) := by
  have hκ : ∀ i, 0 < (![1, 1 / 10, 1 / 100] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have hK : ∀ i, 0 < (![1, 10, 1] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  refine ⟨fun i j => ?_, ratio_det_forbidden, fun F hF r hr s hs h1 h2 => ?_, outside_point⟩
  · intro hij
    fin_cases i <;> fin_cases j <;>
      first | (norm_num; done) | exact absurd hij (by norm_num)
  · have h3 := (gram_elliptope F hF).1.det_nonneg
    rw [h1, h2, ratioMatrix_scale hr hs, ratio_det_forbidden] at h3
    norm_num at h3

/-- **Theorem 2 (ii)**, last sentence, for `κ₁ = κ₂ > κ₃`. Every flow as in Theorem 1 has `K₁ = K₂`.
Then the first two rows of `G̃` coincide, `det G̃ = 0`, and `G̃ ⪰ 0` holds exactly when the pair
`(1, 3)` satisfies the envelope: the third-order condition adds nothing. -/
theorem coincident_diffusivities :
    (∀ F : Flow 3, F.Mixing → F.κ 0 = F.κ 1 → F.K 0 = F.K 1) ∧
    ∀ κ K : Fin 3 → ℝ, (∀ i, 0 < κ i) → (∀ i, 0 < K i) → κ 0 = κ 1 → K 0 = K 1 → κ 2 < κ 0 →
      ratioMatrix κ K 0 = ratioMatrix κ K 1 ∧ (ratioMatrix κ K).det = 0 ∧
      ((ratioMatrix κ K).PosSemidef ↔
        κ 2 / κ 0 ≤ K 2 / K 0 ∧ K 2 / K 0 ≤ 1 / (κ 2 / κ 0)) := by
  refine ⟨fun F hF h => (diffusivity_envelope F hF 1 0).2 h, fun κ K hκ hK h h1 h20 => ?_⟩
  have h2 : ratioMatrix κ K 0 1 = 1 := by
    have h3 := ratioMatrix_sq hκ hK 0 1
    have k1 := hκ 1
    have p1 := hK 1
    rw [h, h1] at h3
    have h5 : κ 1 * κ 1 * (K 1 + K 1) ^ 2 / (K 1 * K 1 * (κ 1 + κ 1) ^ 2) = 1 := by
      field_simp
    rw [h5] at h3
    exact (pow_eq_one_iff_of_nonneg (ratioMatrix_pos hκ hK 0 1).le two_ne_zero).1 h3
  have h3 : ratioMatrix κ K 0 2 = ratioMatrix κ K 1 2 := by
    rw [ratioMatrix_eq hκ hK, ratioMatrix_eq hκ hK]
    simp only [kernelMatrix, Matrix.of_apply, h, h1]
  have hr : ratioMatrix κ K 0 = ratioMatrix κ K 1 := by
    funext j
    fin_cases j
    · exact (ratioMatrix_self 0).trans (h2.symm.trans (ratioMatrix_comm 0 1))
    · exact h2.trans (ratioMatrix_self 1).symm
    · exact h3
  have hd : (ratioMatrix κ K).det = 0 := by
    rw [ratio_det_three, h2, h3]
    ring
  refine ⟨hr, hd, ?_⟩
  rw [← ratio_le_one_iff hκ hK h20.le, posSemidef_three_iff, hd]
  refine ⟨fun h4 => h4.1 0 2, fun h4 => ⟨fun i j => ?_, le_rfl⟩⟩
  have e1 : |ratioMatrix κ K 1 2| ≤ 1 := h3 ▸ h4
  have e2 : |ratioMatrix κ K 0 1| ≤ 1 := by rw [h2, abs_one]
  fin_cases i <;> fin_cases j <;>
    first
      | exact (congrArg abs (ratioMatrix_self _)).trans_le abs_one.le
      | exact h4
      | exact e1
      | exact e2
      | exact (congrArg abs (ratioMatrix_comm _ _)).trans_le h4
      | exact (congrArg abs (ratioMatrix_comm _ _)).trans_le e1
      | exact (congrArg abs (ratioMatrix_comm _ _)).trans_le e2

/-- **Theorem 2 (iii)**, rigid locking: for a saturated pair the principal minor with a further
index is `-(G̃ᵢₖ - G̃ⱼₖ)²`, so the two entries are equal. -/
theorem principal_minor_locking {M : ℕ} (F : Flow M) (hF : F.Mixing) {i j : Fin M}
    (hij : ratioMatrix F.κ F.K i j = 1) (k : Fin M) :
    ((ratioMatrix F.κ F.K).submatrix ![i, j, k] ![i, j, k]).det
      = -(ratioMatrix F.κ F.K i k - ratioMatrix F.κ F.K j k) ^ 2 ∧
    ratioMatrix F.κ F.K i k = ratioMatrix F.κ F.K j k := by
  refine ⟨?_, ratio_locking (gram_elliptope F hF).1 hij k⟩
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ratioMatrix_self, ratioMatrix_comm j i, ratioMatrix_comm k i, ratioMatrix_comm k j, hij]
  ring

/-- **Theorem 2 (iv)**, the shear family of Theorem 1 (v) stays on the singular boundary:
`rank G̃ ≤ 2`, so `det G̃ = 0` for three or more scalars. For `κ = (1, 1/10, 1/100)` it lies on the
hyperbola of the factorization. At the point `K = (1, 1, 9.1)` the matrix is positive semidefinite
with `det = 0` too. -/
theorem shear_singular_boundary {L : E3} {hL : ∀ k, 0 < L k} {t₀ W k : ℝ} {n : ℤ} (hn : n ≠ 0)
    (hk : k = 2 * Real.pi * n / L 0) (hW : W ≠ 0) :
    (∀ (M : ℕ) (κ G : Fin M → ℝ), (∀ i, 0 < κ i) → (∀ i, G i ≠ 0) → ∀ ω,
      (ratioMatrix κ (shearFlow L hL t₀ W k ω κ G).K).PosSemidef ∧
      (ratioMatrix κ (shearFlow L hL t₀ W k ω κ G).K).rank ≤ 2 ∧
      (3 ≤ M → (ratioMatrix κ (shearFlow L hL t₀ W k ω κ G).K).det = 0)) ∧
    (∀ G : Fin 3 → ℝ, (∀ i, G i ≠ 0) → ∀ ω,
      let K := (shearFlow L hL t₀ W k ω ![1, 1 / 10, 1 / 100] G).K
      10 * (K 1 / K 0) * (K 2 / K 0) + 10 * (K 1 / K 0) - 101 * (K 2 / K 0) = 0) ∧
    (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 1, 91 / 10]).PosSemidef ∧
    (ratioMatrix ![1, 1 / 10, 1 / 100] ![1, 1, 91 / 10]).det = 0 := by
  refine ⟨fun M κ G hκ hG ω => ⟨(gram_elliptope _ (shearFlow_mixing (hL := hL) (t₀ := t₀) (ω := ω)
      hn hk hW hκ hG).1).1, shear_rank hn hk hW hκ hG ω⟩, fun G hG ω => ?_, complementary_point⟩
  have hκ : ∀ i, 0 < (![1, 1 / 10, 1 / 100] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have hk0 := shear_k_ne hL hn hk
  intro K
  have r1 : K 1 / K 0 = _ := shear_K_ratio (hL := hL) (t₀ := t₀) hn hk hW hκ hG 0 1 ω
  have r2 : K 2 / K 0 = _ := shear_K_ratio (hL := hL) (t₀ := t₀) hn hk hW hκ hG 0 2 ω
  rw [r1, r2]
  simp only [shearRatio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have k2 : 0 < k ^ 2 := by positivity
  have n1 : ω ^ 2 + (1 / 10 * k ^ 2) ^ 2 ≠ 0 := by positivity
  have n2 : ω ^ 2 + (1 / 100 * k ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ## Section 4: double-diffusive convection -/

/-- **The energy budget** before Theorem 3, for `G_T, G_S ≠ 0`, unforced flow, zero net Poynting
flux and bounded kinetic and magnetic energy. The averages of the dissipation converge to `ε_tot`,
those of `w b` converge, and `ε_tot = ⟨w b⟩ = g (α ⟨w θ⟩ - β ⟨w s⟩) = g (β G_S K_S - α G_T K_T)`. -/
theorem energy_budget (D : DoubleDiffusion) (h : D.Solves) (hS : D.Stationary) (hT : D.GT ≠ 0)
    (hG : D.GS ≠ 0) :
    Tendsto (fun T => stAvg D.geo.region D.t₀ T fun t x => 2 * D.ν * strainSq (D.u t) x
        + D.η / (D.ρ₀ * D.μ₀) * dot (curl (D.B t) x) (curl (D.B t) x)) atTop (𝓝 D.εtot) ∧
    Tendsto (fun T => stAvg D.geo.region D.t₀ T fun t x => D.u t x 2 * D.b t x) atTop
      (𝓝 (longAvg D.geo.region D.t₀ fun t x => D.u t x 2 * D.b t x)) ∧
    D.εtot = longAvg D.geo.region D.t₀ (fun t x => D.u t x 2 * D.b t x) ∧
    D.εtot = D.gr * (D.α * longAvg D.geo.region D.t₀ (fun t x => D.u t x 2 * D.θ t x)
      - D.β * longAvg D.geo.region D.t₀ (fun t x => D.u t x 2 * D.s t x)) ∧
    D.εtot = D.gr * (D.β * D.GS * D.KS - D.α * D.GT * D.KT) := by
  have h1 := D.work_tendsto h hS
  have h2 : longAvg D.geo.region D.t₀ (fun t x => D.u t x 2 * D.b t x) = _ := h1.limUnder_eq
  exact ⟨(D.energy_budget h hS).1, h2 ▸ h1, (D.energy_budget h hS).2.trans h2.symm,
    (D.energy_budget h hS).2, DoubleDiffusion.budget_K h hS hT hG⟩

/-- **Theorem 3 (i)**, salt fingering: the bounds in all three geometries. -/
theorem salt_fingering_bounds (D : DoubleDiffusion) (h : D.SaltFingering) :
    0 < D.KT ∧ 0 < D.KS ∧ D.KS ≠ D.KT ∧ D.Rρ < D.KS / D.KT ∧ D.KS / D.KT ≤ 1 / D.τ ∧
    D.τ * D.Rρ ≤ D.γSF ∧ D.γSF < 1 ∧
    √D.τ / (1 + D.τ) * (√D.Rρ + 1 / √D.Rρ) < D.flow.ρ 0 1 ∧
    2 * √D.τ / (1 + D.τ) < √D.τ / (1 + D.τ) * (√D.Rρ + 1 / √D.Rρ) ∧ D.Rρ < 1 / D.τ := by
  obtain ⟨pT, pS, h1, h2⟩ := h.core
  have hτ := DoubleDiffusion.τ_pos h.solves
  obtain ⟨s1, s2⟩ := sqrt_add_inv_lt h.Rρ_gt h1
  have p : 0 < √D.τ / (1 + D.τ) := by positivity
  refine ⟨pT, pS, fun he => ?_, h1, h2, h.γ_bounds.1, h.γ_bounds.2, ?_, ?_, h.Rρ_lt⟩
  · rw [he, div_self pT.ne'] at h1; linarith [h.Rρ_gt]
  · rw [DoubleDiffusion.ρ_heat_salt h.solves h.stationary (mul_pos h.GT_pos h.GS_pos) ⟨pT, pS⟩]
    exact mul_lt_mul_of_pos_left s2 p
  · rw [mul_div_assoc, mul_comm]; exact mul_lt_mul_of_pos_left s1 p

/-- **Theorem 3 (i)**, the total flux ratio, and no unforced stationary state with zero net Poynting
flux, `G_T, G_S > 0` and `ε_tot > 0` for `R_ρ ≥ 1/τ`. The printed bound holds without a condition on
the through-flow. That `R_ρ (K_T + κ_T) / (K_S + κ_S)` is the ratio of the total fluxes uses Lemma 2
(i), and with it the zero net through-flow in (P). -/
theorem salt_fingering_total (D : DoubleDiffusion) :
    (D.SaltFingering → D.τ * D.Rρ < D.Rρ * ((D.KT + D.κT) / (D.KS + D.κS)) ∧ ∀ C₀,
      (¬ D.geo.IsNeumann → D.flow.NoThroughFlow →
        D.γSFtot C₀ = D.Rρ * ((D.KT + D.κT) / (D.KS + D.κS))) ∧
      (D.geo.IsNeumann → D.γSFtot C₀ = D.Rρ / D.τ)) ∧
    (D.Solves → D.Stationary → 0 < D.GT → 0 < D.GS → 1 / D.τ ≤ D.Rρ → ¬ 0 < D.εtot) :=
  ⟨fun h => ⟨h.total_bound, fun C₀ => ⟨fun hN hw => (h.total hN hw C₀).1,
    fun hN => h.total_neumann hN C₀⟩⟩, DoubleDiffusion.salt_cutoff⟩

/-- **Theorem 3 (ii)**, semiconvection: the bounds in all three geometries, and the comparison of
`τ R₀` with `√τ`. -/
theorem semiconvection_bounds (D : DoubleDiffusion) (h : D.Semiconvection) :
    0 < D.KT ∧ 0 < D.KS ∧ D.KS ≠ D.KT ∧ D.τ ≤ D.KS / D.KT ∧ D.KS / D.KT < 1 / D.R₀ ∧
    D.τ * D.R₀ ≤ D.γODDC ∧ D.γODDC < 1 ∧
    √D.τ / (1 + D.τ) * (√D.R₀ + 1 / √D.R₀) < D.flow.ρ 0 1 ∧
    2 * √D.τ / (1 + D.τ) < √D.τ / (1 + D.τ) * (√D.R₀ + 1 / √D.R₀) ∧ D.R₀ < 1 / D.τ ∧
    (√D.τ < D.τ * D.R₀ ↔ 1 / √D.τ < D.R₀) ∧ (D.τ * D.R₀ < √D.τ ↔ D.R₀ < 1 / √D.τ) := by
  obtain ⟨pT, pS, h1, h2⟩ := h.core
  have hτ := DoubleDiffusion.τ_pos h.solves
  have hR : 0 < D.R₀ := one_pos.trans h.R₀_gt
  have h3 : D.R₀ < D.KT / D.KS := by
    rw [div_lt_div_iff₀ pT hR] at h2
    rw [lt_div_iff₀ pS]; linarith
  obtain ⟨s1, s2⟩ := sqrt_add_inv_lt h.R₀_gt h3
  have p : 0 < √D.τ / (1 + D.τ) := by positivity
  have q : 0 < √D.τ := Real.sqrt_pos.2 hτ
  have e0 : D.τ * D.R₀ = √D.τ * (√D.τ * D.R₀) := by
    rw [← mul_assoc, Real.mul_self_sqrt hτ.le]
  refine ⟨pT, pS, fun he => ?_, h1, h2, h.γ_bounds.1, h.γ_bounds.2.1, ?_, ?_, h.γ_bounds.2.2, ?_, ?_⟩
  · rw [he, div_self pT.ne'] at h3; linarith [h.R₀_gt]
  · rw [DoubleDiffusion.ρ_heat_salt h.solves h.stationary (mul_pos_of_neg_of_neg h.GT_neg h.GS_neg)
      ⟨pT, pS⟩]
    refine mul_lt_mul_of_pos_left (s2.trans_eq ?_) p
    have e : √(D.KT / D.KS) = 1 / √(D.KS / D.KT) := by rw [one_div, ← Real.sqrt_inv, inv_div]
    rw [e, one_div_one_div, add_comm]
  · rw [mul_div_assoc, mul_comm]; exact mul_lt_mul_of_pos_left s1 p
  · rw [div_lt_iff₀' q, e0, lt_mul_iff_one_lt_right q]
  · rw [lt_div_iff₀' q, e0, mul_lt_iff_lt_one_right q]

/-- **Theorem 3 (ii)**, the total flux ratio, and no unforced stationary state with zero net
Poynting flux, `G_T, G_S < 0` and `ε_tot > 0` for `R₀ ≥ 1/τ`. The bounds for `R₀ (K_S + κ_S) / (K_T
+ κ_T)` hold without a condition on the through-flow. The printed form with the Nusselt numbers uses
Lemma 2 (i), and with it the zero net through-flow in (P). -/
theorem semiconvection_total (D : DoubleDiffusion) :
    (D.Semiconvection → (D.τ * D.R₀ ≤ D.R₀ * ((D.KS + D.κS) / (D.KT + D.κT)) ∧
        D.R₀ * ((D.KS + D.κS) / (D.KT + D.κT)) < 1) ∧ ∀ C₀,
      (¬ D.geo.IsNeumann → D.flow.NoThroughFlow →
        D.γODDCtot C₀ = D.τ * D.R₀ * (D.flow.Nu C₀ 1 / D.flow.Nu C₀ 0) ∧
        D.τ * D.R₀ ≤ D.γODDCtot C₀ ∧ D.γODDCtot C₀ < 1) ∧
      (D.geo.IsNeumann → D.γODDCtot C₀ = D.τ * D.R₀ ∧ D.γODDCtot C₀ < 1)) ∧
    (D.Solves → D.Stationary → D.GT < 0 → D.GS < 0 → 1 / D.τ ≤ D.R₀ → ¬ 0 < D.εtot) :=
  ⟨fun h => ⟨h.total_bound, fun C₀ => ⟨fun hN hw => h.total hN hw C₀,
    fun hN => h.total_neumann hN C₀⟩⟩, DoubleDiffusion.semi_cutoff⟩

/-- **Theorem 4 (i)**, the conditional squeeze pinch. Along a branch of salt-fingering states, which
always lies in `1 < R_ρ < 1/τ`, that comes arbitrarily close to `1/τ`, the turbulent flux ratio
tends to `1` from below, and it is not decreasing throughout. A continuous branch on `[R₀, 1/τ)`
with an observed decrease has an interior minimizer on a compact subinterval `[R₀, R₂]`. -/
theorem squeeze_pinch {τ : ℝ} {A : Set ℝ} {st : ℝ → DoubleDiffusion}
    (h : SaltFingerBranch τ A st) :
    A ⊆ Ioo 1 (1 / τ) ∧
    (1 / τ ∈ closure A →
      Tendsto (fun R => (st R).γSF) (𝓝[A] (1 / τ)) (𝓝[<] 1) ∧
      ¬ AntitoneOn (fun R => (st R).γSF) A) ∧
    (∀ R₀ R₁, R₀ < R₁ → R₁ < 1 / τ → Ico R₀ (1 / τ) ⊆ A →
      ContinuousOn (fun R => (st R).γSF) (Ico R₀ (1 / τ)) → (st R₁).γSF < (st R₀).γSF →
      ∃ R₂ ∈ Ioo R₁ (1 / τ), ∃ Rm ∈ Ioo R₀ R₂,
        IsMinOn (fun R => (st R).γSF) (Icc R₀ R₂) Rm) :=
  ⟨fun _ hR => ⟨(h.bounds hR).1, (h.bounds hR).2.1⟩,
    fun hc => ⟨h.tendsto_one, h.not_antitone hc⟩,
    fun _ _ h01 h1 hA hc hd => h.minimizer h01 h1 hA hc hd⟩

/-- **Theorem 4 (ii)**, the thermal-flux-to-dissipation floor. All denominators are positive. -/
theorem flux_dissipation_floor (D : DoubleDiffusion) (h : D.SaltFingering) :
    D.BT = D.α * D.gr * D.GT * D.KT ∧
    D.εtot = D.β * D.gr * D.GS * D.KS - D.α * D.gr * D.GT * D.KT ∧
    D.ΓSF = D.γSF / (1 - D.γSF) ∧ 0 < 1 - D.γSF ∧
    D.τ * D.Rρ / (1 - D.τ * D.Rρ) ≤ D.ΓSF ∧ 0 < 1 - D.τ * D.Rρ ∧
    (1 / 6 < D.τ * D.Rρ → 1 / 5 < D.ΓSF) := by
  have hγ := h.γ_bounds
  refine ⟨DoubleDiffusion.BT_eq h.GT_pos.ne' h.GS_pos.ne', ?_, h.Γ_eq, by linarith, h.Γ_floor,
    by linarith, h.Γ_gt⟩
  rw [DoubleDiffusion.budget_K h.solves h.stationary h.GT_pos.ne' h.GS_pos.ne']
  ring

/-- **Theorem 4 (ii)**, last sentence: `Γ_SF` diverges along every branch that approaches
`R_ρ = 1/τ`. (If `1/τ` is not in the closure of `A`, there is nothing to approach, and the statement
is empty.) -/
theorem flux_dissipation_diverges {τ : ℝ} {A : Set ℝ} {st : ℝ → DoubleDiffusion}
    (h : SaltFingerBranch τ A st) :
    Tendsto (fun R => (st R).ΓSF) (𝓝[A] (1 / τ)) atTop :=
  h.Γ_tendsto

/-! ## Section 5: buoyancy gradient, non-parallel gradients, finite windows -/

/-- **Theorem 5**, for two scalars (`0` is heat, `1` is salt) in any stationary flow, forced or not,
with vertical nonzero mean gradients and `β > 0`: the mean square of the gradient of `b̃ = α θ - β
s`, its zero at `R_ρ = K_S / K_T = 1/τ`, and the diffusive term `χ` of the buoyancy variance, which
is negative for `R_ρ > 1` and `K_S > R_ρ K_T`. The averages converge. -/
theorem buoyancy_gradient_norm (F : Flow 2) (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary)
    (hV : F.Vertical) {α β : ℝ} (hβ : 0 < β) :
    let Rρ := α * F.g 0 2 / (β * F.g 1 2)
    let τ := F.κ 1 / F.κ 0
    let N := longAvg F.geo.region F.t₀ fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
    let χ := longAvg F.geo.region F.t₀ fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (fun k => α * F.κ 0 * grad (F.c 0 t) x k - β * F.κ 1 * grad (F.c 1 t) x k)
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)) atTop (𝓝 N) ∧
    N = (β * F.g 1 2) ^ 2 / F.κ 0 * ((Rρ ^ 2 - 2 * Rρ / (1 + τ)) * F.K 0
      + (1 / τ - 2 * Rρ / (1 + τ)) * F.K 1) ∧ 0 ≤ N ∧
    (Rρ = 1 / τ → F.K 1 = F.K 0 / τ → N = 0) ∧
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (fun k => α * F.κ 0 * grad (F.c 0 t) x k - β * F.κ 1 * grad (F.c 1 t) x k)) atTop (𝓝 χ) ∧
    χ = (β * F.g 1 2) ^ 2 * (Rρ - 1) * (Rρ * F.K 0 - F.K 1) ∧
    (1 < Rρ → Rρ * F.K 0 < F.K 1 → χ < 0) := by
  intro Rρ τ N χ
  obtain ⟨a1, a2, a3⟩ := Flow.buoyancy_norm hF hS hV (α := α) hβ.ne'
  obtain ⟨b1, b2⟩ := Flow.buoyancy_diffusive hF hS hV (α := α) hβ.ne'
  have hN : N = (β * F.g 1 2) ^ 2 / F.κ 0 * ((Rρ ^ 2 - 2 * Rρ / (1 + τ)) * F.K 0
      + (1 / τ - 2 * Rρ / (1 + τ)) * F.K 1) := a2
  have hχ : χ = (β * F.g 1 2) ^ 2 * (Rρ - 1) * (Rρ * F.K 0 - F.K 1) := b2
  refine ⟨a1, hN, a3, fun h1 h2 => ?_, b1, hχ, fun h1 h2 => ?_⟩
  · have hτ : 0 < τ := div_pos (hF.κ_pos 1) (hF.κ_pos 0)
    rw [hN, h1, h2]
    field_simp
    ring
  · have hg := (hV 1).2
    have h3 : 0 < (β * F.g 1 2) ^ 2 * (Rρ - 1) := mul_pos (by positivity) (by linarith)
    rw [hχ]
    exact mul_neg_of_pos_of_neg h3 (by linarith)

/-- **Theorem 5**, salt fingering: `K_S > R_ρ K_T`, and `χ < 0`. -/
theorem buoyancy_diffusive_negative (D : DoubleDiffusion) (h : D.SaltFingering) :
    D.Rρ * D.KT < D.KS ∧
    (longAvg D.geo.region D.t₀ fun t x =>
      dot (grad (fun y => D.α * D.θ t y - D.β * D.s t y) x)
        (fun k => D.α * D.κT * grad (D.θ t) x k - D.β * D.κS * grad (D.s t) x k)) < 0 := by
  obtain ⟨pT, pS, h1, -⟩ := h.core
  rw [lt_div_iff₀ pT] at h1
  exact ⟨h1, (buoyancy_gradient_norm D.flow h.solves.scalars h.stationary.scalars
    (DoubleDiffusion.flow_vertical h.GT_pos.ne' h.GS_pos.ne') (α := D.α)
    h.solves.β_pos).2.2.2.2.2.2 h.Rρ_gt h1⟩

/-- **Theorem 5**, the density-compensated mode is realized by the steady shear `u = W cos(k x) ẑ`
in the periodic box, for all `κ_T > 0`, `0 < τ < 1`, `α, β > 0`, `G_S ≠ 0`, `W ≠ 0` and `k` a
nonzero integer multiple of `2π / L₁`, with `G_T = β G_S / (α τ)`. It has `R_ρ = K_S / K_T = 1/τ`,
its buoyancy `α θ - β s` is zero everywhere, it solves the Boussinesq momentum equation with the
steady body force `ν k² W cos(k x) ẑ`, and the mean square of its buoyancy gradient is zero. -/
theorem compensated_mode {L : E3} {hL : ∀ k, 0 < L k} {t₀ W k : ℝ} {n : ℤ} (hn : n ≠ 0)
    (hk : k = 2 * Real.pi * n / L 0) (hW : W ≠ 0) {κT τ α β G : ℝ} (hκ : 0 < κT) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hα : 0 < α) (hβ : 0 < β) (hG : G ≠ 0) :
    let F := shearFlow L hL t₀ W k 0 ![κT, τ * κT] ![β * G / (α * τ), G]
    F.Mixing ∧ F.κ 1 / F.κ 0 = τ ∧ α * F.g 0 2 / (β * F.g 1 2) = 1 / τ ∧ F.K 1 / F.K 0 = 1 / τ ∧
    (∀ t x, F.u t x = vert (W * Real.cos (k * x 0)) ∧ (∀ i, F.c i t x = F.c i t₀ x) ∧
      α * F.c 0 t x - β * F.c 1 t x = 0) ∧
    (∀ ν gr t x i, deriv (fun s => F.u s x i) t + dot (F.u t x) (grad (fun y => F.u t y i) x)
      = ν * lap (fun y => F.u t y i) x + vert (gr * (α * F.c 0 t x - β * F.c 1 t x)) i
        + vert (ν * k ^ 2 * W * Real.cos (k * x 0)) i) ∧
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)) atTop (𝓝 0) := by
  intro F
  have hκ' : ∀ i, 0 < (![κT, τ * κT] : Fin 2 → ℝ) i := fun i => by
    fin_cases i
    · exact hκ
    · exact mul_pos hτ hκ
  have hG' : ∀ i, (![β * G / (α * τ), G] : Fin 2 → ℝ) i ≠ 0 := fun i => by
    fin_cases i
    · exact div_ne_zero (mul_ne_zero hβ.ne' hG) (mul_pos hα hτ).ne'
    · exact hG
  have hk0 := shear_k_ne hL hn hk
  obtain ⟨hm, hns, -, hr⟩ := shear_saturation (hL := hL) (t₀ := t₀) hn hk hW hκ' hG'
  have hτκ : τ * κT / κT = τ := by field_simp
  have h1 : F.K 1 / F.K 0 = 1 / τ := by
    have h2 := (hr 0 1 (by show τ * κT < κT; nlinarith)).1
    rw [show (![κT, τ * κT] : Fin 2 → ℝ) 1 / (![κT, τ * κT] : Fin 2 → ℝ) 0 = τ from hτκ] at h2
    exact h2
  have hb : ∀ t x, α * F.c 0 t x - β * F.c 1 t x = 0 := fun t x => by
    show α * (-(β * G / (α * τ) * W * Real.cos (k * x 0)
        * (κT * k ^ 2 * Real.cos (0 * t) + 0 * Real.sin (0 * t))) / (0 ^ 2 + (κT * k ^ 2) ^ 2))
      - β * (-(G * W * Real.cos (k * x 0)
        * (τ * κT * k ^ 2 * Real.cos (0 * t) + 0 * Real.sin (0 * t)))
          / (0 ^ 2 + (τ * κT * k ^ 2) ^ 2)) = 0
    field_simp
    ring
  refine ⟨hm 0, hτκ, ?_, h1, fun t x => ⟨?_, fun i => ?_, hb t x⟩, fun ν gr t x i => ?_, ?_⟩
  · show α * (β * G / (α * τ)) / (β * G) = 1 / τ
    field_simp
  · show vert (W * Real.cos (k * x 0) * Real.cos (0 * t)) = _
    rw [zero_mul, Real.cos_zero, mul_one]
  · show _ / _ = _ / _
    simp only [zero_mul]
  · have h2 := (hns 0 ν t x).2.2.2 i
    rw [hb, mul_zero]
    refine h2.trans ?_
    have h3 : (vert (0 : ℝ) : E3) i = 0 := by fin_cases i <;> simp [vert]
    rw [h3, add_zero]
    congr 2
    simp only [zero_mul, neg_zero, Real.sin_zero, Real.cos_zero, mul_zero, zero_add, mul_one]
    ring_nf
  · have e : (fun (t : ℝ) (x : E3) => dot (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)
        (grad (fun y => α * F.c 0 t y - β * F.c 1 t y) x)) = fun _ _ => 0 := by
      funext t x
      have h2 : (fun y => α * F.c 0 t y - β * F.c 1 t y) = fun _ => 0 := funext (hb t)
      rw [h2]
      simp [dot, grad, pd]
    rw [e]
    simp [stAvg]

/-- **Theorem 6**, non-parallel mean gradients. The hypothesis `Kᵢᵢ > 0` is the printed one. For
parallel gradients `gᵢ = Gᵢ e` the matrix reduces to `sgn(Gᵢ Gⱼ) G̃ᵢⱼ`. -/
theorem nonparallel_elliptope {M : ℕ} (F : Flow M) (hF : F.SolvesOn (Ici F.t₀))
    (hS : F.Stationary) (hg : ∀ i, F.g i ≠ 0) (hK : ∀ i, 0 < F.Kcross i i) :
    (∀ i, F.Kcross i i = -dot (F.g i) (F.flux i) / len (F.g i) ^ 2) ∧
    (∀ i j, F.ρ i j = 2 * √(F.κ i * F.κ j) / (F.κ i + F.κ j)
      * (F.Kcross i j / √(F.Kcross i i * F.Kcross j j)) ∧ |F.ρ i j| ≤ 1) ∧
    (Matrix.of F.ρ).PosSemidef ∧
    (∀ i j, |F.Kcross i j| ≤ (F.κ i + F.κ j) / (2 * √(F.κ i * F.κ j))
      * √(F.Kcross i i * F.Kcross j j)) ∧
    ∀ (e : E3) (G : Fin M → ℝ), dot e e = 1 → (∀ i, F.g i = fun k => G i * e k) → ∀ i j,
      F.ρ i j = Real.sign (G i * G j) * ratioMatrix F.κ (fun m => F.Kcross m m) i j := by
  have hp := Flow.ρ_cross_posSemidef hF hS hg hK
  refine ⟨fun i => ?_, fun i j => ⟨Flow.ρ_cross hF hS hg hK i j, hp.2 i j⟩, hp.1,
    Flow.Kcross_ceiling hF hS hg hK, fun e G he hG i j => ?_⟩
  · rw [Flow.Kcross, ← two_mul, ← mul_neg, mul_div_mul_left _ _ two_ne_zero, sq]
  · have hGi : ∀ m, G m ≠ 0 := fun m h0 => hg m (by rw [hG m, h0]; funext k; simp)
    have hl : ∀ m, len (F.g m) = |G m| := fun m => by
      have : dot (F.g m) (F.g m) = G m ^ 2 := by
        rw [hG m]
        calc dot (fun k => G m * e k) (fun k => G m * e k) = G m ^ 2 * dot e e := by
              simp only [dot, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [he, mul_one]
      rw [len, this, Real.sqrt_sq_eq_abs]
    have hf : ∀ m, dot e (F.flux m) = -(G m * F.Kcross m m) := fun m => by
      have h1 : F.Kcross m m = -(G m * dot e (F.flux m)) / G m ^ 2 := by
        rw [Flow.Kcross, hl, ← two_mul, ← mul_neg, mul_div_mul_left _ _ two_ne_zero,
          abs_mul_abs_self, ← sq, hG m, dot_smul_left]
      have := hGi m
      rw [h1]; field_simp
    have hc : F.Kcross i j = Real.sign (G i * G j) * ((F.Kcross i i + F.Kcross j j) / 2) := by
      have := abs_ne_zero.2 (hGi i)
      have := abs_ne_zero.2 (hGi j)
      rw [Flow.Kcross, hl, hl, sign_eq_div_abs (mul_ne_zero (hGi i) (hGi j)), abs_mul]
      conv_lhs => rw [hG i, hG j, dot_smul_left, dot_smul_left, hf, hf]
      field_simp
      ring
    have ki := hF.κ_pos i
    have kj := hF.κ_pos j
    have pi := hK i
    have pj := hK j
    rw [Flow.ρ_cross hF hS hg hK, hc, ratioMatrix_eq hF.κ_pos hK]
    simp only [kernelMatrix, Matrix.of_apply]
    rw [Real.sqrt_mul ki.le, Real.sqrt_mul pi.le, Real.sqrt_div' _ pi.le, Real.sqrt_div' _ pj.le]
    have := (Real.sqrt_pos.2 pi).ne'
    have := (Real.sqrt_pos.2 pj).ne'
    field_simp

/-- **Theorem 7**, the finite-window identity, without stationarity. The hypothesis on the gradient
is the printed one, `∇cᵢ ≢ 0` on the window: a region with a piecewise `C¹` boundary is the closure
of its interior. -/
theorem finite_window_identity {M : ℕ} (F : Flow M) {T : ℝ} (hT : 0 < T)
    (hF : F.SolvesOn (Icc F.t₀ (F.t₀ + T))) (hV : F.Vertical)
    (hne : ∀ i, ∃ t ∈ Icc F.t₀ (F.t₀ + T), ∃ x ∈ closure (interior F.geo.region),
      grad (F.c i t) x ≠ 0) :
    (∀ i, F.windowKdiss T i = F.κ i * F.windowCorr T i i / F.g i 2 ^ 2 ∧
      0 < F.windowKdiss T i) ∧
    (∀ i j, F.windowρ T i j = Real.sign (F.g i 2 * F.g j 2)
      * (√(F.κ i * F.κ j) / (F.κ i + F.κ j))
      * ((F.windowK T i + F.windowK T j + F.windowδ T i j)
        / √(F.windowKdiss T i * F.windowKdiss T j)) ∧ |F.windowρ T i j| ≤ 1) ∧
    (Matrix.of (F.windowρ T)).PosSemidef := by
  have hp := fun i => Flow.windowCorr_pos hT hF i (hne i)
  have hc := correlation_posSemidef (Flow.windowCorr_posSemidef hT.le hF) hp
  refine ⟨fun i => ⟨Flow.windowKdiss_eq hT hF hV i, ?_⟩,
    fun i j => ⟨Flow.windowρ_eq hT hF hV hp i j, hc.2 i j⟩, hc.1⟩
  rw [Flow.windowKdiss_eq hT hF hV]
  have := (hV i).2
  exact div_pos (mul_pos (hF.κ_pos i) (hp i)) (by positivity)

end MixingLaw
