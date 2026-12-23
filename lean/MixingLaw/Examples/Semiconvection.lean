/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Examples.ShearFlow
public import MixingLaw.Proofs.SaltFingers

@[expose] public section

/-!
# An oscillating semiconvective state: all hypotheses hold together

For every diffusivity ratio `τ ∈ (0, 1)` and every inverse density ratio `R ∈ (1, 1/τ)` the
oscillating shear `u = cos x cos(ω t) ẑ` in the periodic box is an unforced, stationary, dissipating
semiconvective state, for a suitable frequency, viscosity and heat gradient. So the hypotheses of the
theorem on semiconvection are consistent on the whole range that the theorem allows.
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-- The heat gradient `P = -G_T` of the oscillating state. -/
noncomputable def semiP (τ R ω : ℝ) : ℝ := (R / (ω ^ 2 + τ ^ 2) - 1 / (ω ^ 2 + 1))⁻¹

/-- The viscosity of the oscillating state. -/
noncomputable def semiν (τ R ω : ℝ) : ℝ :=
  semiP τ R ω * (1 / (ω ^ 2 + 1) - R * τ / (ω ^ 2 + τ ^ 2))

/-- The two scalars of the oscillating state. -/
noncomputable def semiShear (τ R ω : ℝ) : Flow 2 :=
  shearFlow (fun _ => 2 * Real.pi) (fun _ => Real.two_pi_pos) 0 1 1 ω ![1, τ]
    ![-semiP τ R ω, -(R * semiP τ R ω)]

/-- The oscillating semiconvective state. -/
noncomputable def semi (τ R ω : ℝ) : DoubleDiffusion where
  geo := cube
  t₀ := 0
  κT := 1
  κS := τ
  ν := semiν τ R ω
  α := 1
  β := 1
  gr := 1
  ρ₀ := 1
  μ₀ := 1
  η := 1
  GT := -semiP τ R ω
  GS := -(R * semiP τ R ω)
  rot := vert 1
  u := (semiShear τ R ω).u
  θ := (semiShear τ R ω).c 0
  s := (semiShear τ R ω).c 1
  p := fun _ _ => 0
  B := fun _ _ => 0

lemma semi_flow (τ R ω : ℝ) : (semi τ R ω).flow = semiShear τ R ω := by
  have h1 : (![vert (-semiP τ R ω), vert (-(R * semiP τ R ω))] : Fin 2 → E3)
      = fun i => vert ((![-semiP τ R ω, -(R * semiP τ R ω)] : Fin 2 → ℝ) i) := by
    funext i; fin_cases i <;> rfl
  have h2 : (![(semiShear τ R ω).c 0, (semiShear τ R ω).c 1] : Fin 2 → ℝ → E3 → ℝ)
      = (semiShear τ R ω).c := by
    funext i; fin_cases i <;> rfl
  show Flow.mk cube 0 ![1, τ] ![vert (-semiP τ R ω), vert (-(R * semiP τ R ω))]
    (semiShear τ R ω).u ![(semiShear τ R ω).c 0, (semiShear τ R ω).c 1] = semiShear τ R ω
  rw [h1, h2]
  rfl

section

variable {τ R ω : ℝ}

lemma semiP_pos (hτ : 0 < τ) (hτ1 : τ < 1) (hR1 : 1 < R) : 0 < semiP τ R ω := by
  refine inv_pos.2 (sub_pos.2 ?_)
  have h1 : 0 < ω ^ 2 + τ ^ 2 := by positivity
  have h2 : 0 < ω ^ 2 + 1 := by positivity
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith [sq_nonneg ω]

lemma semiν_pos (hτ : 0 < τ) (hτ1 : τ < 1) (hR1 : 1 < R)
    (hω : τ * (R - τ) < ω ^ 2 * (1 - R * τ)) : 0 < semiν τ R ω := by
  refine mul_pos (semiP_pos hτ hτ1 hR1) (sub_pos.2 ?_)
  have h1 : 0 < ω ^ 2 + τ ^ 2 := by positivity
  have h2 : 0 < ω ^ 2 + 1 := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

lemma semi_mixing (hτ : 0 < τ) (hτ1 : τ < 1) (hR1 : 1 < R) :
    (semiShear τ R ω).Mixing ∧ ∀ i, (semiShear τ R ω).K i
      = (if ω = 0 then 1 ^ 2 / 2 else 1 ^ 2 / 4)
        * ((![1, τ] : Fin 2 → ℝ) i * 1 ^ 2 / (ω ^ 2 + ((![1, τ] : Fin 2 → ℝ) i * 1 ^ 2) ^ 2)) := by
  have hP := semiP_pos (ω := ω) hτ hτ1 hR1
  refine shearFlow_mixing (n := 1) one_ne_zero ?_ one_ne_zero (fun i => ?_) fun i => ?_
  · have := Real.two_pi_pos.ne'
    simp only [Int.cast_one, mul_one]
    rw [div_self this]
  · fin_cases i
    · exact one_pos
    · exact hτ
  · fin_cases i
    · exact (neg_neg_of_pos hP).ne
    · exact (neg_neg_of_pos (mul_pos (by linarith) hP)).ne

/-- The buoyancy balances inertia and friction. -/
lemma semi_buoyancy (hτ : 0 < τ) (hτ1 : τ < 1) (hR1 : 1 < R) (t : ℝ) (x : E3) :
    (semi τ R ω).b t x = 1 * (-ω * Real.sin (ω * t)
      + semiν τ R ω * 1 ^ 2 * Real.cos (ω * t)) * Real.cos (1 * x 0) := by
  have hP : semiP τ R ω * (R / (ω ^ 2 + τ ^ 2) - 1 / (ω ^ 2 + 1)) = 1 :=
    inv_mul_cancel₀ (inv_pos.1 (semiP_pos (ω := ω) hτ hτ1 hR1)).ne'
  show 1 * (1 * (-(-semiP τ R ω * 1 * Real.cos (1 * x 0)
      * (1 * 1 ^ 2 * Real.cos (ω * t) + ω * Real.sin (ω * t))) / (ω ^ 2 + (1 * 1 ^ 2) ^ 2))
    - 1 * (-(-(R * semiP τ R ω) * 1 * Real.cos (1 * x 0)
      * (τ * 1 ^ 2 * Real.cos (ω * t) + ω * Real.sin (ω * t))) / (ω ^ 2 + (τ * 1 ^ 2) ^ 2))) = _
  rw [semiν]
  simp only [one_pow, mul_one, one_mul]
  linear_combination (-(ω * Real.sin (ω * t) * Real.cos (x 0))) * hP

lemma semi_solves (hτ : 0 < τ) (hτ1 : τ < 1) (hR1 : 1 < R)
    (hω : τ * (R - τ) < ω ^ 2 * (1 - R * τ)) : (semi τ R ω).Solves where
  κS_pos := hτ
  κS_lt := hτ1
  ν_pos := semiν_pos hτ hτ1 hR1 hω
  α_pos := one_pos
  β_pos := one_pos
  gr_pos := one_pos
  ρ₀_pos := one_pos
  μ₀_pos := one_pos
  η_pos := one_pos
  scalars := by
    rw [semi_flow]
    exact (semi_mixing hτ hτ1 hR1).1.solves
  u_smooth := by
    refine contDiff_pi.2 fun i => ?_
    have h : (fun p : ℝ × E3 => (semi τ R ω).u p.1 p.2 i)
        = fun p => (if i = 2 then 1 * Real.cos (ω * p.1) else 0) * Real.cos (1 * p.2 0) := by
      funext p
      exact congrFun (shear_u (L := fun _ => 2 * Real.pi) (hL := fun _ => Real.two_pi_pos)
        (t₀ := 0) (κ := ![1, τ]) (G := ![-semiP τ R ω, -(R * semiP τ R ω)]) p.1 i) p.2
    rw [h]
    split_ifs <;> fun_prop
  p_smooth := contDiff_const
  B_smooth := contDiff_const
  p_periodic := fun _ _ _ _ => rfl
  B_periodic := fun _ _ _ _ => rfl
  walls := fun _ _ => trivial
  momentum := by
    intro t _ x _ i
    have hJ : (semi τ R ω).current t x = 0 := by
      funext j
      show (1 : ℝ)⁻¹ * curl (fun _ => (0 : E3)) x j = 0
      rw [curl_zero]; simp
    have hp : pd i ((semi τ R ω).p t) x = 0 := pd_const_fun 0 i x
    have h := (shearFlow_navierStokes (L := fun _ => 2 * Real.pi)
      (hL := fun _ => Real.two_pi_pos) (t₀ := 0) (W := 1) (k := 1) (ω := ω) (κ := ![1, τ])
      (G := ![-semiP τ R ω, -(R * semiP τ R ω)]) (semiν τ R ω) t x).2.2.2 i
    have hc : cross (semi τ R ω).rot ((semi τ R ω).u t x) i = 0 := by
      show cross (vert 1) (vert _) i = 0
      fin_cases i <;> simp [cross, vert]
    have hB : cross (0 : E3) ((semi τ R ω).B t x) i = 0 := by
      fin_cases i <;> simp [cross]
    rw [hJ, hp, hc, hB, semi_buoyancy hτ hτ1 hR1]
    have e : ∀ a b : ℝ, a + b = -0 + a + b - 2 * 0 + (1 : ℝ)⁻¹ * 0 := fun a b => by ring
    exact Eq.trans h (e _ _)
  induction := by
    intro t _ x _ i
    have h1 : (fun y => cross ((semi τ R ω).u t y) ((semi τ R ω).B t y)) = fun _ => (0 : E3) := by
      funext y j
      show cross _ (0 : E3) j = 0
      fin_cases j <;> simp [cross]
    have h2 : ∀ k : Fin 3, pd k (fun _ : E3 => (0 : ℝ)) = fun _ => 0 := fun k =>
      funext fun y => pd_const_fun 0 k y
    rw [h1, curl_zero]
    show deriv (fun _ => (0 : ℝ)) t = 0 + 1 * lap (fun _ => (0 : ℝ)) x
    simp [lap, h2]
  div_B := by intro t _ x _; simp [semi, dvg, pd]
  poynting := fun _ _ => rfl

lemma semi_stationary (hτ : 0 < τ) (hτ1 : τ < 1) (hR1 : 1 < R) : (semi τ R ω).Stationary where
  scalars := by
    rw [semi_flow]
    exact (semi_mixing hτ hτ1 hR1).1.stationary
  kinetic_bounded := by
    refine ⟨∫ x in cube.region, Real.cos (1 * x 0) ^ 2, fun t _ => ?_⟩
    have e : ∀ x : E3, dot ((semi τ R ω).u t x) ((semi τ R ω).u t x)
        = Real.cos (ω * t) ^ 2 * Real.cos (1 * x 0) ^ 2 := fun x => by
      show dot (vert (1 * Real.cos (1 * x 0) * Real.cos (ω * t)))
        (vert (1 * Real.cos (1 * x 0) * Real.cos (ω * t))) = _
      simp only [dot, vert, Fin.sum_univ_three]
      simp
      ring
    show ∫ x in cube.region, dot ((semi τ R ω).u t x) ((semi τ R ω).u t x) ≤ _
    simp only [e]
    rw [integral_const_mul]
    exact mul_le_of_le_one_left (integral_nonneg fun x => sq_nonneg _) (Real.cos_sq_le_one _)
  magnetic_bounded := by
    refine ⟨∫ x in cube.region, dot (0 : E3) 0, fun t _ => ?_⟩
    show ∫ x in cube.region, dot (0 : E3) 0 ≤ _
    exact le_rfl

/-- The oscillating shear satisfies every hypothesis on a semiconvective state. -/
theorem semi_semiconvection (hτ : 0 < τ) (hτ1 : τ < 1) (hR1 : 1 < R)
    (hω : τ * (R - τ) < ω ^ 2 * (1 - R * τ)) :
    (semi τ R ω).Semiconvection ∧ (semi τ R ω).R₀ = R ∧ (semi τ R ω).τ = τ := by
  have hP := semiP_pos (ω := ω) hτ hτ1 hR1
  have hν := semiν_pos hτ hτ1 hR1 hω
  have hR0 : 0 < R := by linarith
  have hT : -semiP τ R ω < 0 := neg_neg_of_pos hP
  have hS : -(R * semiP τ R ω) < 0 := neg_neg_of_pos (mul_pos hR0 hP)
  have e : (semi τ R ω).R₀ = R := by
    show 1 * |-(R * semiP τ R ω)| / (1 * |-semiP τ R ω|) = R
    rw [abs_neg, abs_neg, abs_of_pos hP, abs_of_pos (mul_pos hR0 hP)]
    field_simp
  refine ⟨⟨semi_solves hτ hτ1 hR1 hω, semi_stationary hτ hτ1 hR1, hT, hS, by rw [e]; exact hR1, ?_⟩,
    e, div_one τ⟩
  have hK := (semi_mixing (ω := ω) hτ hτ1 hR1).2
  have k0 : (semi τ R ω).KT = _ := (congrArg (fun F : Flow 2 => F.K 0) (semi_flow τ R ω)).trans (hK 0)
  have k1 : (semi τ R ω).KS = _ := (congrArg (fun F : Flow 2 => F.K 1) (semi_flow τ R ω)).trans (hK 1)
  rw [DoubleDiffusion.budget_K (semi_solves hτ hτ1 hR1 hω) (semi_stationary hτ hτ1 hR1) hT.ne hS.ne,
    k0, k1]
  have hq : (0 : ℝ) < if ω = 0 then 1 ^ 2 / 2 else 1 ^ 2 / 4 := by split_ifs <;> norm_num
  refine lt_of_lt_of_eq (mul_pos hq hν) ?_
  show _ = 1 * (1 * -(R * semiP τ R ω) * (_ * (τ * 1 ^ 2 / (ω ^ 2 + (τ * 1 ^ 2) ^ 2)))
    - 1 * -semiP τ R ω * (_ * (1 * 1 ^ 2 / (ω ^ 2 + (1 * 1 ^ 2) ^ 2))))
  rw [semiν]
  simp only [one_pow, mul_one, one_mul]
  ring

end

/-- For every `τ ∈ (0, 1)` and every `R ∈ (1, 1/τ)` there is a semiconvective state with the inverse
density ratio `R`. -/
theorem exists_semiconvection {τ R : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hR1 : 1 < R)
    (hR : R < 1 / τ) : ∃ D : DoubleDiffusion, D.Semiconvection ∧ D.R₀ = R ∧ D.τ = τ := by
  have h1 : 0 < 1 - R * τ := by
    rw [lt_div_iff₀ hτ] at hR; linarith
  have h2 : 0 < τ * (R - τ) / (1 - R * τ) + 1 := by
    have : 0 < R - τ := by linarith
    positivity
  refine ⟨semi τ R √(τ * (R - τ) / (1 - R * τ) + 1), semi_semiconvection hτ hτ1 hR1 ?_⟩
  rw [Real.sq_sqrt h2.le, add_mul, div_mul_cancel₀ _ h1.ne']
  linarith

end MixingLaw
