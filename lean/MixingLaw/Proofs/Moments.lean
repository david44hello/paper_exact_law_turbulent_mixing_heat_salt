/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.Gram

@[expose] public section

/-!
# Vertical moments of the velocity and of the scalars
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-! ### More on averages -/

section Average

variable {Ω : Set E3} {t₀ T : ℝ} {f g : ℝ → E3 → ℝ}

lemma stAvg_congr (hT : 0 ≤ T) (h : ∀ t ∈ Icc t₀ (t₀ + T), ∫ x in Ω, f t x = ∫ x in Ω, g t x) :
    stAvg Ω t₀ T f = stAvg Ω t₀ T g := by
  have hle : t₀ ≤ t₀ + T := by linarith
  rw [stAvg, stAvg, intervalIntegral.integral_congr fun t ht => h t (by rwa [uIcc_of_le hle] at ht)]

lemma stAvg_const (hΩ : 0 < volume.real Ω) (hT : 0 < T) (a : ℝ) :
    stAvg Ω t₀ T (fun _ _ => a) = a := by
  simp only [stAvg, setIntegral_const, intervalIntegral.integral_const, add_sub_cancel_left,
    smul_eq_mul]
  field_simp

lemma le_stAvg (hΩ : IsCompact Ω) (hv : 0 < volume.real Ω) (hT : 0 < T)
    (hf : Continuous (fun p : ℝ × E3 => f p.1 p.2)) {m : ℝ}
    (h : ∀ t ∈ Icc t₀ (t₀ + T), m ≤ ∫ x in Ω, f t x) : m / volume.real Ω ≤ stAvg Ω t₀ T f := by
  have h1 := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    (time_integrable hΩ hf t₀ (t₀ + T)) h
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h1
  rw [stAvg, div_eq_inv_mul, mul_inv, mul_assoc]
  calc (volume.real Ω)⁻¹ * m = T⁻¹ * ((volume.real Ω)⁻¹ * (T * m)) := by field_simp
    _ ≤ _ := by gcongr

end Average

/-! ### Derivatives of the height -/

lemma height_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n fun x : E3 => x 2 := by fun_prop

lemma pd_height (k : Fin 3) (x : E3) : pd k (fun y => y 2) x = if k = 2 then 1 else 0 := by
  have h1 : HasFDerivAt (fun y : E3 => y 2) (ContinuousLinearMap.proj (R := ℝ) 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
  unfold pd
  rw [h1.fderiv]
  fin_cases k <;> simp

lemma dot_grad_height (a : E3) (x : E3) : dot a (grad (fun y => y 2) x) = a 2 := by
  simp [dot, grad, pd_height]

lemma dot_grad_half_sq (a : E3) (x : E3) :
    dot a (grad (fun y => 1 / 2 * (y 2 * y 2)) x) = x 2 * a 2 := by
  have h : ∀ k, pd k (fun y : E3 => 1 / 2 * (y 2 * y 2)) x = x 2 * if k = 2 then 1 else 0 :=
    fun k => by
      rw [pd_const_mul _ (height_contDiff.mul height_contDiff),
        pd_mul height_contDiff height_contDiff, pd_height]
      ring
  simp only [dot, grad, h]
  simp [mul_comm]

/-! ### The velocity -/

/-- A period box is also a layer with horizontal periods. -/
lemma box_eq_layer {L : E3} : (Icc 0 L : Set E3) = layerRegion (Icc 0 ![L 0, L 1]) (L 2) := by
  ext x
  simp only [layerRegion, mem_ofPred_eq, mem_Icc, Pi.le_def, Fin.forall_fin_succ]
  simp
  tauto

/-- The periods of a layer are horizontal. -/
lemma Geometry.layer_period_two {plates : Plates} {side : Side} {H : ℝ} {hH : 0 < H} {v : E3}
    (hv : v ∈ (Geometry.layer plates side H hH).periods) : v 2 = 0 := by
  cases side with
  | periodic ℓ hℓ =>
    obtain ⟨k, rfl⟩ := hv
    fin_cases k <;> simp
  | walls S => exact absurd hv (notMem_empty v)

/-- In a layer, a divergence-free velocity that does not cross the walls satisfies
`∫ w = 0` and `∫ z w = 0`. -/
lemma layer_moments {plates : Plates} {side : Side} {H : ℝ} {hH : 0 < H} {u : E3 → E3}
    (hu : ContDiff ℝ 1 u) (hd : ∀ x ∈ layerRegion side.base H, dvg u x = 0)
    (hb : (Geometry.layer plates side H hH).Impermeable u) :
    ∫ x in layerRegion side.base H, u x 2 = 0 ∧
    ∫ x in layerRegion side.base H, x 2 * u x 2 = 0 := by
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 (fun x : E3 => φ (x 2)) →
      ∫ x in layerRegion side.base H, dot (u x) (grad (fun y => φ (y 2)) x) = 0 := by
    intro φ hφ
    have h1 : ∫ x in layerRegion side.base H, dvg (fun y k => φ (y 2) * u y k) x = 0 := by
      refine (Geometry.layer plates side H hH).integral_dvg_eq_zero
        (contDiff_pi.2 fun k => hφ.mul (contDiff_pi.1 hu k)) ?_ ?_
      · have hp := hb.1
        rw [Geometry.periodic_iff] at hp ⊢
        intro v hv x
        funext k
        simp only [hp v hv x, Pi.add_apply, Geometry.layer_period_two hv, add_zero]
      · refine hb.2.mono fun n x hx => ?_
        show dot (fun k => φ (x 2) * u x k) n = 0
        rw [dot_smul_left, hx, mul_zero]
    rw [← h1]
    refine setIntegral_congr_fun (layerRegion_compact side.base_compact H).measurableSet
      fun x hx => ?_
    show _ = dvg (fun y k => φ (y 2) * u y k) x
    rw [dvg_smul hφ hu, hd x hx, mul_zero, zero_add]
  constructor
  · have h := key (fun r => r) height_contDiff
    simpa only [dot_grad_height] using h
  · have h := key (fun r => 1 / 2 * (r * r)) (contDiff_const.mul
      (height_contDiff.mul height_contDiff))
    simpa only [dot_grad_half_sq] using h

/-- In the period box, `∫ z w` is a multiple of `∫ w`. -/
lemma box_moments {L : E3} (hL : ∀ k, 0 < L k) {u : E3 → E3} (hu : ContDiff ℝ 1 u)
    (hd : ∀ x ∈ Icc 0 L, dvg u x = 0) (hp : (Geometry.box L hL).Periodic u)
    (h0 : ∫ x in Icc 0 L, u x 2 = 0) : ∫ x in Icc 0 L, x 2 * u x 2 = 0 := by
  have hℓ : ∀ k, 0 < (![L 0, L 1] : Fin 2 → ℝ) k := fun k => by
    fin_cases k
    · exact hL 0
    · exact hL 1
  let Γ : Geometry := .layer .dirichlet (.periodic ![L 0, L 1] hℓ) (L 2) (hL 2)
  have hK : IsCompact (Icc 0 ![L 0, L 1] : Set (Fin 2 → ℝ)) := isCompact_Icc
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 (fun x : E3 => φ (x 2)) → φ 0 = 0 →
      ∫ x in Icc 0 L, dot (u x) (grad (fun y => φ (y 2)) x)
        = φ (L 2) * ∫ y in Icc 0 ![L 0, L 1], u (atHeight y (L 2)) 2 := by
    intro φ hφ hφ0
    have h1 : ∫ x in layerRegion (Icc 0 ![L 0, L 1]) (L 2), dvg (fun y k => φ (y 2) * u y k) x
        = (∫ y in Icc 0 ![L 0, L 1], (φ (L 2) * u (atHeight y (L 2)) 2
          - φ 0 * u (atHeight y 0) 2)) + 0 := by
      refine Γ.integral_dvg (contDiff_pi.2 fun k => hφ.mul (contDiff_pi.1 hu k)) ?_
      intro k x
      have h2 : (![L 0, L 1] : Fin 2 → ℝ) k = L k.castSucc := by fin_cases k <;> rfl
      have h3 : (x + Pi.single k.castSucc (L k.castSucc) : E3) 2 = x 2 := by
        fin_cases k <;> simp
      funext j
      rw [h2]
      show φ ((x + Pi.single k.castSucc (L k.castSucc) : E3) 2) * u (x + _) j = _
      rw [h3, hp k.castSucc x]
    simp only [hφ0, zero_mul, sub_zero, add_zero, integral_const_mul] at h1
    rw [← h1, ← box_eq_layer]
    refine setIntegral_congr_fun isCompact_Icc.measurableSet fun x hx => ?_
    show _ = dvg (fun y k => φ (y 2) * u y k) x
    rw [dvg_smul hφ hu, hd x hx, mul_zero, zero_add]
  have h1 := key (fun r => r) height_contDiff rfl
  have h2 := key (fun r => 1 / 2 * (r * r)) (contDiff_const.mul
    (height_contDiff.mul height_contDiff)) (by norm_num)
  simp only [dot_grad_height] at h1
  simp only [dot_grad_half_sq] at h2
  rw [h0] at h1
  have h3 : ∫ y in Icc 0 ![L 0, L 1], u (atHeight y (L 2)) 2 = 0 :=
    (mul_eq_zero.1 h1.symm).resolve_left (hL 2).ne'
  rw [h2, h3, mul_zero]

namespace Flow

variable {M : ℕ} {F : Flow M}

/-- `∫ w = 0` and `∫ z w = 0` at every time. -/
lemma velocity_moments (hF : F.SolvesOn (Ici F.t₀)) (hw : F.NoThroughFlow) {t : ℝ}
    (ht : t ≥ F.t₀) :
    ∫ x in F.geo.region, F.u t x 2 = 0 ∧ ∫ x in F.geo.region, x 2 * F.u t x 2 = 0 := by
  have hu : ContDiff ℝ 1 (F.u t) := hF.u_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hd := hF.div_free t ht
  have hb := hF.u_boundary t ht
  unfold NoThroughFlow at hw
  cases hg : F.geo with
  | box L hL =>
    rw [hg] at hw hd hb
    exact ⟨hw t ht, box_moments hL hu hd hb.1 (hw t ht)⟩
  | layer plates side H hH =>
    rw [hg] at hd hb
    exact layer_moments hu hd hb

/-- Without fixed fluxes the mean of `∂_z c` vanishes. -/
lemma dz_mean_zero (hF : F.SolvesOn (Ici F.t₀)) (hN : ¬ F.geo.IsNeumann) (i : Fin M) {t : ℝ}
    (ht : t ≥ F.t₀) : ∫ x in F.geo.region, pd 2 (F.c i t) x = 0 := by
  have hc : ContDiff ℝ 1 (F.c i t) := (slice_contDiff (hF.c_smooth i) t).of_le one_le_two
  have hs := hF.c_boundary i t ht
  have hV : ContDiff ℝ 1 fun x => vert (F.c i t x) := by
    refine contDiff_pi.2 fun k => ?_
    fin_cases k
    · exact contDiff_const
    · exact contDiff_const
    · exact hc
  have hd : ∀ x, dvg (fun y => vert (F.c i t y)) x = pd 2 (F.c i t) x := fun x => by
    have h0 : pd 0 (fun _ : E3 => (0 : ℝ)) x = 0 := by simp [pd]
    have h1 : pd 1 (fun _ : E3 => (0 : ℝ)) x = 0 := by simp [pd]
    rw [dvg, Fin.sum_univ_three]
    show pd 0 (fun _ => (0 : ℝ)) x + pd 1 (fun _ => (0 : ℝ)) x + pd 2 (F.c i t) x = _
    rw [h0, h1]; ring
  simp only [← hd]
  refine F.geo.integral_dvg_eq_zero hV ?_ ?_
  · have hp := hs.1
    rw [Geometry.periodic_iff] at hp ⊢
    intro v hv x
    show vert (F.c i t (x + v)) = _
    rw [hp v hv x]
  · cases hg : F.geo with
    | box L hL => trivial
    | layer plates side H hH =>
      rw [hg] at hs hN
      cases plates with
      | neumann => exact absurd trivial hN
      | dirichlet =>
        have h1 : ∀ y ∈ side.base, F.c i t (atHeight y 0) = 0 ∧ F.c i t (atHeight y H) = 0 :=
          hs.2.1
        have h2 : ∀ y ∈ side.base, dot (vert (F.c i t (atHeight y 0))) (vert 1) = 0 ∧
            dot (vert (F.c i t (atHeight y H))) (vert 1) = 0 := fun y hy => by
          rw [(h1 y hy).1, (h1 y hy).2]
          simp [dot, vert, Fin.sum_univ_three]
        cases side with
        | periodic ℓ hℓ => exact ⟨h2, trivial⟩
        | walls S =>
          refine ⟨h2, Eventually.of_forall fun y z _ => ?_⟩
          show dot (vert _) ![S.normal y 0, S.normal y 1, 0] = 0
          simp [dot, vert, Fin.sum_univ_three]

/-- In (N) the normal derivative vanishes at the plates and at almost every side wall point. -/
lemma neumann_normal {Γ : Geometry} (hN : Γ.IsNeumann) {a : E3 → ℝ} (ha : Γ.ScalarCondition a) :
    Γ.OnBoundary fun n x => dot (grad a x) n = 0 := by
  cases Γ with
  | box L hL => exact absurd hN id
  | layer plates side H hH =>
    cases plates with
    | dirichlet => exact absurd hN id
    | neumann =>
      have h1 : ∀ y ∈ side.base, pd 2 a (atHeight y 0) = 0 ∧ pd 2 a (atHeight y H) = 0 := ha.2.1
      have h2 : ∀ y ∈ side.base, dot (grad a (atHeight y 0)) (vert 1) = 0 ∧
          dot (grad a (atHeight y H)) (vert 1) = 0 := fun y hy => by
        simp only [dot_vert, mul_one, grad]
        exact h1 y hy
      cases side with
      | periodic ℓ hℓ => exact ⟨h2, trivial⟩
      | walls S => exact ⟨h2, ha.2.2⟩

lemma neumann_period {Γ : Geometry} (hN : Γ.IsNeumann) {v : E3} (hv : v ∈ Γ.periods) :
    v 2 = 0 := by
  cases Γ with
  | box L hL => exact absurd hN id
  | layer plates side H hH => exact Geometry.layer_period_two hv

/-- The balance of `z c` in (N): `Δ_T(z c) = ⟨w c⟩_T - κ ⟨∂_z c⟩_T`. -/
lemma height_balance (hF : F.SolvesOn (Ici F.t₀)) (hV : F.Vertical) (hN : F.geo.IsNeumann)
    (i : Fin M) {T : ℝ} (hT : 0 ≤ T) :
    drift F.geo.region F.t₀ T (fun t x => x 2 * F.c i t x)
      = stAvg F.geo.region F.t₀ T (fun t x => F.u t x 2 * F.c i t x - F.κ i * pd 2 (F.c i t) x) := by
  have hΩ := F.geo.region_compact
  have hz : ContDiff ℝ 1 fun x : E3 => x 2 := height_contDiff
  have hzz : ContDiff ℝ 1 fun x : E3 => 1 / 2 * (x 2 * x 2) := contDiff_const.mul (hz.mul hz)
  have hz' : ContDiff ℝ 1 (fun p : ℝ × E3 => p.2 2) := hz.comp contDiff_snd
  have sc : ∀ t, ContDiff ℝ 2 (F.c i t) := fun t => slice_contDiff (hF.c_smooth i) t
  have sc1 : ∀ t, ContDiff ℝ 1 (F.c i t) := fun t => (sc t).of_le one_le_two
  have su : ∀ t, ContDiff ℝ 1 (F.u t) := fun t =>
    hF.u_smooth.comp (contDiff_const.prodMk contDiff_id)
  have sg : ∀ t, ContDiff ℝ 1 (grad (F.c i t)) := fun t => contDiff_pi.2 fun k =>
    pd_contDiff (sc t) k
  let V₁ : ℝ → E3 → E3 := fun t y k => y 2 * grad (F.c i t) y k
  let V₂ : ℝ → E3 → E3 := fun t y k => (y 2 * F.c i t y) * F.u t y k
  let V₃ : ℝ → E3 → E3 := fun t y k => (1 / 2 * (y 2 * y 2)) * F.u t y k
  have c1 : ∀ t, ContDiff ℝ 1 (V₁ t) := fun t => contDiff_pi.2 fun k =>
    hz.mul (contDiff_pi.1 (sg t) k)
  have c2 : ∀ t, ContDiff ℝ 1 (V₂ t) := fun t => contDiff_pi.2 fun k =>
    (hz.mul (sc1 t)).mul (contDiff_pi.1 (su t) k)
  have c3 : ∀ t, ContDiff ℝ 1 (V₃ t) := fun t => contDiff_pi.2 fun k =>
    hzz.mul (contDiff_pi.1 (su t) k)
  have int : ∀ {V : E3 → E3}, ContDiff ℝ 1 V → IntegrableOn (dvg V) F.geo.region := fun hV =>
    (dvg_continuous hV).continuousOn.integrableOn_compact hΩ
  refine budget (t₀ := F.t₀) (e := fun t x => x 2 * F.c i t x)
    (Z := fun t x => F.κ i * dvg (V₁ t) x - dvg (V₂ t) x - F.g i 2 * dvg (V₃ t) x) hΩ
    (hz'.mul (hF.c_one i)) ((hF.flux_continuous i 2).sub
      (continuous_const.mul (hF.pd_joint i 2).continuous)) hT (fun t _ => ?_) (fun t ht => ?_)
    (fun t ht x hx => ?_)
  · exact (((int (c1 t)).const_mul _).sub (int (c2 t))).sub ((int (c3 t)).const_mul _)
  · have hb := hF.c_boundary i t ht.1
    have hu := hF.u_boundary t ht.1
    have pc := hb.1
    have pg := fun k => F.geo.periodic_pd pc k
    have pu := hu.1
    simp only [Geometry.periodic_iff] at pc pg pu
    have z1 : ∫ x in F.geo.region, dvg (V₁ t) x = 0 := by
      refine F.geo.integral_dvg_eq_zero (c1 t) ?_ ((neumann_normal hN hb).mono fun n x hx => ?_)
      · rw [Geometry.periodic_iff]
        intro v hv x
        funext k
        simp only [V₁, grad, pg k v hv x, Pi.add_apply, neumann_period hN hv, add_zero]
      · show dot (fun k => x 2 * grad (F.c i t) x k) n = 0
        rw [dot_smul_left, hx, mul_zero]
    have z2 : ∫ x in F.geo.region, dvg (V₂ t) x = 0 := by
      refine F.geo.integral_dvg_eq_zero (c2 t) ?_ (hu.2.mono fun n x hx => ?_)
      · rw [Geometry.periodic_iff]
        intro v hv x
        funext k
        simp only [V₂, pc v hv x, pu v hv x, Pi.add_apply, neumann_period hN hv, add_zero]
      · show dot (fun k => (x 2 * F.c i t x) * F.u t x k) n = 0
        rw [dot_smul_left, hx, mul_zero]
    have z3 : ∫ x in F.geo.region, dvg (V₃ t) x = 0 := by
      refine F.geo.integral_dvg_eq_zero (c3 t) ?_ (hu.2.mono fun n x hx => ?_)
      · rw [Geometry.periodic_iff]
        intro v hv x
        funext k
        simp only [V₃, pu v hv x, Pi.add_apply, neumann_period hN hv, add_zero]
      · show dot (fun k => (1 / 2 * (x 2 * x 2)) * F.u t x k) n = 0
        rw [dot_smul_left, hx, mul_zero]
    have i12 : IntegrableOn (fun x => F.κ i * dvg (V₁ t) x - dvg (V₂ t) x) F.geo.region :=
      ((int (c1 t)).const_mul _).sub (int (c2 t))
    rw [integral_sub i12 ((int (c3 t)).const_mul _), integral_sub ((int (c1 t)).const_mul _)
      (int (c2 t)), integral_const_mul, integral_const_mul, z1, z2, z3]
    ring
  · have e1 := hF.equation i t ht.1 x hx
    have e3 := hF.div_free t ht.1 x hx
    have d1 : dvg (V₁ t) x = x 2 * lap (F.c i t) x + pd 2 (F.c i t) x := by
      have := dvg_smul hz (sg t) x
      rw [dot_grad_height] at this
      exact this
    have d2 : dvg (V₂ t) x = x 2 * dot (F.u t x) (grad (F.c i t) x) + F.c i t x * F.u t x 2 := by
      have h := dvg_smul (hz.mul (sc1 t)) (su t) x
      rw [e3, mul_zero, zero_add] at h
      refine h.trans ?_
      have hk : ∀ k, grad (fun y : E3 => y 2 * F.c i t y) x k
          = x 2 * pd k (F.c i t) x + F.c i t x * if k = 2 then 1 else 0 := fun k => by
        show pd k _ x = _
        rw [pd_mul hz (sc1 t), pd_height]
      simp only [dot, hk]
      simp only [grad, Fin.sum_univ_three]
      simp
      ring
    have d3 : dvg (V₃ t) x = x 2 * F.u t x 2 := by
      have h := dvg_smul hzz (su t) x
      rw [e3, mul_zero, zero_add, dot_grad_half_sq] at h
      exact h
    have dt : deriv (fun s => x 2 * F.c i s x) t = x 2 * deriv (fun s => F.c i s x) t := by
      have := (deriv_eq_joint (hF.c_one i) t x).differentiableAt.hasDerivAt.const_mul (x 2)
      exact this.deriv
    rw [(hV i).1, dot_vert] at e1
    show deriv (fun s => x 2 * F.c i s x) t = _
    rw [dt, d1, d2, d3]
    linear_combination x 2 * e1

/-- The drift of `z c` vanishes in the long-time limit. -/
lemma height_drift (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (i : Fin M) :
    Tendsto (fun T => drift F.geo.region F.t₀ T fun t x => x 2 * F.c i t x) atTop (𝓝 0) := by
  have hΩ := F.geo.region_compact
  obtain ⟨C, hC⟩ := hS.bounded i
  have cz : Continuous (fun p : ℝ × E3 => p.2 2) := by fun_prop
  have cc := (hF.c_one i).continuous
  have iz : IntegrableOn (fun x : E3 => x 2 ^ 2) F.geo.region :=
    slice_integrable hΩ (f := fun _ x => x 2 ^ 2) (cz.pow 2) 0
  refine drift_tendsto_zero (C := ((∫ x in F.geo.region, x 2 ^ 2) + C) / 2) hΩ (cz.mul cc)
    fun t ht => ?_
  have ic : IntegrableOn (fun x : E3 => F.c i t x ^ 2) F.geo.region :=
    slice_integrable hΩ (f := fun t x => F.c i t x ^ 2) (cc.pow 2) t
  have ip : IntegrableOn (fun x : E3 => x 2 * F.c i t x) F.geo.region :=
    slice_integrable hΩ (f := fun t x => x 2 * F.c i t x) (cz.mul cc) t
  have h1 : ∫ x in F.geo.region, (x 2 ^ 2 + F.c i t x ^ 2) / 2
      = ((∫ x in F.geo.region, x 2 ^ 2) + ∫ x in F.geo.region, F.c i t x ^ 2) / 2 := by
    rw [integral_div, integral_add iz ic]
  have h2 : |∫ x in F.geo.region, x 2 * F.c i t x|
      ≤ ∫ x in F.geo.region, (x 2 ^ 2 + F.c i t x ^ 2) / 2 := by
    refine abs_integral_le_integral_abs.trans
      (integral_mono ip.abs ((iz.add ic).div_const 2) fun x => ?_)
    show |x 2 * F.c i t x| ≤ (x 2 ^ 2 + F.c i t x ^ 2) / 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 2 + F.c i t x), sq_nonneg (x 2 - F.c i t x)]
  linarith [hC t ht]

end Flow

end MixingLaw
