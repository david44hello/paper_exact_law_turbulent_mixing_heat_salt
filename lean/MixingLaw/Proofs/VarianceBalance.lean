/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.Calculus
public import MixingLaw.Proofs.Geometry

@[expose] public section

/-!
# Lemma 1: the variance and cross-variance balances

They are proved from the advection-diffusion equation and the boundary conditions, on finite windows
and, for stationary flows, for the long-time averages.
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-! ### Periodic fields and boundary conditions -/

/-- The periods of a geometry. -/
def Geometry.periods : Geometry → Set E3
  | .box L _ => range fun k => Pi.single k (L k)
  | .layer _ (.periodic ℓ _) _ _ => range fun k : Fin 2 => Pi.single k.castSucc (ℓ k)
  | .layer _ (.walls _) _ _ => ∅

lemma Geometry.periodic_iff (Γ : Geometry) {α : Type} (f : E3 → α) :
    Γ.Periodic f ↔ ∀ v ∈ Γ.periods, ∀ x, f (x + v) = f x := by
  cases Γ with
  | box L hL => simp [Geometry.Periodic, Geometry.periods]
  | layer plates side H hH =>
    cases side with
    | periodic ℓ hℓ =>
      constructor
      · rintro h _ ⟨k, rfl⟩ x; exact h k x
      · intro h k x; exact h _ ⟨k, rfl⟩ x
    | walls S => simp [Geometry.Periodic, Geometry.periods]

lemma Geometry.periodic_pd (Γ : Geometry) {f : E3 → ℝ} (hf : Γ.Periodic f) (k : Fin 3) :
    Γ.Periodic (pd k f) := by
  rw [Γ.periodic_iff] at hf ⊢
  intro v hv x
  have h : (fun y => f (y + v)) = f := funext fun y => hf v hv y
  show fderiv ℝ f (x + v) _ = fderiv ℝ f x _
  rw [← fderiv_comp_add_right, h]

lemma Geometry.OnBoundary.mono {Γ : Geometry} {Q Q' : E3 → E3 → Prop} (h : Γ.OnBoundary Q)
    (hQ : ∀ n x, Q n x → Q' n x) : Γ.OnBoundary Q' := by
  cases Γ with
  | box L hL => trivial
  | layer plates side H hH =>
    cases side with
    | periodic ℓ hℓ => exact ⟨fun y hy => ⟨hQ _ _ (h.1 y hy).1, hQ _ _ (h.1 y hy).2⟩, trivial⟩
    | walls S =>
      have h2 : ∀ᵐ y ∂S.arc, ∀ z ∈ Icc 0 H, Q ![S.normal y 0, S.normal y 1, 0] (atHeight y z) :=
        h.2
      exact ⟨fun y hy => ⟨hQ _ _ (h.1 y hy).1, hQ _ _ (h.1 y hy).2⟩,
        h2.mono fun y hy z hz => hQ _ _ (hy z hz)⟩

lemma Geometry.OnBoundary.and {Γ : Geometry} {Q Q' : E3 → E3 → Prop} (h : Γ.OnBoundary Q)
    (h' : Γ.OnBoundary Q') : Γ.OnBoundary fun n x => Q n x ∧ Q' n x := by
  cases Γ with
  | box L hL => trivial
  | layer plates side H hH =>
    cases side with
    | periodic ℓ hℓ =>
      exact ⟨fun y hy => ⟨⟨(h.1 y hy).1, (h'.1 y hy).1⟩, (h.1 y hy).2, (h'.1 y hy).2⟩, trivial⟩
    | walls S =>
      have h2 : ∀ᵐ y ∂S.arc, ∀ z ∈ Icc 0 H, Q ![S.normal y 0, S.normal y 1, 0] (atHeight y z) :=
        h.2
      have h3 : ∀ᵐ y ∂S.arc, ∀ z ∈ Icc 0 H, Q' ![S.normal y 0, S.normal y 1, 0] (atHeight y z) :=
        h'.2
      exact ⟨fun y hy => ⟨⟨(h.1 y hy).1, (h'.1 y hy).1⟩, (h.1 y hy).2, (h'.1 y hy).2⟩,
        (h2.and h3).mono fun y hy z hz => ⟨hy.1 z hz, hy.2 z hz⟩⟩

lemma dot_smul_left (r : ℝ) (a b : E3) : dot (fun k => r * a k) b = r * dot a b := by
  simp only [dot, Finset.mul_sum, mul_assoc]

/-- The diffusive flux `b ∇a` has no normal component on the boundary. -/
lemma Geometry.scalar_noFlux (Γ : Geometry) {a b : E3 → ℝ} (ha : Γ.ScalarCondition a)
    (hb : Γ.ScalarCondition b) : Γ.OnBoundary fun n x => b x * dot (grad a x) n = 0 := by
  cases Γ with
  | box L hL => trivial
  | layer plates side H hH =>
    have h1 : ∀ y ∈ side.base, b (atHeight y 0) * dot (grad a (atHeight y 0)) (vert 1) = 0 ∧
        b (atHeight y H) * dot (grad a (atHeight y H)) (vert 1) = 0 := by
      intro y hy
      have h2 := ha.2.1 y hy
      have h3 := hb.2.1 y hy
      cases plates with
      | dirichlet => exact ⟨by rw [h3.1, zero_mul], by rw [h3.2, zero_mul]⟩
      | neumann =>
        simp only [dot_vert, mul_one, grad]
        exact ⟨by rw [h2.1, mul_zero], by rw [h2.2, mul_zero]⟩
    cases side with
    | periodic ℓ hℓ => exact ⟨h1, trivial⟩
    | walls S =>
      have h2 : ∀ᵐ y ∂S.arc, ∀ z ∈ Icc 0 H,
          dot (grad a (atHeight y z)) ![S.normal y 0, S.normal y 1, 0] = 0 := ha.2.2
      refine ⟨h1, h2.mono fun y hy z hz => ?_⟩
      show b (atHeight y z) * dot (grad a (atHeight y z)) ![S.normal y 0, S.normal y 1, 0] = 0
      rw [hy z hz, mul_zero]

/-! ### Rules for partial derivatives -/

lemma pd_add {a b : E3 → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (k : Fin 3) (x : E3) :
    pd k (fun y => a y + b y) x = pd k a x + pd k b x := by
  have h := ((ha.differentiable one_ne_zero x).hasFDerivAt.add
    (hb.differentiable one_ne_zero x).hasFDerivAt).fderiv
  simp only [pd]
  rw [show (fun y => a y + b y) = a + b from rfl, h]
  simp

lemma pd_sub {a b : E3 → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (k : Fin 3) (x : E3) :
    pd k (fun y => a y - b y) x = pd k a x - pd k b x := by
  have h := ((ha.differentiable one_ne_zero x).hasFDerivAt.sub
    (hb.differentiable one_ne_zero x).hasFDerivAt).fderiv
  simp only [pd]
  rw [show (fun y => a y - b y) = a - b from rfl, h]
  simp

lemma pd_const_mul (r : ℝ) {a : E3 → ℝ} (ha : ContDiff ℝ 1 a) (k : Fin 3) (x : E3) :
    pd k (fun y => r * a y) x = r * pd k a x := by
  have h := ((ha.differentiable one_ne_zero x).hasFDerivAt.const_mul r).fderiv
  simp only [pd]
  rw [h]
  simp

/-- `∇ · (φ V) = φ ∇ · V + V · ∇φ`. -/
lemma dvg_smul {φ : E3 → ℝ} {V : E3 → E3} (hφ : ContDiff ℝ 1 φ) (hV : ContDiff ℝ 1 V) (x : E3) :
    dvg (fun y k => φ y * V y k) x = φ x * dvg V x + dot (V x) (grad φ x) := by
  simp only [dvg, dot, grad, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => pd_mul hφ (contDiff_pi.1 hV k) k x

lemma pd_contDiff {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (k : Fin 3) : ContDiff ℝ 1 (pd k f) :=
  (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

/-! ### Budgets -/

/-- If `∂ₜe = Z + q` in the region and `Z` has integral zero, then `Δ_T(e) = ⟨q⟩_T`. -/
lemma budget {Ω : Set E3} (hΩ : IsCompact Ω) {e q Z : ℝ → E3 → ℝ}
    (he : ContDiff ℝ 1 (fun p : ℝ × E3 => e p.1 p.2))
    (hq : Continuous (fun p : ℝ × E3 => q p.1 p.2)) {t₀ T : ℝ} (hT : 0 ≤ T)
    (hZ : ∀ t ∈ Icc t₀ (t₀ + T), IntegrableOn (Z t) Ω)
    (hZ0 : ∀ t ∈ Icc t₀ (t₀ + T), ∫ x in Ω, Z t x = 0)
    (h : ∀ t ∈ Icc t₀ (t₀ + T), ∀ x ∈ Ω, deriv (fun s => e s x) t = Z t x + q t x) :
    drift Ω t₀ T e = stAvg Ω t₀ T q := by
  refine drift_eq_stAvg hΩ he hT fun t ht => ?_
  rw [setIntegral_congr_fun hΩ.measurableSet fun x hx => h t ht x hx,
    integral_add (hZ t ht) (slice_integrable hΩ hq t), hZ0 t ht, zero_add]

namespace Flow

variable {M : ℕ} (F : Flow M)

section Smooth

variable {F} {J : Set ℝ} (hF : F.SolvesOn J)
include hF

lemma SolvesOn.u_comp (k : Fin 3) : ContDiff ℝ 1 (fun p : ℝ × E3 => F.u p.1 p.2 k) :=
  contDiff_pi.1 hF.u_smooth k

lemma SolvesOn.c_one (i : Fin M) : ContDiff ℝ 1 (fun p : ℝ × E3 => F.c i p.1 p.2) :=
  (hF.c_smooth i).of_le one_le_two

lemma SolvesOn.flux_continuous (i : Fin M) (k : Fin 3) :
    Continuous (fun p : ℝ × E3 => F.u p.1 p.2 k * F.c i p.1 p.2) :=
  (hF.u_comp k).continuous.mul (hF.c_one i).continuous

lemma SolvesOn.pd_joint (i : Fin M) (k : Fin 3) :
    ContDiff ℝ 1 (fun p : ℝ × E3 => pd k (F.c i p.1) p.2) :=
  pd_joint_contDiff (hF.c_smooth i) (by norm_num) k

lemma SolvesOn.grad_continuous (i j : Fin M) :
    Continuous (fun p : ℝ × E3 => dot (grad (F.c i p.1) p.2) (grad (F.c j p.1) p.2)) :=
  continuous_finsetSum _ fun k _ => (hF.pd_joint i k).continuous.mul (hF.pd_joint j k).continuous

end Smooth

/-- **Lemma 1**, cross-variance balance on a finite window. -/
theorem balance {T : ℝ} (hT : 0 < T) (hF : F.SolvesOn (Icc F.t₀ (F.t₀ + T))) (i j : Fin M) :
    drift F.geo.region F.t₀ T (fun t x => F.c i t x * F.c j t x)
      + dot (F.g i) (fun k => stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c j t x)
      + dot (F.g j) (fun k => stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c i t x)
      = -(F.κ i + F.κ j) *
        stAvg F.geo.region F.t₀ T fun t x => dot (grad (F.c i t) x) (grad (F.c j t) x) := by
  have hΩ := F.geo.region_compact
  -- the flux whose divergence integrates to zero
  let V : ℝ → E3 → E3 := fun t y k => F.κ i * (F.c j t y * pd k (F.c i t) y)
    + F.κ j * (F.c i t y * pd k (F.c j t) y) - F.c i t y * F.c j t y * F.u t y k
  let q : ℝ → E3 → ℝ := fun t x => -(F.κ i + F.κ j) * dot (grad (F.c i t) x) (grad (F.c j t) x)
    - (∑ k, F.g i k * (F.u t x k * F.c j t x)) - ∑ k, F.g j k * (F.u t x k * F.c i t x)
  have cS : ∀ m n : Fin M, Continuous (fun p : ℝ × E3 =>
      ∑ k, F.g m k * (F.u p.1 p.2 k * F.c n p.1 p.2)) := fun m n =>
    continuous_finsetSum _ fun k _ => continuous_const.mul (hF.flux_continuous n k)
  have cG : Continuous (fun p : ℝ × E3 =>
      -(F.κ i + F.κ j) * dot (grad (F.c i p.1) p.2) (grad (F.c j p.1) p.2)) :=
    continuous_const.mul (hF.grad_continuous i j)
  have sc : ∀ (m : Fin M) t, ContDiff ℝ 2 (F.c m t) := fun m t => slice_contDiff (hF.c_smooth m) t
  have sc1 : ∀ (m : Fin M) t, ContDiff ℝ 1 (F.c m t) := fun m t => (sc m t).of_le one_le_two
  have su : ∀ t (k : Fin 3), ContDiff ℝ 1 (fun y => F.u t y k) := fun t k =>
    slice_contDiff (f := fun t y => F.u t y k) (hF.u_comp k) t
  have sV : ∀ t, ContDiff ℝ 1 (V t) := fun t => contDiff_pi.2 fun k =>
    ((contDiff_const.mul ((sc1 j t).mul (pd_contDiff (sc i t) k))).add
      (contDiff_const.mul ((sc1 i t).mul (pd_contDiff (sc j t) k)))).sub
      (((sc1 i t).mul (sc1 j t)).mul (su t k))
  have h := budget (t₀ := F.t₀) hΩ (e := fun t x => F.c i t x * F.c j t x) (q := q)
    (Z := fun t => dvg (V t)) ((hF.c_one i).mul (hF.c_one j)) ((cG.sub (cS i j)).sub (cS j i))
    hT.le (fun t _ => (dvg_continuous (sV t)).continuousOn.integrableOn_compact hΩ)
    (fun t ht => ?_) (fun t ht x hx => ?_)
  · -- rewrite the averages
    have h2 : stAvg F.geo.region F.t₀ T q
        = -(F.κ i + F.κ j) *
            stAvg F.geo.region F.t₀ T (fun t x => dot (grad (F.c i t) x) (grad (F.c j t) x))
          - (∑ k, F.g i k * stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c j t x)
          - ∑ k, F.g j k * stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c i t x := by
      rw [stAvg_sub hΩ (cG.sub (cS i j)) (cS j i), stAvg_sub hΩ cG (cS i j), stAvg_const_mul,
        stAvg_sum _ hΩ fun k => continuous_const.mul (hF.flux_continuous j k),
        stAvg_sum _ hΩ fun k => continuous_const.mul (hF.flux_continuous i k)]
      simp only [stAvg_const_mul]
    rw [h, h2]
    simp only [dot]
    ring
  · -- no flux through the boundary
    have bi := hF.c_boundary i t ht
    have bj := hF.c_boundary j t ht
    have bu := hF.u_boundary t ht
    refine F.geo.integral_dvg_eq_zero (sV t) ?_ ?_
    · have pi := bi.1
      have pj := bj.1
      have pu := bu.1
      have pi' := fun k => F.geo.periodic_pd pi k
      have pj' := fun k => F.geo.periodic_pd pj k
      simp only [Geometry.periodic_iff] at pi pj pu pi' pj' ⊢
      intro v hv x
      funext k
      simp only [V, pi v hv x, pj v hv x, pu v hv x, pi' k v hv x, pj' k v hv x]
    · refine (((F.geo.scalar_noFlux bi bj).and (F.geo.scalar_noFlux bj bi)).and bu.2).mono ?_
      rintro n x ⟨⟨h1, h2⟩, h3⟩
      simp only [dot, grad, Fin.sum_univ_three, V] at h1 h2 h3 ⊢
      linear_combination F.κ i * h1 + F.κ j * h2 - F.c i t x * F.c j t x * h3
  · -- the pointwise identity
    have e1 := hF.equation i t ht x hx
    have e2 := hF.equation j t ht x hx
    have e3 := hF.div_free t ht x hx
    have di := deriv_eq_joint (hF.c_one i) t x
    have dj := deriv_eq_joint (hF.c_one j) t x
    have dprod : deriv (fun s => F.c i s x * F.c j s x) t
        = deriv (fun s => F.c i s x) t * F.c j t x + F.c i t x * deriv (fun s => F.c j s x) t := by
      rw [di.deriv, dj.deriv]; exact (di.mul dj).deriv
    have dV : ∀ k, pd k (fun y => V t y k) x
        = F.κ i * (F.c j t x * pd k (pd k (F.c i t)) x + pd k (F.c i t) x * pd k (F.c j t) x)
          + F.κ j * (F.c i t x * pd k (pd k (F.c j t)) x + pd k (F.c j t) x * pd k (F.c i t) x)
          - (F.c i t x * F.c j t x * pd k (fun y => F.u t y k) x + F.u t x k *
            (F.c i t x * pd k (F.c j t) x + F.c j t x * pd k (F.c i t) x)) := fun k => by
      have c1 := (sc1 j t).mul (pd_contDiff (sc i t) k)
      have c2 := (sc1 i t).mul (pd_contDiff (sc j t) k)
      rw [pd_sub ((contDiff_const.mul c1).add (contDiff_const.mul c2))
        (((sc1 i t).mul (sc1 j t)).mul (su t k)), pd_add (contDiff_const.mul c1)
        (contDiff_const.mul c2), pd_const_mul _ c1, pd_const_mul _ c2,
        pd_mul (sc1 j t) (pd_contDiff (sc i t) k), pd_mul (sc1 i t) (pd_contDiff (sc j t) k),
        pd_mul ((sc1 i t).mul (sc1 j t)) (su t k), pd_mul (sc1 i t) (sc1 j t)]
    show deriv (fun s => F.c i s x * F.c j s x) t = dvg (V t) x + q t x
    rw [dprod]
    simp only [dvg, dV, q]
    simp only [lap, dvg, dot, grad, Fin.sum_univ_three] at e1 e2 e3 ⊢
    linear_combination F.c j t x * e1 + F.c i t x * e2 + F.c i t x * F.c j t x * e3

/-! ### Long-time averages -/

lemma SolvesOn.mono {F : Flow M} {J J' : Set ℝ} (hF : F.SolvesOn J) (h : J' ⊆ J) :
    F.SolvesOn J' :=
  ⟨hF.κ_pos, hF.u_smooth, hF.c_smooth, fun t ht => hF.div_free t (h ht),
    fun t ht => hF.u_boundary t (h ht), fun i t ht => hF.c_boundary i t (h ht),
    fun i t ht => hF.equation i t (h ht)⟩

variable {F}

lemma Stationary.flux_tendsto (hS : F.Stationary) (i : Fin M) (k : Fin 3) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c i t x) atTop
      (𝓝 (F.flux i k)) :=
  tendsto_nhds_limUnder (hS.flux_converges i k)

/-- The drift of `cᵢ cⱼ` vanishes in the long-time limit, by the uniform `L²` bounds. -/
lemma Stationary.drift_tendsto (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (i j : Fin M) :
    Tendsto (fun T => drift F.geo.region F.t₀ T fun t x => F.c i t x * F.c j t x) atTop (𝓝 0) := by
  obtain ⟨Ci, hCi⟩ := hS.bounded i
  obtain ⟨Cj, hCj⟩ := hS.bounded j
  have hΩ := F.geo.region_compact
  have sq : ∀ (m : Fin M) t, IntegrableOn (fun x => F.c m t x ^ 2) F.geo.region := fun m t =>
    slice_integrable hΩ (f := fun t x => F.c m t x ^ 2) ((hF.c_one m).continuous.pow 2) t
  have pr : ∀ t, IntegrableOn (fun x => F.c i t x * F.c j t x) F.geo.region := fun t =>
    slice_integrable hΩ (f := fun t x => F.c i t x * F.c j t x)
      ((hF.c_one i).continuous.mul (hF.c_one j).continuous) t
  refine drift_tendsto_zero (C := (Ci + Cj) / 2) hΩ
    ((hF.c_one i).continuous.mul (hF.c_one j).continuous) fun t ht => ?_
  have h1 : ∫ x in F.geo.region, (F.c i t x ^ 2 + F.c j t x ^ 2) / 2
      = ((∫ x in F.geo.region, F.c i t x ^ 2) + ∫ x in F.geo.region, F.c j t x ^ 2) / 2 := by
    rw [integral_div, integral_add (sq i t) (sq j t)]
  have h2 : |∫ x in F.geo.region, F.c i t x * F.c j t x|
      ≤ ∫ x in F.geo.region, (F.c i t x ^ 2 + F.c j t x ^ 2) / 2 := by
    refine (abs_integral_le_integral_abs).trans
      (integral_mono (pr t).abs (((sq i t).add (sq j t)).div_const 2) fun x => ?_)
    show |F.c i t x * F.c j t x| ≤ (F.c i t x ^ 2 + F.c j t x ^ 2) / 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (F.c i t x + F.c j t x), sq_nonneg (F.c i t x - F.c j t x)]
  linarith [hCi t ht, hCj t ht]

/-- The averages of `∇cᵢ · ∇cⱼ` converge for a stationary flow. This is proved, not assumed. -/
theorem gradCorr_tendsto (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (i j : Fin M) :
    Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (F.c i t) x) (grad (F.c j t) x)) atTop (𝓝 (F.gradCorr i j)) ∧
    -dot (F.g i) (F.flux j) - dot (F.g j) (F.flux i) = (F.κ i + F.κ j) * F.gradCorr i j := by
  have hκ : 0 < F.κ i + F.κ j := add_pos (hF.κ_pos i) (hF.κ_pos j)
  have fl : ∀ m n : Fin M, Tendsto (fun T => dot (F.g m)
      (fun k => stAvg F.geo.region F.t₀ T fun t x => F.u t x k * F.c n t x)) atTop
      (𝓝 (dot (F.g m) (F.flux n))) := fun m n =>
    tendsto_finsetSum _ fun k _ => (hS.flux_tendsto n k).const_mul _
  have h1 := (((hS.drift_tendsto hF i j).add (fl i j)).add (fl j i)).const_mul
    (-(F.κ i + F.κ j)⁻¹)
  have h2 : Tendsto (fun T => stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (F.c i t) x) (grad (F.c j t) x)) atTop
      (𝓝 (-(F.κ i + F.κ j)⁻¹ * (0 + dot (F.g i) (F.flux j) + dot (F.g j) (F.flux i)))) := by
    refine h1.congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
    show -(F.κ i + F.κ j)⁻¹ * _ = _
    rw [F.balance hT (hF.mono Icc_subset_Ici_self) i j]
    field_simp
  have h3 : F.gradCorr i j
      = -(F.κ i + F.κ j)⁻¹ * (0 + dot (F.g i) (F.flux j) + dot (F.g j) (F.flux i)) :=
    h2.limUnder_eq
  refine ⟨h3 ▸ h2, ?_⟩
  rw [h3]
  field_simp
  ring

/-- The matrix `⟨∇cᵢ · ∇cⱼ⟩` is positive semidefinite. -/
theorem gradCorr_psd (hF : F.SolvesOn (Ici F.t₀)) (hS : F.Stationary) (v : Fin M → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * F.gradCorr i j := by
  have hΩ := F.geo.region_compact
  have h1 : Tendsto (fun T => ∑ i, ∑ j, v i * v j * stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (F.c i t) x) (grad (F.c j t) x)) atTop
      (𝓝 (∑ i, ∑ j, v i * v j * F.gradCorr i j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (gradCorr_tendsto hF hS i j).1.const_mul _
  refine ge_of_tendsto h1 ((eventually_ge_atTop 0).mono fun T hT => ?_)
  have cij : ∀ i j : Fin M, Continuous (fun p : ℝ × E3 =>
      v i * v j * dot (grad (F.c i p.1) p.2) (grad (F.c j p.1) p.2)) := fun i j =>
    continuous_const.mul (hF.grad_continuous i j)
  have h2 : (∑ i, ∑ j, v i * v j * stAvg F.geo.region F.t₀ T fun t x =>
      dot (grad (F.c i t) x) (grad (F.c j t) x))
      = stAvg F.geo.region F.t₀ T fun t x =>
        ∑ i, ∑ j, v i * v j * dot (grad (F.c i t) x) (grad (F.c j t) x) := by
    rw [stAvg_sum _ hΩ fun i => continuous_finsetSum _ fun j _ => cij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stAvg_sum _ hΩ fun j => cij i j]
    exact Finset.sum_congr rfl fun j _ => (stAvg_const_mul _).symm
  rw [h2]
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

end Flow

end MixingLaw
