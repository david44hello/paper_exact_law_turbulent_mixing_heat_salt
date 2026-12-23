/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.VarianceBalance

@[expose] public section

/-!
# Identities of vector calculus for the energy budget
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

/-- Second partial derivatives commute. -/
lemma pd_comm {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : E3) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h : ∀ v w : E3, fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  show fderiv ℝ (fun y => fderiv ℝ f y _) x _ = fderiv ℝ (fun y => fderiv ℝ f y _) x _
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

lemma pd_sum {f : Fin 3 → E3 → ℝ} (hf : ∀ i, ContDiff ℝ 1 (f i)) (k : Fin 3) (x : E3) :
    pd k (fun y => ∑ i, f i y) x = ∑ i, pd k (f i) x := by
  simp only [Fin.sum_univ_three]
  rw [pd_add ((hf 0).add (hf 1)) (hf 2), pd_add (hf 0) (hf 1)]

lemma pd_div_two {a : E3 → ℝ} (ha : ContDiff ℝ 1 a) (k : Fin 3) (x : E3) :
    pd k (fun y => a y / 2) x = pd k a x / 2 := by
  have h := pd_const_mul (1 / 2) ha k x
  rw [show (fun y => a y / 2) = fun y => 1 / 2 * a y from funext fun y => by ring, h]
  ring

variable {u E B : E3 → E3}

lemma dvg_contDiff (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (dvg u) :=
  ContDiff.sum fun k _ => pd_contDiff (contDiff_pi.1 hu k) k

lemma curl_contDiff (hB : ContDiff ℝ 2 B) : ContDiff ℝ 1 (curl B) := by
  have h : ∀ i k, ContDiff ℝ 1 (pd k fun y => B y i) := fun i k =>
    pd_contDiff (contDiff_pi.1 hB i) k
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (h 2 1).sub (h 1 2)
  · exact (h 0 2).sub (h 2 0)
  · exact (h 1 0).sub (h 0 1)

lemma cross_contDiff (hE : ContDiff ℝ 1 E) (hB : ContDiff ℝ 1 B) :
    ContDiff ℝ 1 fun y => cross (E y) (B y) := by
  have e := contDiff_pi.1 hE
  have b := contDiff_pi.1 hB
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact ((e 1).mul (b 2)).sub ((e 2).mul (b 1))
  · exact ((e 2).mul (b 0)).sub ((e 0).mul (b 2))
  · exact ((e 0).mul (b 1)).sub ((e 1).mul (b 0))

lemma strain_contDiff (hu : ContDiff ℝ 2 u) (i j : Fin 3) :
    ContDiff ℝ 1 fun y => strain u y i j :=
  ((pd_contDiff (contDiff_pi.1 hu i) j).add (pd_contDiff (contDiff_pi.1 hu j) i)).div_const 2

/-- `∇ · (E × B) = B · ∇ × E - E · ∇ × B`. -/
lemma dvg_cross (hE : ContDiff ℝ 1 E) (hB : ContDiff ℝ 1 B) (x : E3) :
    dvg (fun y => cross (E y) (B y)) x = dot (B x) (curl E x) - dot (E x) (curl B x) := by
  have e := contDiff_pi.1 hE
  have b := contDiff_pi.1 hB
  have h : ∀ i j k : Fin 3, pd k (fun y => E y i * B y j - E y j * B y i) x
      = (E x i * pd k (fun y => B y j) x + B x j * pd k (fun y => E y i) x)
        - (E x j * pd k (fun y => B y i) x + B x i * pd k (fun y => E y j) x) := fun i j k => by
    rw [pd_sub ((e i).mul (b j)) ((e j).mul (b i)), pd_mul (e i) (b j), pd_mul (e j) (b i)]
  have h0 : pd 0 (fun y => cross (E y) (B y) 0) x = _ := h 1 2 0
  have h1 : pd 1 (fun y => cross (E y) (B y) 1) x = _ := h 2 0 1
  have h2 : pd 2 (fun y => cross (E y) (B y) 2) x = _ := h 0 1 2
  simp only [dvg, Fin.sum_univ_three, h0, h1, h2]
  simp only [dot, curl, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- `∇ × (∇ × B) = ∇(∇ · B) - ∇²B`. -/
lemma curl_curl (hB : ContDiff ℝ 2 B) (x : E3) (i : Fin 3) :
    curl (curl B) x i = pd i (dvg B) x - lap (fun y => B y i) x := by
  have b := contDiff_pi.1 hB
  have h : ∀ i k, ContDiff ℝ 1 (pd k fun y => B y i) := fun i k => pd_contDiff (b i) k
  have hs : ∀ i j k l m : Fin 3, pd m (fun y => pd k (fun y => B y i) y - pd l (fun y => B y j) y) x
      = pd m (pd k fun y => B y i) x - pd m (pd l fun y => B y j) x := fun i j k l m =>
    pd_sub (h i k) (h j l) m x
  have hd : pd i (dvg B) x = ∑ k, pd i (pd k fun y => B y k) x :=
    pd_sum (f := fun k => pd k fun y => B y k) (fun k => h k k) i x
  rw [hd]
  simp only [lap, Fin.sum_univ_three]
  fin_cases i
  · show pd 1 (fun y => pd 0 (fun y => B y 1) y - pd 1 (fun y => B y 0) y) x
      - pd 2 (fun y => pd 2 (fun y => B y 0) y - pd 0 (fun y => B y 2) y) x = _
    rw [hs, hs]
    simp only [Fin.zero_eta, pd_comm (b 1) 1 0, pd_comm (b 2) 2 0]
    ring
  · show pd 2 (fun y => pd 1 (fun y => B y 2) y - pd 2 (fun y => B y 1) y) x
      - pd 0 (fun y => pd 0 (fun y => B y 1) y - pd 1 (fun y => B y 0) y) x = _
    rw [hs, hs]
    simp only [Fin.mk_one, pd_comm (b 0) 0 1, pd_comm (b 2) 2 1]
    ring
  · show pd 0 (fun y => pd 2 (fun y => B y 0) y - pd 0 (fun y => B y 2) y) x
      - pd 1 (fun y => pd 1 (fun y => B y 2) y - pd 2 (fun y => B y 1) y) x = _
    rw [hs, hs]
    simp only [Fin.reduceFinMk, pd_comm (b 0) 0 2, pd_comm (b 1) 1 2]
    ring

/-- `2 ∇ · (S u) = u · ∇²u + u · ∇(∇ · u) + 2 |S|²`. -/
lemma dvg_strain (hu : ContDiff ℝ 2 u) (x : E3) :
    2 * dvg (fun y k => ∑ i, strain u y i k * u y i) x
      = dot (u x) (fun i => lap (fun y => u y i) x) + dot (u x) (grad (dvg u) x)
        + 2 * strainSq u x := by
  have c := contDiff_pi.1 hu
  have c1 : ∀ i, ContDiff ℝ 1 fun y => u y i := fun i => (c i).of_le one_le_two
  have h : ∀ i k, ContDiff ℝ 1 (pd k fun y => u y i) := fun i k => pd_contDiff (c i) k
  have hs : ∀ i k, pd k (fun y => strain u y i k) x
      = (pd k (pd k fun y => u y i) x + pd i (pd k fun y => u y k) x) / 2 := fun i k => by
    show pd k (fun y => (pd k (fun y => u y i) y + pd i (fun y => u y k) y) / 2) x = _
    rw [pd_div_two ((h i k).add (h k i)), pd_add (h i k) (h k i), pd_comm (c k) k i]
  have hk : ∀ k, pd k (fun y => ∑ i, strain u y i k * u y i) x
      = ∑ i, (strain u x i k * pd k (fun y => u y i) x
        + u x i * ((pd k (pd k fun y => u y i) x + pd i (pd k fun y => u y k) x) / 2)) :=
    fun k => by
      rw [pd_sum fun i => (strain_contDiff hu i k).mul (c1 i)]
      exact Finset.sum_congr rfl fun i _ => by rw [pd_mul (strain_contDiff hu i k) (c1 i), hs]
  have hd : ∀ i, pd i (dvg u) x = ∑ k, pd i (pd k fun y => u y k) x := fun i =>
    pd_sum (f := fun k => pd k fun y => u y k) (fun k => h k k) i x
  simp only [dvg, hk, dot, grad, lap, strainSq] at hd ⊢
  simp only [hd, strain, Fin.sum_univ_three]
  ring

end MixingLaw
