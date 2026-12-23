/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MixingLaw.Proofs.EnergyBudget
public import MixingLaw.Proofs.Gram

@[expose] public section

/-!
# Double-diffusive flows: positivity, flux ratios, squeeze pinch and flux floor
-/

open MeasureTheory Set Filter Topology

namespace MixingLaw

namespace DoubleDiffusion

variable {D : DoubleDiffusion}

lemma flow_vertical (hT : D.GT ≠ 0) (hS : D.GS ≠ 0) : D.flow.Vertical := by
  intro i
  fin_cases i
  · exact ⟨rfl, hT⟩
  · exact ⟨rfl, hS⟩

/-- `ε_tot = g (β G_S K_S - α G_T K_T)`. -/
theorem budget_K (h : D.Solves) (hS : D.Stationary) (hT0 : D.GT ≠ 0) (hS0 : D.GS ≠ 0) :
    D.εtot = D.gr * (D.β * D.GS * D.KS - D.α * D.GT * D.KT) := by
  have hV := flow_vertical hT0 hS0
  have e0 : D.flow.flux 0 2 = -(D.GT * D.KT) := Flow.flux_eq hV 0
  have e1 : D.flow.flux 1 2 = -(D.GS * D.KS) := Flow.flux_eq hV 1
  rw [(D.energy_budget h hS).2, e0, e1]
  ring

lemma flow_kernel (h : D.Solves) (hS : D.Stationary) (hT0 : D.GT ≠ 0) (hS0 : D.GS ≠ 0) :
    (kernelMatrix D.flow.κ D.flow.K).PosSemidef :=
  Flow.kernel_posSemidef h.scalars hS.scalars (flow_vertical hT0 hS0)

/-- Positive dissipation forces both diffusivities to be positive, and `τ ≤ K_S / K_T ≤ 1/τ`. -/
theorem K_pos (h : D.Solves) (hS : D.Stationary) (hT0 : D.GT ≠ 0) (hS0 : D.GS ≠ 0)
    (hε : 0 < D.εtot) : 0 < D.KT ∧ 0 < D.KS ∧ D.τ ≤ D.KS / D.KT ∧ D.KS / D.KT ≤ 1 / D.τ := by
  have hκ := h.scalars.κ_pos
  have hA := flow_kernel h hS hT0 hS0
  have hb := budget_K h hS hT0 hS0
  have nT : 0 ≤ D.KT := kernel_nonneg hκ hA 0
  have nS : 0 ≤ D.KS := kernel_nonneg hκ hA 1
  have pT : 0 < D.KT := by
    refine lt_of_le_of_ne nT fun h0 => ?_
    have h1 : D.KS = 0 := kernel_zero hκ hA (i := 0) h0.symm 1
    rw [hb, h1, ← h0] at hε
    simp at hε
  have pS : 0 < D.KS := by
    refine lt_of_le_of_ne nS fun h0 => ?_
    have h1 : D.KT = 0 := kernel_zero hκ hA (i := 1) h0.symm 0
    exact pT.ne' h1
  have he := kernel_envelope hκ hA (i := 0) (j := 1) h.κS_lt.le pT pS
  refine ⟨pT, pS, he.1, he.2.trans_eq ?_⟩
  show D.κT / D.κS = 1 / (D.κS / D.κT)
  rw [one_div_div]

lemma τ_pos (h : D.Solves) : 0 < D.τ := div_pos h.κS_pos (h.κS_pos.trans h.κS_lt)

lemma τ_lt (h : D.Solves) : D.τ < 1 := (div_lt_one (h.κS_pos.trans h.κS_lt)).2 h.κS_lt

/-- The basic inequalities of a salt-fingering state. -/
theorem SaltFingering.core (h : D.SaltFingering) :
    0 < D.KT ∧ 0 < D.KS ∧ D.Rρ < D.KS / D.KT ∧ D.KS / D.KT ≤ 1 / D.τ := by
  obtain ⟨pT, pS, -, h2⟩ := K_pos h.solves h.stationary h.GT_pos.ne' h.GS_pos.ne' h.dissipating
  refine ⟨pT, pS, ?_, h2⟩
  have hb := budget_K h.solves h.stationary h.GT_pos.ne' h.GS_pos.ne'
  have hε := h.dissipating
  rw [hb] at hε
  have h3 := (pos_iff_pos_of_mul_pos hε).1 h.solves.gr_pos
  have h4 : 0 < D.β * D.GS := mul_pos h.solves.β_pos h.GS_pos
  rw [Rρ, div_lt_div_iff₀ h4 pT]
  linarith

/-- `τ R_ρ ≤ γ < 1`. -/
theorem SaltFingering.γ_bounds (h : D.SaltFingering) : D.τ * D.Rρ ≤ D.γSF ∧ D.γSF < 1 := by
  obtain ⟨pT, pS, h1, h2⟩ := h.core
  have hR : 0 < D.Rρ := one_pos.trans h.Rρ_gt
  have hτ := τ_pos h.solves
  rw [div_le_div_iff₀ pT hτ] at h2
  rw [lt_div_iff₀ pT] at h1
  constructor
  · rw [γSF, le_div_iff₀ pS]
    nlinarith
  · rw [γSF, div_lt_one pS]
    exact h1

theorem SaltFingering.Rρ_lt (h : D.SaltFingering) : D.Rρ < 1 / D.τ :=
  h.core.2.2.1.trans_le h.core.2.2.2

/-- `𝓑_T = α g G_T K_T`. -/
theorem BT_eq (hT0 : D.GT ≠ 0) (hS0 : D.GS ≠ 0) : D.BT = D.α * D.gr * D.GT * D.KT := by
  have e0 : D.flow.flux 0 2 = -(D.GT * D.KT) := Flow.flux_eq (flow_vertical hT0 hS0) 0
  show -(D.α * D.gr * D.flow.flux 0 2) = _
  rw [e0]; ring

/-- `Γ = γ / (1 - γ)`. -/
theorem SaltFingering.Γ_eq (h : D.SaltFingering) : D.ΓSF = D.γSF / (1 - D.γSF) := by
  obtain ⟨pT, pS, h1, -⟩ := h.core
  have h4 : 0 < D.β * D.GS := mul_pos h.solves.β_pos h.GS_pos
  have hg := h.solves.gr_pos
  have hε := h.dissipating
  have hγ := h.γ_bounds.2
  rw [budget_K h.solves h.stationary h.GT_pos.ne' h.GS_pos.ne'] at hε
  have h5 := (pos_iff_pos_of_mul_pos hε).1 hg
  have e1 : D.γSF = D.α * D.GT * D.KT / (D.β * D.GS * D.KS) := by
    rw [γSF, Rρ]; field_simp
  have h6 : 0 < D.β * D.GS * D.KS := mul_pos h4 pS
  have h7 : 1 - D.γSF = (D.β * D.GS * D.KS - D.α * D.GT * D.KT) / (D.β * D.GS * D.KS) := by
    rw [e1, sub_div, div_self h6.ne']
  rw [ΓSF, BT_eq h.GT_pos.ne' h.GS_pos.ne',
    budget_K h.solves h.stationary h.GT_pos.ne' h.GS_pos.ne', h7, e1, div_div_div_cancel_right₀
      h6.ne', mul_assoc D.α, mul_comm D.gr, mul_assoc, mul_assoc]
  rw [div_eq_div_iff (mul_pos hg h5).ne' h5.ne']
  ring

lemma ratio_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : a / (1 - a) ≤ b / (1 - b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `Γ ≥ τ R_ρ / (1 - τ R_ρ)`. -/
theorem SaltFingering.Γ_floor (h : D.SaltFingering) :
    D.τ * D.Rρ / (1 - D.τ * D.Rρ) ≤ D.ΓSF := by
  rw [h.Γ_eq]
  exact ratio_mono h.γ_bounds.1 h.γ_bounds.2

/-- `Γ > 1/5` when `τ R_ρ > 1/6`. -/
theorem SaltFingering.Γ_gt (h : D.SaltFingering) (h6 : 1 / 6 < D.τ * D.Rρ) : 1 / 5 < D.ΓSF := by
  refine lt_of_lt_of_le ?_ h.Γ_floor
  have h1 := h.γ_bounds.1.trans_lt h.γ_bounds.2
  rw [lt_div_iff₀ (by linarith)]
  linarith

end DoubleDiffusion

/-! ### Branches -/

section Branch

variable {τ : ℝ} {A : Set ℝ} {st : ℝ → DoubleDiffusion}

lemma SaltFingerBranch.bounds (h : SaltFingerBranch τ A st) {R : ℝ} (hR : R ∈ A) :
    1 < R ∧ R < 1 / τ ∧ 0 < τ ∧ τ * R ≤ (st R).γSF ∧ (st R).γSF < 1 := by
  obtain ⟨h1, h2, h3⟩ := h R hR
  have b := h1.γ_bounds
  have r := h1.Rρ_lt
  have s := h1.Rρ_gt
  have p := DoubleDiffusion.τ_pos h1.solves
  rw [h2, h3] at b
  rw [h2, h3] at r
  rw [h2] at s
  rw [h3] at p
  exact ⟨s, r, p, b⟩

lemma SaltFingerBranch.tendsto_one (h : SaltFingerBranch τ A st) :
    Tendsto (fun R => (st R).γSF) (𝓝[A] (1 / τ)) (𝓝[<] 1) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨R₀, hR₀⟩
  · simp
  have hτ := (h.bounds hR₀).2.2.1
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun R => τ * R) (𝓝[A] (1 / τ)) (𝓝 1) := by
      have h2 : Tendsto (fun R => τ * R) (𝓝 (1 / τ)) (𝓝 (τ * (1 / τ))) :=
        tendsto_id.const_mul τ
      rw [mul_one_div_cancel hτ.ne'] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · exact eventually_mem_nhdsWithin.mono fun R hR => (h.bounds hR).2.2.2.1
    · exact eventually_mem_nhdsWithin.mono fun R hR => (h.bounds hR).2.2.2.2.le
  · exact eventually_mem_nhdsWithin.mono fun R hR => (h.bounds hR).2.2.2.2

lemma SaltFingerBranch.not_antitone (h : SaltFingerBranch τ A st) (hc : 1 / τ ∈ closure A) :
    ¬ AntitoneOn (fun R => (st R).γSF) A := by
  intro ha
  have : (𝓝[A] (1 / τ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hc
  obtain ⟨R₀, hR₀⟩ : A.Nonempty := closure_nonempty_iff.1 ⟨_, hc⟩
  have b := h.bounds hR₀
  have h1 : ∀ᶠ R in 𝓝[A] (1 / τ), (st R).γSF ≤ (st R₀).γSF := by
    have h2 : ∀ᶠ R in 𝓝[A] (1 / τ), R₀ < R :=
      nhdsWithin_le_nhds (lt_mem_nhds b.2.1)
    exact (h2.and eventually_mem_nhdsWithin).mono fun R hR => ha hR₀ hR.2 hR.1.le
  have h3 := le_of_tendsto (h.tendsto_one.mono_right nhdsWithin_le_nhds) h1
  linarith [b.2.2.2.2]

lemma SaltFingerBranch.minimizer (h : SaltFingerBranch τ A st) {R₀ R₁ : ℝ} (h01 : R₀ < R₁)
    (h1 : R₁ < 1 / τ) (hA : Ico R₀ (1 / τ) ⊆ A)
    (hc : ContinuousOn (fun R => (st R).γSF) (Ico R₀ (1 / τ)))
    (hd : (st R₁).γSF < (st R₀).γSF) :
    ∃ R₂ ∈ Ioo R₁ (1 / τ), ∃ Rm ∈ Ioo R₀ R₂, IsMinOn (fun R => (st R).γSF) (Icc R₀ R₂) Rm := by
  have b₁ := h.bounds (hA ⟨h01.le, h1⟩)
  -- a point beyond `R₁` where the ratio is above its value at `R₁`
  have h2 : ∀ᶠ R in 𝓝[Ioo R₁ (1 / τ)] (1 / τ), (st R₁).γSF < (st R).γSF := by
    have h3 := (h.tendsto_one.mono_right nhdsWithin_le_nhds).eventually
      (lt_mem_nhds b₁.2.2.2.2)
    exact nhdsWithin_mono _ (fun R hR => hA ⟨(h01.trans hR.1).le, hR.2⟩) h3
  have : (𝓝[Ioo R₁ (1 / τ)] (1 / τ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_Ioo h1.ne]
    exact right_mem_Icc.2 h1.le
  obtain ⟨R₂, h4, h5⟩ := (h2.and eventually_mem_nhdsWithin).exists
  have h6 : Icc R₀ R₂ ⊆ Ico R₀ (1 / τ) := fun R hR => ⟨hR.1, hR.2.trans_lt h5.2⟩
  obtain ⟨Rm, h7, h8⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (h01.trans h5.1).le) (hc.mono h6)
  have h9 : (st Rm).γSF ≤ (st R₁).γSF := h8 ⟨h01.le, h5.1.le⟩
  refine ⟨R₂, h5, Rm, ⟨lt_of_le_of_ne h7.1 ?_, lt_of_le_of_ne h7.2 ?_⟩, h8⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

lemma SaltFingerBranch.Γ_tendsto (h : SaltFingerBranch τ A st) :
    Tendsto (fun R => (st R).ΓSF) (𝓝[A] (1 / τ)) atTop := by
  have h1 : Tendsto (fun R => 1 - (st R).γSF) (𝓝[A] (1 / τ)) (𝓝[>] 0) := by
    have h2 := h.tendsto_one
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (h2.mono_right nhdsWithin_le_nhds).const_sub 1
    · exact eventually_mem_nhdsWithin.mono fun R hR => sub_pos.2 (h.bounds hR).2.2.2.2
  have h3 : Tendsto (fun R => (st R).γSF * (1 - (st R).γSF)⁻¹) (𝓝[A] (1 / τ)) atTop :=
    (h.tendsto_one.mono_right nhdsWithin_le_nhds).pos_mul_atTop one_pos
      (tendsto_inv_nhdsGT_zero.comp h1)
  refine h3.congr' (eventually_mem_nhdsWithin.mono fun R hR => ?_)
  show _ = (st R).ΓSF
  rw [(h R hR).1.Γ_eq, div_eq_mul_inv]

end Branch

end MixingLaw
