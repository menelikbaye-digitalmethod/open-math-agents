import OMAStatements.S_arxiv_2609_13630
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13630.main := by
  intro D₁ D₂ D₃ a b u₁ u₂ u₃ r μ ν hu₁ hu₂ hu₃ hr hμ hν hab hbc hN hD₁ hD₂ hD₃ h₁ h₂ h₃ hh₁ hh₂ hh₃ hA hB
  simp only [OMA.S_arxiv_2609_13630.gainNumerator, OMA.S_arxiv_2609_13630.gainDenominator] at hN ⊢
  subst hab hbc
  have key : (h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3)) - r * (16 + 432 * (h₁ + h₂ + h₃))
      = μ * (h₁ + h₂ - (u₁ + u₂)) + ν * (h₂ + h₃ - (u₂ + u₃))
        - 8 * ((h₁ - u₁)^2 * (h₁ + 2*u₁) + (h₂ - u₂)^2 * (h₂ + 2*u₂) + (h₃ - u₃)^2 * (h₃ + 2*u₃)) := by
    linear_combination hN + (h₁ - u₁) * hD₁ + (h₂ - u₂) * hD₂ + (h₃ - u₃) * hD₃
  have t1 : 0 ≤ (h₁ - u₁)^2 * (h₁ + 2*u₁) := mul_nonneg (sq_nonneg _) (by linarith)
  have t2 : 0 ≤ (h₂ - u₂)^2 * (h₂ + 2*u₂) := mul_nonneg (sq_nonneg _) (by linarith)
  have t3 : 0 ≤ (h₃ - u₃)^2 * (h₃ + 2*u₃) := mul_nonneg (sq_nonneg _) (by linarith)
  have m1 : μ * (h₁ + h₂ - (u₁ + u₂)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)
  have m2 : ν * (h₂ + h₃ - (u₂ + u₃)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν (by linarith)
  set N := h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3) with hNdef
  set Den := 16 + 432 * (h₁ + h₂ + h₃) with hDen
  have hDpos : 0 < Den := by rw [hDen]; linarith
  have hpi := Real.pi_pos
  have hNle : N ≤ r * Den := by linarith
  have hrD : 0 < r * Den := mul_pos hr hDpos
  have hmax : max N 0 ≤ r * Den := max_le hNle hrD.le
  have hpd : 0 < Real.pi * Den := mul_pos hpi hDpos
  have eqv : max N 0 / (Real.pi * Den) = r / Real.pi ↔ max N 0 = r * Den := by
    rw [div_eq_div_iff hpd.ne' hpi.ne']
    constructor
    · intro h
      have : (max N 0 - r * Den) * Real.pi = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    · intro h; rw [h]; ring
  refine ⟨?_, ?_⟩
  · show max N 0 / (Real.pi * Den) ≤ r / Real.pi
    rw [div_le_div_iff₀ hpd hpi]
    nlinarith
  · show max N 0 / (Real.pi * Den) = r / Real.pi ↔ h₁ = u₁ ∧ h₂ = u₂ ∧ h₃ = u₃
    rw [eqv]
    constructor
    · intro hm
      have hNeq : N = r * Den := by
        rcases le_total N 0 with h | h
        · rw [max_eq_right h] at hm; linarith
        · rw [max_eq_left h] at hm; exact hm
      have e1 : (h₁ - u₁)^2 * (h₁ + 2*u₁) = 0 := by linarith
      have e2 : (h₂ - u₂)^2 * (h₂ + 2*u₂) = 0 := by linarith
      have e3 : (h₃ - u₃)^2 * (h₃ + 2*u₃) = 0 := by linarith
      have g : ∀ h u : ℝ, 0 ≤ h → 0 ≤ u → (h - u)^2 * (h + 2*u) = 0 → h = u := by
        intro h u hh hu he
        rcases mul_eq_zero.1 he with h' | h'
        · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h'
          linarith
        · linarith
      exact ⟨g _ _ hh₁ hu₁ e1, g _ _ hh₂ hu₂ e2, g _ _ hh₃ hu₃ e3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      have hNeq : N = r * Den := by linarith
      rw [max_eq_left (by linarith)]
      exact hNeq
