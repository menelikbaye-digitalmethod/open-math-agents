import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2
import Mathlib

/-! Bridge from integer ratio bounds to a little-o error term. -/

open Filter Asymptotics ZetaZeros

lemma errAux_nonneg (a b : ℕ) :
    0 ≤ (if a = 0 then (0 : ℝ) else max 0 (1 - (b : ℝ) / (a : ℝ))) := by
  split
  · exact le_refl 0
  · exact le_max_left _ _

lemma errAux_pointwise (a b : ℕ) :
    (1 - (if a = 0 then (0 : ℝ) else max 0 (1 - (b : ℝ) / (a : ℝ)))) * (a : ℝ) ≤ (b : ℝ) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [if_neg ha]
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
    have ha0 : (a : ℝ) ≠ 0 := ne_of_gt haR
    have hle : 1 - max 0 (1 - (b : ℝ) / (a : ℝ)) ≤ (b : ℝ) / (a : ℝ) := by
      have h2 : (1 - (b : ℝ) / (a : ℝ)) ≤ max 0 (1 - (b : ℝ) / (a : ℝ)) := le_max_right _ _
      linarith
    calc (1 - max 0 (1 - (b : ℝ) / (a : ℝ))) * (a : ℝ)
        ≤ ((b : ℝ) / (a : ℝ)) * (a : ℝ) := mul_le_mul_of_nonneg_right hle (le_of_lt haR)
      _ = (b : ℝ) := by field_simp

lemma errAux_le (j a b : ℕ) (hj : 1 ≤ j) (h : (j - 1) * a ≤ j * b) :
    (if a = 0 then (0 : ℝ) else max 0 (1 - (b : ℝ) / (a : ℝ))) ≤ 1 / (j : ℝ) := by
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  by_cases ha : a = 0
  · rw [if_pos ha]
    exact div_nonneg zero_le_one (le_of_lt hjR)
  · rw [if_neg ha]
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
    have hcast : ((j : ℝ) - 1) * (a : ℝ) ≤ (j : ℝ) * (b : ℝ) := by
      have h1 : (((j - 1) * a : ℕ) : ℝ) ≤ (((j * b : ℕ)) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj, Nat.cast_one] at h1
      exact h1
    apply max_le
    · exact div_nonneg zero_le_one (le_of_lt hjR)
    · have key : ((j : ℝ) - 1) / (j : ℝ) ≤ (b : ℝ) / (a : ℝ) := by
        rw [div_le_div_iff₀ hjR haR]
        nlinarith
      have e : 1 - ((j : ℝ) - 1) / (j : ℝ) = 1 / (j : ℝ) := by
        field_simp
        ring
      linarith

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H1 := by
  intro M inst χ hcore
  refine ⟨fun T => if N (DirichletCharacter.LFunction χ) T (2 * T) = 0 then (0 : ℝ)
    else max 0 (1 - (Ns (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) /
      (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)), ?_, ?_⟩
  · refine (isLittleO_one_iff ℝ).mpr ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨T0, hT0⟩ := hcore (n + 1) (Nat.le_add_left 1 n)
    refine ⟨T0, fun T hT => ?_⟩
    have hle := errAux_le (n + 1) _ _ (Nat.le_add_left 1 n) (hT0 T hT)
    have hnn := errAux_nonneg (N (DirichletCharacter.LFunction χ) T (2 * T))
      (Ns (DirichletCharacter.LFunction χ) T (2 * T))
    have heq : (1 : ℝ) / (((n + 1 : ℕ)) : ℝ) = 1 / ((n : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [heq] at hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact lt_of_le_of_lt hle hn
  · intro T hT
    exact errAux_pointwise _ _
