import OMAReductions.R_oeis_a038667_R1
import Mathlib

/-!
Bridge: the integer bound (k+1)|b - a| < a forces a > 0 and gives
|b/a - 1| = |b - a|/a < 1/(k+1); every epsilon > 0 exceeds some 1/(k+1).
-/

theorem OMA.a038667_bridge (f g : ℕ → ℕ)
    (h : ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      ((k : ℤ) + 1) * |1 * ((f n : ℕ) : ℤ) - 1 * ((g n : ℕ) : ℤ)| < 1 * ((g n : ℕ) : ℤ)) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      |(f n : ℝ) / (g n : ℝ) - 1| < ε := by
  intro ε hε N
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hN, h2n, h1⟩ := h k N
  refine ⟨n, hN, h2n, ?_⟩
  have h2' : ((k : ℝ) + 1) * |1 * (f n : ℝ) - 1 * (g n : ℝ)| < 1 * (g n : ℝ) := by
    exact_mod_cast h1
  have h2 : ((k : ℝ) + 1) * |(f n : ℝ) - (g n : ℝ)| < (g n : ℝ) := by
    simpa only [one_mul] using h2'
  have hA := abs_nonneg ((f n : ℝ) - (g n : ℝ))
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hg : (0 : ℝ) < (g n : ℝ) := by
    have := mul_nonneg hk0.le hA
    linarith
  rw [div_sub_one hg.ne', abs_div, abs_of_pos hg, div_lt_iff₀ hg]
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk0] at hk
    linarith
  have h3 := mul_lt_mul_of_pos_left h2 hε
  have h4 := mul_nonneg (sub_nonneg.mpr hk'.le) hA
  nlinarith

theorem OMA.solution : OMA.R_oeis_a038667_R1.H1 := by
  intro h
  exact OMA.a038667_bridge OMA.S_oeis_a038667.b OMA.S_oeis_a038667.a h
