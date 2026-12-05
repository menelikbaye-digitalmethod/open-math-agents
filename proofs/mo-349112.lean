import OMAStatements.S_mo_349112
import Mathlib

open OMA.S_mo_349112

theorem OMA.solution : type_of% @OMA.S_mo_349112.main := by
  intro p k h
  have hc : ∀ d < k + 1, p.coeff d = 0 := by
    intro d hd
    have h1 := h d (by omega)
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative] at h1
    simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (by exact_mod_cast (Nat.factorial_pos d).ne')
    · exact h2
  obtain ⟨q, hq⟩ := (Polynomial.X_pow_dvd_iff).2 hc
  exact ⟨q, hq⟩
