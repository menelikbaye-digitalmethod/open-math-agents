import OMAStatements.S_oeis_a344503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a344503.main := by
  intro a h0 h1 h2 n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 3 ∧ k = 3*j+r := ⟨k/3, k%3, by omega⟩
  have e0 := h0 j
  have e1 := h0 (j+1)
  have e2 := h0 (j+2)
  have f0 := h1 j
  have f1 := h1 (j+1)
  have f2 := h1 (j+2)
  have g0 := h2 j
  have g1 := h2 (j+1)
  have g2 := h2 (j+2)
  clear h0 h1 h2
  interval_cases r <;>
  simp (disch := omega) [mul_add, add_assoc, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 3*j+c-(j+m) = 2*j+(c-m) by omega, show ∀ c, 3*j+c-j = 2*j+c by omega, show 3*j-j = 2*j by omega,
    Nat.factorial_succ] at * <;>
  simp [*] <;> field_simp <;> ring
