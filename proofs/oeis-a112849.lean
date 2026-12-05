import OMAStatements.S_oeis_a112849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a112849.main := by
  intro a _ h n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [h _ (by omega), h _ (by omega), h _ (by omega)]
  simp (disch := omega) [mul_add, add_assoc, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 2*k+c-(k+m) = k+(c-m) by omega, show ∀ c, 2*k+c-k = k+c by omega,
    Nat.factorial_succ]
  field_simp
  ring
