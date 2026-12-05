import OMAStatements.S_oeis_a321611
import Mathlib

/-!
Disproof of the conjecture in OEIS A321611 at n = 12, where a(12) = 0 (the entry itself notes
that positivity fails for n = 12). The number 12^4 + j^4 is composite for every j = 1, ..., 12,
so no permutation tau of {1,...,12} can have 12^4 + tau(12)^4 prime.
-/

namespace OMA.A321611Disproof

open OMA.S_oeis_a321611

theorem no12 (j : Fin 12) : ¬ Nat.Prime (12 ^ 4 + ((j : ℕ) + 1) ^ 4) := by
  fin_cases j <;> norm_num

theorem a12 : a 12 = 0 := by
  unfold a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ h
  exact no12 (τ 11) (by simpa using h 11)

end OMA.A321611Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321611.main) := by
  intro h
  obtain ⟨m, hm, he⟩ := h 12 (by norm_num)
  rw [OMA.A321611Disproof.a12] at he
  have : m ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  omega
