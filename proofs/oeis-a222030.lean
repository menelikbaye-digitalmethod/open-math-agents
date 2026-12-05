import OMAStatements.S_oeis_a222030
import Mathlib

open OMA.S_oeis_a222030 in
theorem OMA.solution : type_of% @OMA.S_oeis_a222030.main := by
  have (k : ℕ) : (2 * k) ^ 2 / 4 = k ^ 2 ∧ (2 * k + 1) ^ 2 / 4 = k * (k + 1) ∧ (2 * k + 1 + 1) ^ 2 / 4 = (k + 1) ^ 2 := by ring_nf; omega
  refine ⟨fun h n hn => ?_, fun h m hm => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := h (2 * k + 1) (by omega)
    have := h (2 * (k + 1)) (by omega)
    simp_all [qs, mul_comm]
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · have := (h n (by omega)).2
    simp_all [qs, mul_comm]
  have := (h (n + 1) (by omega)).1
  simp_all [qs, mul_comm]
