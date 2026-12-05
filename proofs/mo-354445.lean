import OMAStatements.S_mo_354445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354445.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [h1, Finset.sum_powerset_insert h2, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t ht
    have h3 : (1 : ℕ) ∉ t := fun h => h2 (Finset.mem_powerset.1 ht h)
    rw [Finset.card_insert_of_notMem h3, Finset.prod_insert h3, one_mul, pow_succ]
    ring
