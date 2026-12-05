import OMAStatements.S_oeis_a069917

-- 1749715 = 1595 * 1097 is base-6 picture-perfect with digit sum 34. Write properDivisors as
-- divisors.erase n and split divisors with divisors_mul, so the kernel decide stays small.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a069917.main) := fun h => by
  simpa using h (1595 * 1097) ⟨by simp, by
    rw [← Finset.erase_cons Nat.self_notMem_properDivisors, Nat.cons_self_properDivisors (by simp),
      Nat.divisors_mul]
    decide +kernel⟩
