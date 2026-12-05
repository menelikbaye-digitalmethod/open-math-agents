import OMAStatements.S_oeis_a255348

open OMA.S_oeis_a255348
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a255348.main) := fun h => by
  have hpre1 : pre 1 = [1] := by simp [pre, next]
  have ha1 : a 1 = 2 := by simp [a, hpre1, next]
  have ha2 : a 2 = 2 := by
    rw [a, show pre 2 = [1, 2] by change pre 1 ++ [a 1] = _; simp [hpre1, ha1], next,
      if_neg (by decide : ¬ ([1, 2] : List ℕ).length < 2)]
    refine le_antisymm (Nat.sInf_le (Or.inr subset_rfl)) (le_csInf ⟨2, Or.inr subset_rfl⟩ fun m hm => ?_)
    rcases hm with ⟨h0, h1, -⟩ | hs
    · simp at h1; omega
    · exact Nat.le_of_mem_primeFactors (hs Nat.prime_two.mem_primeFactors_self)
  exact (by decide : (1 : ℕ) ≠ 2) (h.2.1 (ha1.trans ha2.symm))
