import OMAStatements.S_oeis_a115026

-- 1634 is a fixed point of f (narcissistic), so the cycle reached from 1634 is {1634} and a 1634 = 1634 > 370.
open OMA.S_oeis_a115026 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a115026.main) := fun h => by
  have e : f 1634 = 1634 := by norm_num [f]
  have := h 1634 (by norm_num)
  unfold a at this
  obtain ⟨⟨k, hk⟩, -⟩ := Nat.sInf_mem (⟨1634, ⟨0, rfl⟩, Function.mk_mem_periodicPts one_pos (Function.IsFixedPt.isPeriodicPt e 1)⟩ :
    Set.Nonempty {m : ℕ | (∃ k : ℕ, f^[k] 1634 = m) ∧ m ∈ Function.periodicPts f})
  rw [Function.iterate_fixed e] at hk
  omega
