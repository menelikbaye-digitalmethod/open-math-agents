import OMAStatements.S_oeis_a207642

open OMA.S_oeis_a207642 Polynomial Finset in
-- Counterexample n = 2: a 2 = 2, while b 2 <= 1 since the only partition of 2 into distinct parts
-- is the single part 2 (a finite check over subsets of {1, 2}).
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a207642.main) := fun h => by
  have h := h 2
  have : b 2 ≤ 1 := card_le_card (t := {.indiscrete 2}) fun p hp => mem_singleton.2 <| Nat.Partition.ext <|
    (by decide : ∀ T ⊆ Icc 1 2, T.1.sum = 2 → T.1 = {2}) ⟨_, (mem_filter.1 hp).2.1⟩
      (fun x hx => mem_Icc.2 ⟨p.parts_pos hx, Nat.Partition.le_of_mem_parts hx⟩) p.parts_sum
  simp [a, sum_range_succ, prod_range_succ, coeff_X_pow_mul', coeff_one] at h
  omega
