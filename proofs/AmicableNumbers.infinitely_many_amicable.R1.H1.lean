import OMAReductions.R_AmicableNumbers_infinitely_many_amicable_R1

-- Credit: @LordMike
-- The proof is the merged proof of Erdos830.erdos_830.parts.i.R1.H1 by @ehsanmok, word for word;
-- H1 here is that hypothesis character for character.

theorem OMA.solution : OMA.R_AmicableNumbers_infinitely_many_amicable_R1.H1 := by
  unfold OMA.R_AmicableNumbers_infinitely_many_amicable_R1.H1
  intro h
  refine Set.Infinite.of_image Prod.fst ?_
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨a, hN, _, hne, hss⟩ := h (B + 1)
  have hσ : ∀ n : ℕ, ArithmeticFunction.sigma 1 n = (∑ d ∈ n.properDivisors, d) + n := by
    intro n
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hmem : (a, ∑ d ∈ a.properDivisors, d) ∈ {(a, b) : ℕ × ℕ | IsAmicable a b} := by
    refine ⟨?_, ?_, hne⟩
    · rw [hσ]; omega
    · rw [hσ, hss]
  have := hB ⟨_, hmem, rfl⟩
  simp only at this
  omega
