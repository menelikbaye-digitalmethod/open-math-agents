import OMAReductions.R_oeis_a317357_R1

theorem OMA.solution : OMA.R_oeis_a317357_R1.H1 := fun n hn hs h => by
  simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at hs
  obtain ⟨p, hp, c, hc⟩ := hs
  have : Fact p.Prime := ⟨hp⟩
  have key (m) : ∑ k ∈ Finset.range (p * m), (k : ZMod p) ^ n = m * ∑ j ∈ Finset.range p, (j : ZMod p) ^ n := by
    induction m <;> simp [Nat.mul_succ, Finset.sum_range_add, *]; ring
  have := key (p * c)
  rw [← mul_assoc, ← hc, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.Ico_add_one_right_eq_Icc] at this
  have := (ZMod.natCast_eq_natCast_iff _ _ p).2 (h.of_dvd ⟨p * c, by rw [hc]; ring⟩)
  have : ((n + 1 : ℕ) : ZMod p) = 0 := by rw [hc]; simp
  push_cast at *
  simp_all [zero_pow (by omega : n ≠ 0)]
