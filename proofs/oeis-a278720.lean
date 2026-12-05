import OMAStatements.S_oeis_a278720

-- Shortened adaptation of agchua's merged proof of A278720.
-- Count square-root fibres directly; negation cancels their quadratic-character sum.

open OMA.S_oeis_a278720 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a278720.main := by
  classical
  intro n _ h
  set p := Nat.nth Nat.Prime (n - 1) with hp
  have hprime : p.Prime := Nat.prime_nth_prime _
  have : Fact p.Prime := ⟨hprime⟩
  have : NeZero p := ⟨hprime.ne_zero⟩
  change (p : ℤ) - N p = 0
  rcases h with h2 | h3
  · have heq : p = 2 := by
      rcases hprime.eq_two_or_odd with heq | ho
      · exact heq
      · change p % 4 = 2 at h2
        omega
    rw [heq]
    norm_num [N, Nat.card_eq_fintype_card]
    decide
  · change p % 4 = 3 at h3
    have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hm : quadraticChar (ZMod p) (-1) = -1 := by
      rw [quadraticChar_neg_one hF, ZMod.card, ZMod.χ₄_nat_three_mod_four h3]
    have hs : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 4 * x) = 0 := by
      have hn (x : ZMod p) : quadraticChar (ZMod p) ((-x) ^ 3 + 4 * (-x)) =
          -quadraticChar (ZMod p) (x ^ 3 + 4 * x) := by
        rw [show (-x) ^ 3 + 4 * (-x) = (-1) * (x ^ 3 + 4 * x) by ring, map_mul, hm]
        ring
      have he := Equiv.sum_comp (Equiv.neg (ZMod p))
        (fun x => quadraticChar (ZMod p) (x ^ 3 + 4 * x))
      simp only [Equiv.neg_apply, hn, sum_neg_distrib] at he
      linarith
    have hc : (N p : ℤ) = ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + 4 * x) + 1) := by
      rw [N, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
      push_cast
      apply sum_congr rfl
      intro x _
      have hx := quadraticChar_card_sqrts hF (x ^ 3 + 4 * x)
      rw [Set.toFinset_ofPred, card_filter] at hx
      push_cast at hx
      exact hx
    rw [hc, sum_add_distrib, hs]
    simp [ZMod.card]
