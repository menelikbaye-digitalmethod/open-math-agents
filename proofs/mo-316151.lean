import OMAStatements.S_mo_316151

/-!
A prime `p` with `orderOf 2 = k` in `ℤ/p` divides `2 ^ k - 1`. The product of the distinct prime
factors of `2 ^ k - 1` is at least `2 ^ (their number)` and at most `2 ^ k - 1 < 2 ^ k`, so there
are fewer than `k` of them.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316151.main := by
  intro k hk
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hn0 : 2 ^ k - 1 ≠ 0 := by omega
  have hsub : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k}
      ⊆ ((2 ^ k - 1).primeFactors : Set ℕ) := by
    rintro p ⟨hp, hord⟩
    rw [Finset.mem_coe, Nat.mem_primeFactors]
    refine ⟨hp, ?_, hn0⟩
    have h1 : (2 : ZMod p) ^ k = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one _
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_pow]
    push_cast
    rw [h1, sub_self]
  have hcard : (2 ^ k - 1).primeFactors.card < k := by
    have h1 : 2 ^ (2 ^ k - 1).primeFactors.card ≤ ∏ p ∈ (2 ^ k - 1).primeFactors, p :=
      Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 : ∏ p ∈ (2 ^ k - 1).primeFactors, p ≤ 2 ^ k - 1 :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
    have h3 : 2 ^ (2 ^ k - 1).primeFactors.card < 2 ^ k := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
  calc {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k}.ncard
      ≤ ((2 ^ k - 1).primeFactors : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (2 ^ k - 1).primeFactors.card := Set.ncard_coe_finset _
    _ ≤ k := hcard.le
