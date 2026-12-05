import OMAStatements.S_oeis_a293129

namespace A9

open OMA.S_oeis_a293129

theorem odd_dvd (d N : ℕ) (hodd : d % 2 = 1) (h : d ∣ 2 ^ N) : d = 1 := by
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  cases j with
  | zero => exact pow_zero 2
  | succ j =>
    rw [pow_succ] at hodd
    omega

theorem pos_zero (n m : ℕ) (hn : 1 ≤ n) (hm1 : 1 ≤ m) :
    positiveCoeff m (2 ^ (n + 1) + 1) = 0 := by
  have h2 : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have h4 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
  unfold positiveCoeff
  refine div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero ?_))
  intro k hk
  refine if_neg ?_
  intro heq
  have hk' : k < 2 * (c + 1) + 1 := Finset.mem_range.1 hk
  have e2 : 2 * (c + 1) - 1 = 2 * c + 1 := by omega
  rw [e2] at heq
  have hd : (2 * c + 1) ∣ 2 ^ (n + 1) := ⟨k + 1, by nlinarith [heq]⟩
  have hc := odd_dvd (2 * c + 1) (n + 1) (by omega) hd
  have hc0 : c = 0 := by omega
  subst hc0
  omega

theorem neg_zero (n m : ℕ) (hm1 : 1 ≤ m) :
    negativeCoeff m (2 ^ (n + 1) + 1) = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
  unfold negativeCoeff
  refine div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero ?_))
  intro k hk
  refine if_neg ?_
  intro heq
  have hd : (2 * (c + 1) + 1) ∣ 2 ^ (n + 1) := ⟨2 * c + 1 + k, by nlinarith [heq]⟩
  have hc := odd_dvd (2 * (c + 1) + 1) (n + 1) (by omega) hd
  omega

end A9

open OMA.S_oeis_a293129

theorem OMA.solution : type_of% @OMA.S_oeis_a293129.main := by
  intro n hn
  have he : 2 * (2 ^ n + 1) - 1 = 2 ^ (n + 1) + 1 := by
    have h4 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    omega
  have hsum : ∑ m ∈ Finset.Icc 1 (2 ^ (n + 1) + 1),
      (positiveCoeff m (2 ^ (n + 1) + 1) + negativeCoeff m (2 ^ (n + 1) + 1)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    rw [A9.pos_zero n m hn hm1, A9.neg_zero n m hm1, add_zero]
  show (1 : ℚ) - ((2 * (2 ^ n + 1) - 1 : ℕ) : ℚ) *
      ∑ m ∈ Finset.Icc 1 (2 * (2 ^ n + 1) - 1),
        (positiveCoeff m (2 * (2 ^ n + 1) - 1) + negativeCoeff m (2 * (2 ^ n + 1) - 1)) = 1
  rw [he, hsum, mul_zero, sub_zero]
