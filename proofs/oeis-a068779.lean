import OMAStatements.S_oeis_a068779

open OMA.S_oeis_a068779

-- A nonzero units digit becomes the leading digit after reversal.
private theorem quotient_lt_ten (a : ℕ) (ha : 0 < a) (hmod : a % 10 ≠ 0) :
    a / digitReversal a < 10 := by
  have digits := Nat.digits_def' (b := 10) (by decide) ha
  have short := Nat.lt_base_pow_length_digits (b := 10) (m := a) (by decide)
  rw [digits, List.length_cons, pow_succ] at short
  have bound : 10 ^ (Nat.digits 10 (a / 10)).length ≤ digitReversal a := by
    rw [digitReversal, digits, Nat.ofDigits_reverse_cons]
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hmod)).trans (Nat.le_add_left _ _)
  exact Nat.div_lt_of_lt_mul (short.trans_le (Nat.mul_le_mul_right 10 bound))

private def candidate : ℕ → ℕ
  | 5 => 120
  | 6 => 350
  | 7 => 230
  | 8 => 450
  | 9 => 890
  | _ => 0

private theorem candidate_valid (n : ℕ) (lo : 5 ≤ n) (hi : n < 10) :
    candidate n ∈ {k : ℕ | 0 < k ∧ k / digitReversal k = n} ∧ candidate n ≤ 890 := by
  interval_cases n <;> decide +kernel

private theorem bounded (a : ℕ) (ha : a ≤ 890) :
    10 ∣ a ∨ a / digitReversal a < 5 ∨ candidate (a / digitReversal a) < a :=
  (by decide +kernel : ∀ k ≤ 890,
    10 ∣ k ∨ k / digitReversal k < 5 ∨ candidate (k / digitReversal k) < k) a ha

theorem OMA.solution : type_of% @OMA.S_oeis_a068779.main := by
  rintro n a hn ⟨⟨ha, hq⟩, least⟩
  by_contra notDvd
  have hi := quotient_lt_ten a ha (fun h => notDvd (Nat.dvd_of_mod_eq_zero h))
  rw [hq] at hi
  obtain ⟨valid, cap⟩ := candidate_valid n hn hi
  have le := least valid
  have test := bounded a (le.trans cap)
  rw [hq] at test
  omega
