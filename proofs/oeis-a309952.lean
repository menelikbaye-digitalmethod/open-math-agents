import OMAStatements.S_oeis_a309952

open OMA.S_oeis_a309952

-- Read a single base-four digit as the XOR of its two bits.
private def pairValue (r : ℕ) : ℕ := (r % 2) ^^^ (r / 2)

private theorem pair_bound (r : ℕ) (h : r < 4) :
    pairValue r ≤ 1 ∧ pairValue r ≤ r := by
  interval_cases r <;> decide

private theorem a_rec (n : ℕ) : a n = pairValue (n % 4) + 2 * a (n / 4) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> decide
  · have digits : Nat.digits 2 n = n % 2 :: (n / 2) % 2 :: Nat.digits 2 (n / 4) := by
      rw [Nat.digits_def' (by decide) (by omega), Nat.digits_def' (by decide) (by omega),
        Nat.div_div_eq_div_mul]
    unfold a
    rw [digits, pairXor, Nat.ofDigits_cons, pairValue,
      show n % 2 = n % 4 % 2 by omega, show n / 2 % 2 = n % 4 / 2 by omega]

private theorem mdb_rec (k : ℕ) : mdb k = k % 2 + 4 * mdb (k / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp [mdb]
  · unfold mdb
    rw [Nat.digits_def' (by decide) h, Nat.ofDigits_cons]

private theorem a_mdb (k : ℕ) : a (mdb k) = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | h
    · decide
    · rw [a_rec, mdb_rec,
        show (k % 2 + 4 * mdb (k / 2)) % 4 = k % 2 by omega,
        show (k % 2 + 4 * mdb (k / 2)) / 4 = mdb (k / 2) by omega, ih _ (by omega)]
      simp [pairValue, show (k % 2) / 2 = 0 by omega]
      omega

private theorem mdb_le (m : ℕ) : mdb (a m) ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h
    · decide
    · rw [mdb_rec, a_rec]
      obtain ⟨one, low⟩ := pair_bound (m % 4) (by omega)
      rw [show (pairValue (m % 4) + 2 * a (m / 4)) % 2 = pairValue (m % 4) by omega,
        show (pairValue (m % 4) + 2 * a (m / 4)) / 2 = a (m / 4) by omega]
      have := ih (m / 4) (by omega)
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a309952.main := by
  intro k
  exact ⟨a_mdb k, fun m hm h => hm.not_ge (h ▸ mdb_le m)⟩
