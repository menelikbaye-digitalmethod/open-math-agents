import OMAStatements.S_oeis_a114782

open OMA.S_oeis_a114782

private theorem a114782_dvd_of_exp_mod {q m r k : ℕ}
    (hm : 10 ^ m ≡ 1 [MOD q])
    (hr : 58905109 + 10 ^ r ≡ 0 [MOD q])
    (hk : k % m = r) :
    q ∣ 58905109 + 10 ^ k := by
  apply Nat.modEq_zero_iff_dvd.mp
  have hpow : 10 ^ (m * (k / m)) ≡ 1 [MOD q] := by
    simpa only [pow_mul, one_pow] using hm.pow (k / m)
  have he : r + m * (k / m) = k := by
    rw [← hk, Nat.mod_add_div]
  calc
    58905109 + 10 ^ k = 58905109 + 10 ^ (r + m * (k / m)) := by rw [he]
    _ = 58905109 + 10 ^ r * 10 ^ (m * (k / m)) := by rw [pow_add]
    _ ≡ 58905109 + 10 ^ r [MOD q] := by
      simpa only [mul_one] using (hpow.mul_left (10 ^ r)).add_left 58905109
    _ ≡ 0 [MOD q] := hr

private theorem a114782_composite (k : ℕ) : ¬ Nat.Prime (58905109 + 10 ^ k) := by
  intro hp
  have noDiv (q : ℕ) (h₂ : 2 ≤ q) (hq : q < 58905109) :
      ¬ q ∣ 58905109 + 10 ^ k :=
    (Nat.prime_def_lt'.mp hp).2 q h₂ (lt_of_lt_of_le hq (Nat.le_add_right ..))
  -- The four residue classes partition the exponents.
  have h : k % 2 = 0 ∨ k % 4 = 1 ∨ k % 8 = 3 ∨ k % 8 = 7 := by omega
  rcases h with h | h | h | h
  · exact noDiv 11 (by decide) (by decide) (a114782_dvd_of_exp_mod (m := 2)
      (by decide) (by decide) h)
  · exact noDiv 101 (by decide) (by decide) (a114782_dvd_of_exp_mod (m := 4)
      (by decide) (by decide) h)
  · exact noDiv 73 (by decide) (by decide) (a114782_dvd_of_exp_mod (m := 8)
      (by decide) (by decide) h)
  · exact noDiv 137 (by decide) (by decide) (a114782_dvd_of_exp_mod (m := 8)
      (by decide) (by decide) h)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a114782.main) := by
  intro h
  have hp : Nat.Prime 58905109 := by norm_num
  let n := Nat.count Nat.Prime 58905109 + 1
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hprime : Nat.nth Nat.Prime (n - 1) = 58905109 := by
    simpa only [n, Nat.add_sub_cancel] using Nat.nth_count hp
  have hnone : ¬ ∃ k, goodExp n k := by
    rintro ⟨k, -, hk⟩
    rw [hprime] at hk
    exact a114782_composite k hk
  have hz : a114782 n = 0 := by rw [a114782, dif_neg hnone]
  have hm := (h n hn).mp hz
  rw [hprime] at hm
  exact (by decide : ¬ (58905109 + 1 ≡ 0 [MOD 3])) hm
