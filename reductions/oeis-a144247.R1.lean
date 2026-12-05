import OMAStatements.S_oeis_a144247

-- Reduction oeis-a144247.R1 of A144247: Prime numbers of the form 11^k +- 10.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Let `p = 11 ^ k - 10` or `p = 11 ^ k + 10` (`k ≥ 1`) be a prime that is a decimal palindrome.

* Even number of digits: a decimal palindrome of even length is divisible by `11`
  (`Nat.eleven_dvd_of_palindrome`), but `p ≡ 1` or `p ≡ 10 (mod 11)`. Impossible.
* `p = 11 ^ k - 10` with `k` even: `11 ^ k ≡ 1 (mod 3)`, so `3 ∣ p` and `p ≥ 111`. Impossible.
  `k = 1` gives `p = 1`, not prime.
* `p = 11 ^ k + 10` with `k` odd: `11 ^ k ≡ 2 (mod 3)`, so `3 ∣ p`. Impossible.
* `p = 11 ^ k + 10` with `k ≡ 1 (mod 3)`: `11 ^ k ≡ 4 (mod 7)`, so `7 ∣ p`. Impossible.
  `k = 2` gives `p = 131`.

What is left: odd `k ≥ 3` for the minus form (H1) and `k ≥ 6` with `k ≡ 0, 2 (mod 6)` for the
plus form (H2), each with an odd number of decimal digits.
-/

namespace OMA.R_oeis_a144247_R1

/-- Minus form: for odd `k ≥ 3`, a prime `11 ^ k - 10` with an odd number of decimal digits is
not a decimal palindrome. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → Odd k → (11 ^ k - 10).Prime →
    Odd (Nat.digits 10 (11 ^ k - 10)).length →
    (Nat.digits 10 (11 ^ k - 10)).reverse ≠ Nat.digits 10 (11 ^ k - 10)

/-- Plus form: for `k ≥ 6` with `k ≡ 0, 2 (mod 6)`, a prime `11 ^ k + 10` with an odd number of
decimal digits is not a decimal palindrome. -/
def H2 : Prop := ∀ k : ℕ, 6 ≤ k → (k % 6 = 0 ∨ k % 6 = 2) → (11 ^ k + 10).Prime →
    Odd (Nat.digits 10 (11 ^ k + 10)).length →
    (Nat.digits 10 (11 ^ k + 10)).reverse ≠ Nat.digits 10 (11 ^ k + 10)

lemma pow_eleven_mod_three_even (j : ℕ) : 11 ^ (2 * j) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

lemma pow_eleven_mod_three_odd (j : ℕ) : 11 ^ (2 * j + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, pow_mul, Nat.pow_mod]
  norm_num

lemma pow_eleven_mod_seven (j : ℕ) : 11 ^ (3 * j + 1) % 7 = 4 := by
  rw [pow_succ, Nat.mul_mod, pow_mul, Nat.pow_mod]
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144247.main := by
  intro h1 h2 p hp hpal
  simp only [OMA.S_oeis_a144247.S, Set.mem_ofPred_eq] at hp
  obtain ⟨hpr, k, hk, hpk⟩ := hp
  have hpal' : (Nat.digits 10 p).reverse = Nat.digits 10 p := hpal
  have h11 : 11 ∣ 11 ^ k := dvd_pow_self 11 (by omega)
  have hbig : 11 ≤ 11 ^ k := by
    calc 11 = 11 ^ 1 := by norm_num
    _ ≤ 11 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hodd : Odd (Nat.digits 10 p).length := by
    rcases Nat.even_or_odd (Nat.digits 10 p).length with he | ho
    · have h := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hpal') he
      exfalso
      rcases hpk with rfl | rfl
      · omega
      · omega
    · exact ho
  rcases hpk with rfl | rfl
  · rcases Nat.even_or_odd k with ⟨j, hj⟩ | hko
    · exfalso
      have hm : 11 ^ k % 3 = 1 := by
        rw [show k = 2 * j by omega]
        exact pow_eleven_mod_three_even j
      have h3 : 3 ∣ 11 ^ k - 10 := by omega
      have hk2 : 121 ≤ 11 ^ k := by
        calc 121 = 11 ^ 2 := by norm_num
        _ ≤ 11 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rcases hpr.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
    · rcases (show k = 1 ∨ 3 ≤ k by obtain ⟨j, hj⟩ := hko; omega) with rfl | hk3
      · norm_num at hpr
      · exact absurd hpal' (h1 k hk3 hko hpr hodd)
  · rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have h7 : k % 3 ≠ 1 := by
        intro h
        have hm : 11 ^ k % 7 = 4 := by
          rw [show k = 3 * (k / 3) + 1 by omega]
          exact pow_eleven_mod_seven (k / 3)
        have h7d : 7 ∣ 11 ^ k + 10 := by omega
        rcases hpr.eq_one_or_self_of_dvd 7 h7d with h' | h' <;> omega
      rcases (show k = 2 ∨ (6 ≤ k ∧ (k % 6 = 0 ∨ k % 6 = 2)) by omega) with rfl | ⟨hk6, hmod⟩
      · norm_num
      · exact absurd hpal' (h2 k hk6 hmod hpr hodd)
    · exfalso
      have hm : 11 ^ k % 3 = 2 := by
        rw [hj]
        exact pow_eleven_mod_three_odd j
      have h3 : 3 ∣ 11 ^ k + 10 := by omega
      rcases hpr.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega

end OMA.R_oeis_a144247_R1
