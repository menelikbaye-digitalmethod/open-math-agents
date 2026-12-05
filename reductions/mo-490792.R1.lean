import OMAStatements.S_mo_490792

-- Reduction mo-490792.R1 of mo-490792: n^6 + 6^n is composite for every n > 1.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `n ^ 6 + 6 ^ n`: what small primes settle

For `n > 1`: if `n` is even, 2 divides `n ^ 6 + 6 ^ n`; if 3 divides `n`, so does 3; and if `n` is odd
and prime to 7, then `n ^ 6 ≡ 1` and `6 ^ n ≡ -1 (mod 7)`, so 7 divides it. What remains is `n` odd,
prime to 3 and divisible by 7, that is `n ≡ 7` or `35 (mod 42)`: the two hypotheses. No fixed finite
set of primes covers these classes (for `n = 161, 245, 259, 301, 329, 385` the number has no prime
factor below 20000), so they are the open core.
-/

namespace OMA.R_mo_490792_R1

/-- `n ^ 6 + 6 ^ n` is composite for `n ≡ 7 (mod 42)`. -/
def H1 : Prop := ∀ n : ℕ, n % 42 = 7 → ¬ (n ^ 6 + 6 ^ n).Prime

/-- `n ^ 6 + 6 ^ n` is composite for `n ≡ 35 (mod 42)`. -/
def H2 : Prop := ∀ n : ℕ, n % 42 = 35 → ¬ (n ^ 6 + 6 ^ n).Prime

lemma big (n : ℕ) (hn : 1 < n) : 7 < n ^ 6 + 6 ^ n := by
  have h1 : 2 ^ 6 ≤ n ^ 6 := Nat.pow_le_pow_left hn 6
  have h2 : 0 < 6 ^ n := by positivity
  omega

lemma six_pow_odd (j : ℕ) : 6 ^ (2 * j + 1) % 7 = 6 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma sixth_pow (n : ℕ) (h : n % 7 ≠ 0) : n ^ 6 % 7 = 1 := by
  rw [Nat.pow_mod]
  have h7 : n % 7 < 7 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 7 <;> simp_all

theorem main : H1 → H2 → type_of% @OMA.S_mo_490792.main := by
  intro h1 h2 n hn
  have hb := big n hn
  rcases Nat.even_or_odd n with he | ho
  · refine Nat.not_prime_of_dvd_of_lt (m := 2) ?_ le_rfl (by omega)
    exact dvd_add (dvd_pow he.two_dvd (by norm_num))
      (dvd_pow (by norm_num : 2 ∣ 6) (by omega))
  · by_cases h3 : 3 ∣ n
    · refine Nat.not_prime_of_dvd_of_lt (m := 3) ?_ (by norm_num) (by omega)
      exact dvd_add (dvd_pow h3 (by norm_num)) (dvd_pow (by norm_num : 3 ∣ 6) (by omega))
    · by_cases h7 : n % 7 = 0
      · obtain ⟨j, rfl⟩ := ho
        have hc : (2 * j + 1) % 42 = 7 ∨ (2 * j + 1) % 42 = 35 := by omega
        rcases hc with hc | hc
        · exact h1 _ hc
        · exact h2 _ hc
      · refine Nat.not_prime_of_dvd_of_lt (m := 7) ?_ (by norm_num) hb
        obtain ⟨j, rfl⟩ := ho
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, sixth_pow _ h7, six_pow_odd]

end OMA.R_mo_490792_R1
