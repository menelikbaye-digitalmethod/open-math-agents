import OMAReductions.R_mse_3219050_R1

-- Reduction mse-3219050.R1.H3.R1 of step mse-3219050.R1.H3
-- Credit: @journeyseeker29-dotcom

/-!
Sieve of step H3 by the primes 5, 7 and 13, proved here.

For odd `n` with `3 ∣ n`, so `n = 3` or `9 (mod 12)`:
* `2 ^ n = 2` or `3 (mod 5)` (period 4), so `n = 2, 3 (mod 5)` puts `5` into `2 ^ n - n` or `2 ^ n + n`;
* `2 ^ n = 1 (mod 7)` (period 3), so `n = 1, 6 (mod 7)` puts `7` into one of them;
* `2 ^ n = 8 (mod 13)` for `n = 3 (mod 12)` and `5 (mod 13)` for `n = 9 (mod 12)` (period 12), so
  `n = 5, 8 (mod 13)` puts `13` into one of them.
A prime divisible by `p ≤ 13` equals `p`, which forces `n < 5`, so `n = 3`.
What is left (about 36% of the classes `n = 3 (mod 6)`) is split by `n mod 12`:
`H1` (`n = 3 (mod 12)`: no solution) and `H2` (`n = 9 (mod 12)`: only `n = 9`).
-/

namespace OMA.R_mse_3219050_R1_H3_R1

/-- No solution with `n = 3 (mod 12)` in the residue classes the sieve by 5, 7, 13 leaves open. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 12 = 3 → n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 →
    n % 13 ≠ 5 → n % 13 ≠ 8 → (2 ^ n - n).Prime → (2 ^ n + n).Prime → False

/-- The only solution with `n = 9 (mod 12)` in the residue classes the sieve leaves open is `9`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 12 = 9 → n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 →
    n % 13 ≠ 5 → n % 13 ≠ 8 → (2 ^ n - n).Prime → (2 ^ n + n).Prime → n = 9

lemma pow_mod_period (p k n : ℕ) (hp : 2 ≤ p) (h : 2 ^ k % p = 1) :
    2 ^ n % p = 2 ^ (n % k) % p := by
  conv_lhs => rw [← Nat.div_add_mod n k, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h, one_pow]
  rw [Nat.one_mod_eq_one.mpr (by omega), one_mul, Nat.mod_mod]

/-- The residue bookkeeping of the sieve, with `x` standing for `2 ^ n`. -/
lemma sieve (n x : ℕ) (hle : n ≤ x) (r5 : x % 5 = 2 ∨ x % 5 = 3) (r7 : x % 7 = 1)
    (r13 : (n % 12 = 3 ∧ x % 13 = 8) ∨ (n % 12 = 9 ∧ x % 13 = 5))
    (a5 : (x - n) % 5 ≠ 0) (b5 : (x + n) % 5 ≠ 0) (a7 : (x - n) % 7 ≠ 0) (b7 : (x + n) % 7 ≠ 0)
    (a13 : (x - n) % 13 ≠ 0) (b13 : (x + n) % 13 ≠ 0) :
    n % 5 ≠ 2 ∧ n % 5 ≠ 3 ∧ n % 7 ≠ 1 ∧ n % 7 ≠ 6 ∧ n % 13 ≠ 5 ∧ n % 13 ≠ 8 := by
  omega

lemma big (n : ℕ) (hn : 5 ≤ n) : n + 27 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

lemma le_pow (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le

/-- If a prime `p ≤ 13` divides `2 ^ n - n` or `2 ^ n + n` and both are prime, then `n < 5`. -/
lemma small_of_dvd (n p : ℕ) (hp : p.Prime) (hp13 : p ≤ 13)
    (h1 : (2 ^ n - n).Prime) (h2 : (2 ^ n + n).Prime)
    (hd : (2 ^ n - n) % p = 0 ∨ (2 ^ n + n) % p = 0) : n < 5 := by
  by_contra hn
  have hb := big n (by omega)
  rcases hd with hd | hd
  · have := (Nat.prime_dvd_prime_iff_eq hp h1).mp (Nat.dvd_of_mod_eq_zero hd)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp h2).mp (Nat.dvd_of_mod_eq_zero hd)
    omega

theorem main : H1 → H2 → OMA.R_mse_3219050_R1.H3 := by
  intro h1 h2 n hodd h3 hp hq
  have hle := le_pow n
  have hn12 : n % 12 = 3 ∨ n % 12 = 9 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  -- residues of `2 ^ n`
  have r5 : 2 ^ n % 5 = 2 ∨ 2 ^ n % 5 = 3 := by
    rw [pow_mod_period 5 4 n (by norm_num) (by norm_num)]
    have : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  have r7 : 2 ^ n % 7 = 1 := by
    rw [pow_mod_period 7 3 n (by norm_num) (by norm_num)]
    have : n % 3 = 0 := by omega
    rw [this]; norm_num
  have r13 : (n % 12 = 3 ∧ 2 ^ n % 13 = 8) ∨ (n % 12 = 9 ∧ 2 ^ n % 13 = 5) := by
    rw [pow_mod_period 13 12 n (by norm_num) (by norm_num)]
    rcases hn12 with h | h <;> rw [h] <;> norm_num [h]
  -- the sieve: a hit by 5, 7 or 13 forces `n = 3`
  by_cases hhit : ((2 ^ n - n) % 5 = 0 ∨ (2 ^ n + n) % 5 = 0) ∨
      ((2 ^ n - n) % 7 = 0 ∨ (2 ^ n + n) % 7 = 0) ∨
      ((2 ^ n - n) % 13 = 0 ∨ (2 ^ n + n) % 13 = 0)
  · left
    have hs : n < 5 := by
      rcases hhit with h | h | h
      · exact small_of_dvd n 5 (by norm_num) (by norm_num) hp hq h
      · exact small_of_dvd n 7 (by norm_num) (by norm_num) hp hq h
      · exact small_of_dvd n 13 (by norm_num) (by norm_num) hp hq h
    obtain ⟨k, rfl⟩ := hodd
    omega
  · push Not at hhit
    obtain ⟨⟨a5, b5⟩, ⟨a7, b7⟩, ⟨a13, b13⟩⟩ := hhit
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := sieve n (2 ^ n) hle r5 r7 r13 a5 b5 a7 b7 a13 b13
    rcases hn12 with h | h
    · exact (h1 n h c1 c2 c3 c4 c5 c6 hp hq).elim
    · exact Or.inr (h2 n h c1 c2 c3 c4 c5 c6 hp hq)

end OMA.R_mse_3219050_R1_H3_R1
