import OMAReductions.R_oeis_a249902_R1

-- Reduction oeis-a249902.R1.H2.R1 of step oeis-a249902.R1.H2
-- Credit: @journeyseeker29-dotcom

/-!
Sieve of step H2 by the primes 17, 23 and 43, proved here.

* `3` has order `16` modulo `17`: for `k ≡ 2 (mod 16)`, `3 ^ k ≡ 9` and `17 ∣ 2 * 3 ^ k - 1`;
  for `k ≡ 10 (mod 16)`, `3 ^ k ≡ 8` and `17 ∣ 2 * 3 ^ k + 1`.
* `3` has order `11` modulo `23`: for `k ≡ 4 (mod 11)`, `3 ^ k ≡ 12` and `23 ∣ 2 * 3 ^ k - 1`.
* `3` has order `42` modulo `43`: for `k ≡ 36 (mod 42)`, `3 ^ k ≡ 21` and `43 ∣ 2 * 3 ^ k + 1`.
Both numbers are prime and far larger than `43` (as `k > 1000`), so these classes are impossible.
Since `k ≡ 12 (mod 30)`, `k` is even, and the classes left modulo `16` are those with `4 ∣ k`
(`H1`) or `k ≡ 6 (mod 8)` (`H2`), each still restricted to `k % 11 ≠ 4` and `k % 42 ≠ 36`.
-/

namespace OMA.R_oeis_a249902_R1_H2_R1

/-- Remaining classes with `4 ∣ k`. -/
def H1 : Prop := ∀ k : ℕ, 1000 < k → k % 30 = 12 → k % 4 = 0 → k % 11 ≠ 4 → k % 42 ≠ 36 →
    (k + 1).Prime → (2 * 3 ^ k - 1).Prime → (2 * 3 ^ k + 1).Prime →
    ¬ ((3 ^ (k + 1) - 1) / 2).Prime

/-- Remaining classes with `k ≡ 2 (mod 4)`: only `k ≡ 6 (mod 8)` survives the sieve by `17`. -/
def H2 : Prop := ∀ k : ℕ, 1000 < k → k % 30 = 12 → k % 8 = 6 → k % 11 ≠ 4 → k % 42 ≠ 36 →
    (k + 1).Prime → (2 * 3 ^ k - 1).Prime → (2 * 3 ^ k + 1).Prime →
    ¬ ((3 ^ (k + 1) - 1) / 2).Prime

lemma pow_mod_period (p L k : ℕ) (hp : 2 ≤ p) (h : 3 ^ L % p = 1) :
    3 ^ k % p = 3 ^ (k % L) % p := by
  conv_lhs => rw [← Nat.div_add_mod k L, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h, one_pow]
  rw [Nat.one_mod_eq_one.mpr (by omega), one_mul, Nat.mod_mod]

lemma big (k : ℕ) (hk : 1000 < k) : 243 ≤ 3 ^ k :=
  le_trans (by norm_num : 243 ≤ 3 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- A prime with a small prime factor `q < 50` is `q` itself, impossible for a large value. -/
lemma not_small (N q : ℕ) (hq : q.Prime) (hN : N.Prime) (h : N % q = 0) (hq50 : q < 50)
    (hbig : 50 ≤ N) : False := by
  have := (Nat.prime_dvd_prime_iff_eq hq hN).mp (Nat.dvd_of_mod_eq_zero h)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a249902_R1.H2 := by
  intro h1 h2 k hk h30 hk1 hm hp
  have hb := big k hk
  have r17 := pow_mod_period 17 16 k (by norm_num) (by norm_num)
  have r23 := pow_mod_period 23 11 k (by norm_num) (by norm_num)
  have r43 := pow_mod_period 43 42 k (by norm_num) (by norm_num)
  have hk16 : k % 16 = 2 ∨ k % 16 = 10 ∨ k % 4 = 0 ∨ k % 8 = 6 := by omega
  by_cases e23 : k % 11 = 4
  · rw [e23] at r23
    norm_num at r23
    exact (not_small (2 * 3 ^ k - 1) 23 (by norm_num) hm (by omega) (by norm_num) (by omega)).elim
  by_cases e43 : k % 42 = 36
  · rw [e43] at r43
    norm_num at r43
    exact (not_small (2 * 3 ^ k + 1) 43 (by norm_num) hp (by omega) (by norm_num) (by omega)).elim
  rcases hk16 with e | e | e | e
  · rw [e] at r17
    norm_num at r17
    exact (not_small (2 * 3 ^ k - 1) 17 (by norm_num) hm (by omega) (by norm_num) (by omega)).elim
  · rw [e] at r17
    norm_num at r17
    exact (not_small (2 * 3 ^ k + 1) 17 (by norm_num) hp (by omega) (by norm_num) (by omega)).elim
  · exact h1 k hk h30 e e23 e43 hk1 hm hp
  · exact h2 k hk h30 e e23 e43 hk1 hm hp

end OMA.R_oeis_a249902_R1_H2_R1
