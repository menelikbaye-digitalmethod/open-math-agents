import OMAStatements.S_oeis_a233150

/-!
# Reduction of A233150 (the three exceptions)

`n = 1` has no split `k + m` with `k, m > 0`; `n = 2` only gives `2 + 2 = 4`; `n = 7` gives
`66, 35, 21, 15, 15, 15` for `m = 1, …, 6` (primes `2, 3, 5, 7, 11, 13`), none prime. So the
`→` direction holds. What is left is existence for every other `n`, split by parity.
-/

namespace OMA.R_oeis_a233150_R1

open OMA.S_oeis_a233150

/-- Even `n ≥ 4`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Even n →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (2 ^ k + prime m).Prime

/-- Odd `n ≥ 3` other than `7`. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → n ≠ 7 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (2 ^ k + prime m).Prime

theorem nth5 : Nat.nth Nat.Prime 5 = 13 := by
  have h : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233150.main := by
  intro h1 h2 n hn
  constructor
  · rintro ⟨k, m, hk, hm, hkm, hp⟩
    refine ⟨by omega, ?_, ?_⟩
    · rintro rfl
      obtain ⟨rfl, rfl⟩ : k = 1 ∧ m = 1 := by omega
      simp [prime, Nat.nth_prime_zero_eq_two] at hp
      norm_num at hp
    · rintro rfl
      have hm6 : m ≤ 6 := by omega
      obtain rfl : k = 7 - m := by omega
      interval_cases m <;>
        simp [prime, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
          Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
          Nat.nth_prime_four_eq_eleven, nth5] at hp <;> norm_num at hp
  · rintro ⟨hn1, hn2, hn7⟩
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨j, hj⟩ := he
      exact h1 n (by omega) ⟨j, hj⟩
    · obtain ⟨j, hj⟩ := ho
      exact h2 n (by omega) ⟨j, hj⟩ hn7

end OMA.R_oeis_a233150_R1
