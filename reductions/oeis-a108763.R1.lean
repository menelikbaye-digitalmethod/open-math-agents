import OMAStatements.S_oeis_a108763
import Mathlib.Tactic

/-!
# A108763: every `k` occurs as the number of prime factors -- verified base cases

`a n = rot8 (nthPrime n)` is `p + 2` for a prime `p` that is `1`, `3` or `5` modulo `8`, and
`p - 6` for `p = 7` modulo `8`.  The conjecture is that every `k` is attained as the number
of prime factors, with multiplicity, of some `a n`.

The uniform step is open: for each `k` it asks for a prime `p` whose shifted value
`p + 2` or `p - 6` has exactly `k` prime factors, so a proof of the cofactor's primality
is a shifted-prime (parity barrier) problem.  What is verified here is `k = 0, ..., 12`,
each from one explicit prime and one kernel computation of `Nat.primeFactorsList`; only the
tail `k ≥ 13` remains, split by the parity of `k`.

* `H1`: the conjecture for odd `k ≥ 13`;
* `H2`: the conjecture for even `k ≥ 13`.
-/

namespace OMA.R_oeis_a108763_R1

open OMA.S_oeis_a108763

/-- The conjecture for odd `k` from thirteen on. -/
def H1 : Prop := ∀ k : ℕ, 13 ≤ k → Odd k →
  ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = k

/-- The conjecture for even `k` from thirteen on. -/
def H2 : Prop := ∀ k : ℕ, 13 ≤ k → Even k →
  ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = k

/-- The index of a prime is the number of smaller primes. -/
lemma nthPrime_eq_of_prime (p : ℕ) (hp : Nat.Prime p) :
    nthPrime (Nat.count Nat.Prime p + 1) = p := by
  unfold nthPrime
  have h : Nat.count Nat.Prime p + 1 - 1 = Nat.count Nat.Prime p := by omega
  rw [h, Nat.nth_count hp]

/-- That index is a valid `n`: it exceeds one. -/
lemma nthPrime_index_gt_one (p : ℕ) (h3 : 3 ≤ p) :
    1 < Nat.count Nat.Prime p + 1 := by
  have hp2 : 0 < Nat.count Nat.Prime p := by
    rw [Nat.pos_iff_ne_zero, Nat.count_ne_iff_exists]
    exact ⟨2, by omega, by norm_num⟩
  omega

lemma case0 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 0 := by
  refine ⟨Nat.count Nat.Prime 7 + 1, nthPrime_index_gt_one 7 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 7 (by norm_num)]
  decide +kernel

lemma case1 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 1 := by
  refine ⟨Nat.count Nat.Prime 3 + 1, nthPrime_index_gt_one 3 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 3 (by norm_num)]
  decide +kernel

lemma case2 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 2 := by
  refine ⟨Nat.count Nat.Prime 13 + 1, nthPrime_index_gt_one 13 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 13 (by norm_num)]
  decide +kernel

lemma case3 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 3 := by
  refine ⟨Nat.count Nat.Prime 43 + 1, nthPrime_index_gt_one 43 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 43 (by norm_num)]
  decide +kernel

lemma case4 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 4 := by
  refine ⟨Nat.count Nat.Prime 313 + 1, nthPrime_index_gt_one 313 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 313 (by norm_num)]
  decide +kernel

lemma case5 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 5 := by
  refine ⟨Nat.count Nat.Prime 241 + 1, nthPrime_index_gt_one 241 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 241 (by norm_num)]
  decide +kernel

lemma case6 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 6 := by
  refine ⟨Nat.count Nat.Prime 1213 + 1, nthPrime_index_gt_one 1213 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 1213 (by norm_num)]
  decide +kernel

lemma case7 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 7 := by
  refine ⟨Nat.count Nat.Prime 3643 + 1, nthPrime_index_gt_one 3643 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 3643 (by norm_num)]
  decide +kernel

lemma case8 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 8 := by
  refine ⟨Nat.count Nat.Prime 15307 + 1, nthPrime_index_gt_one 15307 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 15307 (by norm_num)]
  decide +kernel

lemma case9 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 9 := by
  refine ⟨Nat.count Nat.Prime 19681 + 1, nthPrime_index_gt_one 19681 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 19681 (by norm_num)]
  decide +kernel

lemma case10 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 10 := by
  refine ⟨Nat.count Nat.Prime 255877 + 1, nthPrime_index_gt_one 255877 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 255877 (by norm_num)]
  decide +kernel

lemma case11 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 11 := by
  refine ⟨Nat.count Nat.Prime 1673053 + 1, nthPrime_index_gt_one 1673053 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 1673053 (by norm_num)]
  decide +kernel

lemma case12 : ∃ n : ℕ, 1 < n ∧ primeFactorCount (rot8 (nthPrime n)) = 12 := by
  refine ⟨Nat.count Nat.Prime 885733 + 1, nthPrime_index_gt_one 885733 (by norm_num), ?_⟩
  rw [nthPrime_eq_of_prime 885733 (by norm_num)]
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108763.main := by
  intro h1 h2 k
  by_cases hk : k < 13
  · interval_cases k
    · exact case0
    · exact case1
    · exact case2
    · exact case3
    · exact case4
    · exact case5
    · exact case6
    · exact case7
    · exact case8
    · exact case9
    · exact case10
    · exact case11
    · exact case12
  · push Not at hk
    rcases Nat.even_or_odd k with he | ho
    · exact h2 k hk he
    · exact h1 k hk ho

end OMA.R_oeis_a108763_R1
