import Mathlib

/-!
# OEIS A110434: every number ending in 1, 3, 7 or 9 is a term

Source: https://oeis.org/A110434

Credit: @max-otc

Claim: every positive integer m with m ≡ 1, 3, 7, 9 (mod 10) occurs as a term of A110434.
Conventions: offset 1. Term n must end in the digit 1, 3, 7, 9, 1, 3, ... (cycling with n). Each term is the
smallest unused positive integer with that last digit such that the concatenation of all terms so far is prime.
This reading is inferred from the listed data (11, 3, 17, 49, 51, ...).
Not stated here: the comment about pseudoprimality checks.
-/

namespace OMA.S_oeis_a110434

/-- Required last digit of the term whose 0-based position is `n`: 1,3,7,9,1,3,7,9,... -/
def lastDigit (n : ℕ) : ℕ := [1, 3, 7, 9].getD (n % 4) 1

/-- Concatenation of `N` followed by `k` (decimal). -/
def cat (N k : ℕ) : ℕ := N * 10 ^ (Nat.log 10 k + 1) + k

/-- The next term (0-based position `n`), given the concatenation so far `s.1` and the set `s.2` of used terms. -/
noncomputable def step (n : ℕ) (s : ℕ × Finset ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k % 10 = lastDigit n ∧ k ∉ s.2 ∧ (cat s.1 k).Prime}

/-- State after `n` terms: (concatenation so far, set of used terms). -/
noncomputable def state : ℕ → ℕ × Finset ℕ
  | 0 => (0, ∅)
  | n + 1 => (cat (state n).1 (step n (state n)), insert (step n (state n)) (state n).2)

/-- A110434 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := step (n - 1) (state (n - 1))

theorem main : ∀ m : ℕ, m % 10 ∈ ({1, 3, 7, 9} : Finset ℕ) → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a110434
