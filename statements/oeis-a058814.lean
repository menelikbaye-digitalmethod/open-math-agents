import Mathlib

/-!
# A058814: Numbers dividing the decimal digit count of their factorial

Source: https://oeis.org/A058814
Credit: @jsnider3

Robert G. Wilson v, Feb 04 2013:
`Conjecture: There exist at least two contiguous terms for each k > 0, sometimes three contiguous terms, but never four.`

Conventions:
* A058814 lists positive integers in increasing order, with offset 1. The variable n
  below is a listed value. Its factorial has exactly `digitCount n` base-ten digits.
* We read k as the positive integer quotient of the digit count by n. A contiguous
  pair or triple consists of consecutive integers with the given quotient, as in
  22, 23, 24 for k = 1 and 266, 267, 268 for k = 2. The isolated term 1 also has k = 1.
* `Sometimes` means that at least one such triple occurs. `Never four` excludes any
  four consecutive integers from all being terms of the sequence.
-/

namespace OMA.S_oeis_a058814

def digitCount (n : ℕ) : ℕ := (Nat.digits 10 n.factorial).length

def hasQuotient (k n : ℕ) : Prop := 0 < n ∧ digitCount n = k * n

theorem main :
    (∀ k : ℕ, 0 < k → ∃ n : ℕ, hasQuotient k n ∧ hasQuotient k (n + 1)) ∧
    (∃ k n : ℕ, 0 < k ∧ ∀ i < 3, hasQuotient k (n + i)) ∧
    (¬ ∃ n : ℕ, 0 < n ∧ ∀ i < 4, (n + i) ∣ digitCount (n + i)) := by
  sorry

end OMA.S_oeis_a058814
