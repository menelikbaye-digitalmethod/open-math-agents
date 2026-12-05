import Mathlib
/-
# A380137: maximum multiplicative persistence (base 10 instance)

Source: https://oeis.org/A380137

For a positive integer `n`, its multiplicative persistence is the number of
times the decimal digits must be multiplied together before a single digit
is reached.  The OEIS entry collects the conjectured maxima of this
quantity for every base `b >= 2`.  The value for base 10 is 11, attained
by 277777788888899, and it is a well-known open problem whether any
integer has persistence greater than 11 in base 10.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We define the digit product (zeros included, so a zero digit ends the
process) and its iterates, and state the base 10 case of the conjecture:
every integer reaches a single digit in at most 11 iterations, and 11 is
actually attained.  The body remains `sorry` pending human review.

Numerical checks: 277777788888899 indeed needs 11 iterations; an exhaustive
scan below 10 ^ 7 found maximum persistence 8; random integers with up to
500 bits never exceeded persistence 2.
-/
namespace OMA.S_oeis_a380137

def digitProduct (n : ℕ) : ℕ := (Nat.digits 10 n).prod

def iterDigitProduct (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => digitProduct (iterDigitProduct n k)

theorem main :
    (∃ n : ℕ, ¬ (∃ k ≤ 10, iterDigitProduct n k < 10)) ∧
      ∀ n : ℕ, ∃ k ≤ 11, iterDigitProduct n k < 10 := by
  sorry

end OMA.S_oeis_a380137
