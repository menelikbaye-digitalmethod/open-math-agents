import Mathlib
/-
# A394657: decompositions into A393798 primes

Source: https://oeis.org/A394657

A393798 is the greedy sequence of primes starting at `2` in which each
successive gap is a `3`-smooth number (of the form `2 ^ a * 3 ^ b`).
The present entry counts representations of `2n` as an unordered sum of
two terms of that sequence; its conjecture is that the count is always
positive for `n >= 3`, a strengthening of Goldbach's conjecture.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize the conjecture directly over the inductively defined set of
greedy terms.  An independent sieve computation reproduced all `85`
published counts, and no counterexample occurred for `n <= 5000`.  The
body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a394657

/-- Natural numbers of the form `2 ^ a * 3 ^ b`. -/
def is3Smooth (m : ℕ) : Prop := ∃ a b : ℕ, m = 2 ^ a * 3 ^ b

/-- The greedy sequence A393798: start at `2`, then repeatedly jump to
the least larger prime whose gap from the previous term is `3`-smooth. -/
inductive InGrimm : ℕ → Prop
  | start : InGrimm 2
  | step : ∀ p q : ℕ, InGrimm p → Nat.Prime q → p < q → is3Smooth (q - p) →
      (∀ r : ℕ, p < r → r < q → Nat.Prime r → ¬ is3Smooth (r - p)) →
      InGrimm q

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∃ p q : ℕ, InGrimm p ∧ InGrimm q ∧ p + q = 2 * n := by
  sorry

end OMA.S_oeis_a394657
