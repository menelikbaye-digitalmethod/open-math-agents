import Mathlib
/-
# A094189: primes between `n ^ 2 - n` and `n ^ 2`

Source: https://oeis.org/A094189

The sequence counts the primes in the closed interval
`[n ^ 2 - n, n ^ 2]`.  The entry conjectures that for every `n > 11`
this count exceeds `1`; the stronger Oppermann conjecture asserts a
positive count for every `n > 1`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state the conjectured lower bound.  An independent sieve reproduced
all `10000` published values exactly and found no violation of the
bound for `12 <= n <= 10000`.  The body remains `sorry` pending human
review.
-/
namespace OMA.S_oeis_a094189

/-- The number of primes between `n ^ 2 - n` and `n ^ 2`, inclusive. -/
noncomputable def oppermannCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc (n * n - n) (n * n)).filter (fun p => Nat.Prime p)).card

/-- Conjecture: for every `n > 11` the interval `[n ^ 2 - n, n ^ 2]`
contains more than one prime. -/
theorem main :
    ∀ n : ℕ, 11 < n → 1 < oppermannCount n := by
  sorry

end OMA.S_oeis_a094189
