import Mathlib

/-!
# Twin primes between `n^2` and `(n+2)^2` (OEIS A263204)

Source: https://oeis.org/A263204 (CC BY-SA 4.0).
Credit: @timehub-uk

`A263204(n)` is the number of twin prime pairs `{p, p + 2}` between `n^2` and `(n + 2)^2`. Part (i)
of the conjecture in the entry says that `A263204(n) > 0` except for `n = 26`: every such interval
contains a twin prime pair, and the one between `26^2 = 676` and `28^2 = 784` is the only one that
does not. That is `main`, stated for every `n ≥ 1` (the offset of the sequence).

Formalization notes:
* A pair lies between the two squares when `n^2 < p` and `p + 2 < (n + 2)^2`. Squares of positive
  integers are never prime, so strict and non-strict bounds give the same statement.
* The statement is an equivalence: it says both that the interval for `n = 26` has no twin prime
  pair and that every other interval has one.
* Checked numerically for `1 ≤ n ≤ 3000`: `n = 26` is the only interval without a twin prime pair.
-/

namespace OMA.S_oeis_a263204

/-- There is a twin prime pair `{p, p + 2}` strictly between `n^2` and `(n + 2)^2`. -/
def HasTwinPairBetween (n : ℕ) : Prop :=
  ∃ p : ℕ, n ^ 2 < p ∧ p + 2 < (n + 2) ^ 2 ∧ p.Prime ∧ (p + 2).Prime

/-- Part (i) of the conjecture of OEIS A263204: `A263204(n) > 0` exactly when `n ≠ 26`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (HasTwinPairBetween n ↔ n ≠ 26) := by
  sorry

end OMA.S_oeis_a263204
