import Mathlib

/-!
# A066774: A066728(a(n))=3.

Source: https://oeis.org/A066774
Credit: @jsnider3

Formalizes the conjecture recorded in A066774:
Conjecture: the set of k such that a(k+1)-a(k)=2 is infinite.

Conventions:
* A066728(m) is the number of integers of the form (m+k+m*k)/(m-k) for k = 1, 2, ..., m-1. That
  quotient is strictly increasing in k, so distinct k give distinct values, and A066728(m) is the
  number of k in [1, m-1] for which m - k divides m + k + m*k (`c m`).
* A066774 lists the m with A066728(m) = 3 in increasing order, with offset 1; `Nat.nth` is
  0-indexed, so a(n) = `Nat.nth IsTerm (n - 1)`. This reproduces the listed terms
  4, 13, 15, 19, 21, 27, 31, ...
* The conjecture is stated for indices k >= 1: infinitely many k with a(k+1) = a(k) + 2.
-/

namespace OMA.S_oeis_a066774

/-- A066728(m): the number of k in [1, m-1] for which (m+k+m*k)/(m-k) is an integer. -/
def c (m : ℕ) : ℕ := ((Finset.Icc 1 (m - 1)).filter (fun k => (m - k) ∣ (m + k + m * k))).card

/-- m is a term of A066774. -/
def IsTerm (m : ℕ) : Prop := c m = 3

/-- A066774 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- The conjecture recorded in A066774. -/
theorem main : {k : ℕ | 1 ≤ k ∧ a (k + 1) = a k + 2}.Infinite := by
  sorry

end OMA.S_oeis_a066774
