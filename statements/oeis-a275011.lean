import Mathlib

/-!
# A275011: primes avoiding square differences with all earlier terms

Source: https://oeis.org/A275011
Credit: @jarrettbranch

A275011 is `a(1) = 2`; for `n > 1`, `a(n)` is the least prime `p > a(n-1)` such that none of
`p - a(1), ..., p - a(n-1)` is a square: `2, 5, 7, 13, 19, 31, 37, ...`. The entry records:
*I conjecture that the sequence is infinite (in fact for any initial term).*

Conventions:
* For an initial term `t`, `terms t n` is the list of the first `n + 1` terms, each later term
  being the least prime `p` above the previous one with `p - x` not a perfect square for every
  earlier `x`. If no such prime exists, `sInf` gives `0` and the sequence stops.
* "The sequence is infinite" means that a next term always exists. "Any initial term" is read as
  any positive integer `t` (A275011 itself has `t = 2`). `main` states this.
-/

namespace OMA.S_oeis_a275011

/-- `p` can follow the list `L`: it is a prime larger than every entry, and `p - x` is not a square
for each entry `x`. -/
def Admissible (L : List ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ (∀ x ∈ L, x < p) ∧ ∀ x ∈ L, ¬ IsSquare (p - x)

/-- The first `n + 1` terms of the greedy sequence with initial term `t`. -/
noncomputable def terms (t : ℕ) : ℕ → List ℕ
  | 0 => [t]
  | n + 1 => let L := terms t n; L ++ [sInf {p | Admissible L p}]

/-- OEIS A275011 conjecture: for every positive initial term the sequence is infinite, i.e. an
admissible next prime always exists. -/
theorem main : ∀ t : ℕ, 1 ≤ t → ∀ n : ℕ, ∃ p : ℕ, Admissible (terms t n) p := by
  sorry

end OMA.S_oeis_a275011
