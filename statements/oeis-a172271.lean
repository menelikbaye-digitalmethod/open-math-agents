import Mathlib

/-!
# A172271: Smaller member p of a twin prime pair (p,p+2) with a cube sum N^3.

Source: https://oeis.org/A172271
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A172271 (Eva-Maria Zschorn
(e-m.zschorn(AT)zaschendorf.km3.de), Jan 30 2010): It is conjectured that this sequence is
infinite.

Conventions:
* The sequence has offset 1 (data 3, 107, 2634011, 29659499, 57395627, 104792291, 271669247,
  485149499, 568946591, 588791807, 752530067, 863999999, ...).
* The sum of the twin prime pair (p, p+2) is p + (p + 2); it is a cube N^3 of a natural number N.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a172271

/-- p is a term of A172271. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ ∃ N : ℕ, p + (p + 2) = N ^ 3

/-- The conjecture recorded in A172271. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a172271
