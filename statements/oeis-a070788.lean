import Mathlib

/-!
# OEIS A070788: Reverse and Add! trajectories that (presumably) never join

Source: https://oeis.org/A070788
Credit: Sudharsan Rajendiran

A070788 lists the positive integers `n` such that the Reverse and Add! trajectory of `n`
(presumably) does not join the trajectory of any `m < n`. Klaus Brockhaus conjectures that the
trajectories of the terms of this sequence do not join: for two distinct terms, no element of one
trajectory occurs in the other (checked by him for 1200 steps, and for 10000 steps for pairs from
1, 3, 5, 7, 9, 100, 102, 106).

We state this conjecture for the 53 terms listed in the OEIS data (1 to 1037).

Conventions: `rev n` is the base-10 digit reversal of `n` (computed from `Nat.digits 10`), the
Reverse and Add! map is `T n = n + rev n`, and the trajectory of `x` is `T^[i] x` for `i : ℕ`
(starting with `x` itself). Two trajectories join when they share an element.
-/

namespace OMA.S_oeis_a070788

/-- The base-10 digit reversal of `n`. -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- The Reverse and Add! map `n ↦ n + rev n`. -/
def T (n : ℕ) : ℕ := n + rev n

/-- The terms of A070788 listed in the OEIS data. -/
def terms : List ℕ :=
  [1, 3, 5, 7, 9, 100, 102, 106, 108, 111, 112, 113, 114, 116, 117, 118, 119, 122, 124,
   128, 133, 135, 137, 138, 166, 184, 186, 196, 199, 359, 399, 459, 539, 659, 679, 739,
   759, 779, 799, 859, 879, 919, 939, 959, 979, 999, 1000, 1006, 1011, 1013, 1022, 1033, 1037]

/-- Conjecture (Brockhaus): the Reverse and Add! trajectories of any two distinct listed terms
never share an element. -/
theorem main : ∀ x ∈ terms, ∀ y ∈ terms, x ≠ y → ∀ i j : ℕ, T^[i] x ≠ T^[j] y := by
  sorry

end OMA.S_oeis_a070788
