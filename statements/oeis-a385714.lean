import Mathlib

/-!
# A385714: a(n) is the smallest positive integer k such that the Diophantine equation x^3 + y^3 + z^3 = k^n, where 0 < x < y < z has an integer solution, or -1 if no such integer exists.

Source: https://oeis.org/A385714
Credit: @xor2k

Chai Wah Wu (Jul 15 2025), in the formula section of A385714, three separately labelled conjectures:
  Conjecture: if n >= 24 and n == 0 (mod 3), then a(n) = 2. Verified for n <= 69.
  Conjecture: if n >= 23 and n == 2 (mod 3), then a(n) = 3. Verified for n <= 44.
  Conjecture: if n >= 7 and n == 1 (mod 3), then a(n) = 6.

Stated here: the first and the second conjecture, each completely, with the ranges of the entry,
as a conjunction. Left out: the third conjecture (n >= 7, n == 1 (mod 3) implies a(n) = 6). It is
a separate sentence with its own label, about a disjoint residue class of n, and it is an open
problem (it needs that none of 2^n, 3^n, 4^n, 5^n is a sum of three distinct positive cubes for
all such n); the first two do not depend on it. (The entry also carries a later remark by
D. A. Corneth proving the first conjecture.)

Conventions:
* Offset 1. `R n` is the set of positive integers k for which x^3 + y^3 + z^3 = k^n has a solution
  in integers 0 < x < y < z (so x, y, z are taken in ℕ).
* `a n` is the least element of `R n`, as `sInf (R n)`. The value -1 of the entry for an empty set
  is not modelled (sInf of the empty set is 0 here); this does not affect the claims, since
  `a n = 2` and `a n = 3` can only hold when `R n` is nonempty with that least element.

Numerical check: an exhaustive search following this definition gives
36, 6, 6, 11, 6, 3, 6, 6, 3, 6, 6, 3, 6, 6, 3, 6, 6, 3, 6, 6, 3, 6, 3, 2 for n = 1..24;
compared with DATA: identical for the first 24 terms.
-/

namespace OMA.S_oeis_a385714

/-- The positive k such that k^n is a sum of three distinct positive cubes. -/
def R (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ x ^ 3 + y ^ 3 + z ^ 3 = k ^ n}

/-- A385714 (offset 1): the smallest element of `R n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf (R n)

/-- Wu's first and second conjecture. -/
theorem main : (∀ n : ℕ, 24 ≤ n → n % 3 = 0 → a n = 2) ∧
    (∀ n : ℕ, 23 ≤ n → n % 3 = 2 → a n = 3) := by
  sorry

end OMA.S_oeis_a385714
