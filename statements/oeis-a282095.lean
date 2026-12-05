import Mathlib

/-!
# A282095: Larger member of a coprime pair (x,y) which solves x^2 + y^2 = z^3 with positive x, y and z.

Source: https://oeis.org/A282095
Credit: @xor2k

R. J. Mathar (Feb 06 2017), in the comments of A282095:
  The ordered values of the bases of the cubes, z, are a subsequence of (and conjecturally the
  same as) A008846.

Conventions:
* A solution is a triple of positive integers x, y, z with gcd(x, y) = 1 and x^2 + y^2 = z^3, as
  in the name of the entry. `bases` is the set of all z occurring in a solution.
* A282095 itself is `a`: the larger members y (x <= y) of the coprime pairs, in increasing order,
  offset 1, a(n) = `Nat.nth (· ∈ larger) (n - 1)`; it is given for reference only, the conjecture
  concerns the bases z.
* A008846 is defined by its name, Hypotenuses of primitive Pythagorean triangles: the c for which
  there are positive integers a, b with gcd(a, b) = 1 and a^2 + b^2 = c^2.
* Both sets are sets of positive integers, ordered increasingly; the ordered list of the bases is a
  subsequence of A008846 exactly when `bases ⊆ A008846`, and the same sequence exactly when the
  sets are equal. The conjecture (which contains the subsequence claim) is stated as the set
  equality `bases = A008846`.

Numerical check: a Python copy of the definitions gives for `a`
11, 46, 52, 117, 142, 198, 236, 286, 415, 488, 524, 549, 621, 666, 835, 873, 908, 970, 1001, 1199, ...;
compared with DATA: identical for all 46 terms of the DATA field. For A008846 it gives
5, 13, 17, 25, 29, 37, 41, 53, 61, 65, 73, 85, 89, 97, 101, 109, 113, 125, 137, 145, ...;
compared with DATA: identical for all 57 terms of the DATA field. The sets `bases` and A008846
agree up to 600.
-/

namespace OMA.S_oeis_a282095

/-- (x, y, z) is a solution: positive, x and y coprime, x^2 + y^2 = z^3. -/
def IsSol (x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ Nat.Coprime x y ∧ x ^ 2 + y ^ 2 = z ^ 3

/-- The larger members y (with x ≤ y) of the coprime pairs. -/
def larger : Set ℕ := {y | ∃ x z, x ≤ y ∧ IsSol x y z}

/-- A282095 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (· ∈ larger) (n - 1)

/-- The bases z of the cubes. -/
def bases : Set ℕ := {z | ∃ x y, IsSol x y z}

/-- A008846: hypotenuses of primitive Pythagorean triangles. -/
def A008846 : Set ℕ :=
  {c | ∃ p q, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ p ^ 2 + q ^ 2 = c ^ 2}

/-- Mathar's conjecture: the bases of the cubes are exactly the terms of A008846. -/
theorem main : bases = A008846 := by
  sorry

end OMA.S_oeis_a282095
