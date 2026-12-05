import Mathlib

/-!
# A124254: Forest-and-trees problem: number of trees visible

Source: https://oeis.org/A124254

Definition (from the comments of the entry): In an arbitrarily large pine plantation, a tree
with a trunk of radius 1/n is located at each of the lattice points of a square lattice (whose
rows are spaced one unit apart), except for one empty lattice point at the center of the
plantation. How many tree trunks will be visible to an observer located at the empty lattice
point? By symmetry, the number must always be divisible by 8, so a(n) is defined to be
one-eighth of the number of visible tree trunks. (Each tree trunk is assumed to be a vertical
cylinder, centered at its respective lattice point. A tree trunk is considered visible unless
it is completely obscured from view by one or more other tree trunks.)

Conjecture (Andres Cicuttin, Feb 24 2023, in the comments of the entry):
a(n) is the number of pairs of coprime numbers (x,y) such that x <= y and x^2 + y^2 < n^2.

Formalization notes.
* Offset 2: the conjecture is stated for all n >= 2 (data 1, 2, 4, 5, 9, ... starts at n = 2).
* The problem is planar (vertical cylinders, horizontal lines of sight): the trunk at the
  lattice point p = (p1, p2) in Z^2 is the closed disc of radius 1/n about p in R x R. There
  is no trunk at the origin, where the observer stands.
* A trunk at q is visible if some point z of the trunk can be seen, i.e. the line-of-sight
  segment from the origin to z, { t z : 0 <= t <= 1 }, meets no other trunk. Discs are closed,
  so a line of sight that is merely tangent to another trunk counts as obscured; this matches
  the example of the entry (for n = 5 the trunk at (4,3) is completely obscured by the trunks
  at (3,2) and (1,1), each of which is tangent to the line 4y = 3x).
* a(n) is the number of visible trunks divided by 8 (natural number division; the entry says
  the number is divisible by 8).
* The pairs (x,y) of the conjecture are pairs of positive integers (the program of the entry
  enumerates 1 <= x <= y); coprime means gcd(x,y) = 1.
-/

namespace OMA.S_oeis_a124254

/-- The trunk of the tree at the lattice point p: the closed disc of radius 1/n about p. -/
def trunk (n : ℕ) (p : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {z | (z.1 - p.1) ^ 2 + (z.2 - p.2) ^ 2 ≤ (1 / (n : ℝ)) ^ 2}

/-- The trunk at q (there is a tree at every lattice point except the origin) is visible from
the origin: some point z of it is joined to the origin by a segment meeting no other trunk. -/
def IsVisible (n : ℕ) (q : ℤ × ℤ) : Prop :=
  q ≠ 0 ∧ ∃ z ∈ trunk n q, ∀ p : ℤ × ℤ, p ≠ 0 → p ≠ q →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t * z.1, t * z.2) ∉ trunk n p

/-- a(n): one-eighth of the number of visible tree trunks. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {q : ℤ × ℤ | IsVisible n q} / 8

theorem main : ∀ n : ℕ, 2 ≤ n →
    a n = Set.ncard {xy : ℕ × ℕ | 0 < xy.1 ∧ xy.1 ≤ xy.2 ∧ Nat.Coprime xy.1 xy.2 ∧
      xy.1 ^ 2 + xy.2 ^ 2 < n ^ 2} := by
  sorry

end OMA.S_oeis_a124254
