import Mathlib

/-! # Matsusaka's big theorem — https://mathoverflow.net/questions/401814

We test the proposed bound on the smooth projective toric surface with fan
the four coordinate quadrants (the product of two projective lines). Use its
toric divisor presentation: the Picard group is the bidegree lattice, the
ruling classes have square zero and mutual intersection one, and the
canonical divisor is minus the sum of the four invariant prime divisors.
We use the toric chart criterion for a very ample divisor: the distinguished
character at each maximal cone must be a section, and global section
characters divided by it must generate the coordinate semigroup there.
Thus the test below is made on section lattices, not an assumed positivity
predicate. All four charts use inward coordinates for their semigroups.
-/
namespace OMA.S_mo_401814

abbrev Pic := ℤ × ℤ

def inter (D E : Pic) : ℤ := D.1 * E.2 + D.2 * E.1

def canonical : Pic := (-2,-2)

/-- Character indices of the global sections of O(a,b), i.e. the lattice
points satisfying the four invariant-divisor inequalities. -/
def sections (D : Pic) : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.1 ≤ D.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ D.2}

/-- Exponents in the local frame at one of the four fixed points. -/
def chartExp (D : Pic) (s t : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  (if s then D.1 - p.1 else p.1, if t then D.2 - p.2 else p.2)

def VeryAmple (D : Pic) : Prop := ∀ s t : Bool,
  let E := chartExp D s t '' sections D
  (0,0) ∈ E ∧ ∀ i j : ℕ, ((i : ℤ),(j : ℤ)) ∈ AddSubmonoid.closure E

def Ample (D : Pic) : Prop := ∃ m : ℕ, 0 < m ∧ VeryAmple (m • D)

/-- The claimed uniformity restricted to *all* line bundles on this fixed surface. -/
theorem main : ∃ bound : ℤ → ℤ → ℤ → ℤ, ∀ L M : Pic, Ample L → ∀ l : ℤ,
    bound (inter L L) (inter canonical L) (inter M L) ≤ l → VeryAmple (l • L - M) := by sorry

end OMA.S_mo_401814
