import Mathlib

/-! Number of lines on a weak del Pezzo surface.
Source: https://mathoverflow.net/questions/418738

In the numerical intersection-pairing description of split weak del Pezzo
surfaces, a line class has square −1, anticanonical degree one, and
nonnegative intersection with every effective root (class of a −2 curve).
Degree eight includes both the quadric and the one-point blowup of the plane.
-/
namespace OMA.S_mo_418738

def LineClasses {L : Type} (I : L → L → ℤ) (a : L) (roots : Set L) : Set L :=
  {x | I x x = -1 ∧ I a x = 1 ∧ ∀ r ∈ roots, 0 ≤ I r x}

def quadric (x y : ℤ × ℤ) : ℤ := x.1 * y.2 + x.2 * y.1

def blowup (x y : ℤ × ℤ) : ℤ := x.1 * y.1 - x.2 * y.2

theorem main : ¬ ∃ f : ℤ → ℕ,
    (LineClasses quadric (2, 2) ∅).ncard = f (quadric (2, 2) (2, 2)) ∧
    (LineClasses blowup (3, -1) ∅).ncard = f (blowup (3, -1) (3, -1)) := by sorry

end OMA.S_mo_418738
