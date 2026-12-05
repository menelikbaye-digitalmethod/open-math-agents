import Mathlib

/-!
Source: https://mathoverflow.net/questions/138635
Credit: @joaonevess

The question asks: I have a set of $n$, $d$-dimensional hyperrectangles which
may be overlapping in arbitrary ways. I would like to partition the area
covered by this set into a set of non-overlapping hyperrectangles.
The asker is first and foremost interested in any correct algorithm and
mentions optimality as a bonus.

The answer that extends all hyperrectangle boundaries, enumerates the
resulting rectangles and prunes those outside the covering space gives the
algorithm below. As in the answers about coordinate cuts and Cartesian
products of intervals, the input consists of axis-parallel orthotopes.
Coordinates of the input boxes are closed bounded intervals. The output uses
open intervals between successive endpoints and singleton intervals on cut
planes, so that even boundary points belong to exactly one output piece.
Singleton factors account for the exact set partition. Unbounded grid
pieces can be omitted because they cannot lie in an input box.

In each coordinate the algorithm gathers the finitely many endpoints and
tests pairs of endpoints for adjacency, also keeping each endpoint itself.
It takes the finite Cartesian product of the resulting interval choices
and keeps pieces whose endpoints lie in a common input box. These finite
operations use order comparisons on the coordinates. The theorem states
that the pieces are nonempty and partition exactly the original union in
real d-space. The proof also checks the boundary case of a point on a cut.
-/

namespace OMA.S_mo_138635

def endpoints {α : Type} [LinearOrder α] {n d : ℕ}
    (lo hi : Fin n → Fin d → α) (j : Fin d) : Finset α :=
  (Finset.univ.image fun i => lo i j) ∪ (Finset.univ.image fun i => hi i j)

def cells {α : Type} [LinearOrder α] (s : Finset α) : Finset (α × α) :=
  (s ×ˢ s).filter fun p =>
    p.1 = p.2 ∨ (p.1 < p.2 ∧ ∀ t ∈ s, ¬ (p.1 < t ∧ t < p.2))

def inCell {α : Type} [LinearOrder α] (p : α × α) (x : α) : Prop :=
  p.1 ≤ x ∧ x ≤ p.2 ∧ (p.1 = p.2 ∨ p.1 < x ∧ x < p.2)

def pieces {α : Type} [LinearOrder α] {n d : ℕ}
    (lo hi : Fin n → Fin d → α) : Finset (Fin d → α × α) :=
  (Fintype.piFinset fun j => cells (endpoints lo hi j)).filter fun p =>
    ∃ i : Fin n, ∀ j, lo i j ≤ (p j).1 ∧ (p j).2 ≤ hi i j

theorem main : ∀ (n d : ℕ) (lo hi : Fin n → Fin d → ℝ),
    (∀ i j, lo i j ≤ hi i j) →
    (∀ p ∈ pieces lo hi, ∃ x : Fin d → ℝ, ∀ j, inCell (p j) (x j)) ∧
      ∀ x : Fin d → ℝ, (∃ i, ∀ j, lo i j ≤ x j ∧ x j ≤ hi i j) ↔
        ∃! p : Fin d → ℝ × ℝ, p ∈ pieces lo hi ∧ ∀ j, inCell (p j) (x j) := by
  sorry

end OMA.S_mo_138635
