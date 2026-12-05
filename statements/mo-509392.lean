import Mathlib

/-!
# Long domino-respecting paths in a square grid

Source: https://mathoverflow.net/questions/509392

Dömötör Pálvölgyi asks for the asymptotic length guaranteed for every partial
domino packing on an n by n grid. His follow-up explicitly asks whether the
quadratic bound for full tilings extends to arbitrary partial packings. We
state that quadratic alternative. A path uses a domino only by traversing its
edge, including when it meets the domino at a path endpoint. Length counts
cells; counting edges instead changes the length of a nonempty path by one.
-/

namespace OMA.S_mo_509392

abbrev Cell := ℕ × ℕ

def onBoard (n : ℕ) (p : Cell) : Prop := p.1 < n ∧ p.2 < n

/-- Horizontal or vertical adjacency in the unit grid. -/
def adjacent (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2+1 = q.2 ∨ q.2+1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1+1 = q.1 ∨ q.1+1 = p.1))

/-- A domino exchanges its two cells. Uncovered cells are fixed points. -/
def packing (n : ℕ) (mate : Cell → Cell) : Prop :=
  ∀ p, onBoard n p →
    onBoard n (mate p) ∧ mate (mate p) = p ∧ (mate p = p ∨ adjacent p (mate p))

/-- The two cells occur consecutively, in either order. -/
def usesEdge (p q : Cell) (path : List Cell) : Prop :=
  [p,q] <:+: path ∨ [q,p] <:+: path

def respectingPath (n : ℕ) (mate : Cell → Cell) (path : List Cell) : Prop :=
  (∀ p ∈ path, onBoard n p) ∧ path.Nodup ∧ path.IsChain adjacent ∧
  (∀ p ∈ path, mate p ≠ p → usesEdge p (mate p) path)

/-- Is a fixed positive fraction of the entire board always attainable? -/
theorem main : ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ mate : Cell → Cell, packing n mate →
      ∃ path : List Cell, respectingPath n mate path ∧ n^2 ≤ C * path.length := by
  sorry

end OMA.S_mo_509392
