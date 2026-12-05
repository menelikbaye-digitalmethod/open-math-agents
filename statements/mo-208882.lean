import Mathlib
/-!
https://mathoverflow.net/questions/208882 asks whether the whole Tutte
polynomial has a determinant representation. For an edge set E and
rank function r (in particular the rank of the graphic matroid), use its
rank-nullity subset expansion. The bordered matrix has a constant identity
block and separates x from y. Its entries do not use the target polynomial.
This algebraic identity also works for arbitrary set functions.
-/
namespace OMA.S_mo_208882
noncomputable section
open Matrix Finset

def left {E R : Type} [Fintype E] [CommRing R] (r : Finset E → ℕ) (x : R)
    (s : Finset E) := (x-1)^(r univ-r s)

def right {E R : Type} [CommRing R] (r : Finset E → ℕ) (y : R)
    (s : Finset E) := (y-1)^(s.card-r s)

def tutte {E R : Type} [Fintype E] [CommRing R] (r : Finset E → ℕ) (x y : R) : R :=
  ∑ s : Finset E, left r x s * right r y s

def border {E R : Type} [Fintype E] [DecidableEq E] [CommRing R]
    (r : Finset E → ℕ) (x y : R) : Matrix (Finset E ⊕ Unit) (Finset E ⊕ Unit) R :=
  Matrix.fromBlocks 1 (fun s _ => right r y s) (fun _ s => -left r x s) 0

theorem main : ∀ {E R : Type} [Fintype E] [DecidableEq E] [CommRing R]
    (r : Finset E → ℕ) (x y : R), (border r x y).det = tutte r x y := by
  sorry
end
end OMA.S_mo_208882
