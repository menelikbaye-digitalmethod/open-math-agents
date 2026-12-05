import Mathlib

/-!
# Relative-interior lattice points of the quintic simplex

Hülya Argüz and Thomas Prince, *On the cohomology groups of real Lagrangians
in Calabi-Yau threefolds*, lattice-point count in the proof of Theorem 7.4.
https://arxiv.org/abs/2002.03957

Translate the simplex in (3.1) by (1, 1, 1, 1) to the simplex with vertices
zero and five times the four coordinate vectors. Its scaled barycentric
coordinates are the four translated lattice coordinates and their slack
from five. In the relative interior of a face the coordinates at its
vertices are positive and sum to five, and all other coordinates are zero.
-/

namespace OMA.S_arxiv_2002_03957

open scoped BigOperators

/-- A face with k vertices is a k-element subset of the five vertices. -/
def faces (k : ℕ) : Finset (Finset (Fin 5)) :=
  (Finset.univ : Finset (Fin 5)).powersetCard k

/-- Scaled barycentric coordinates in the order of the chosen face vertices. -/
def InteriorPoint (k : ℕ) :=
  {x : Fin k → Fin 6 // (∀ i, 0 < (x i : ℕ)) ∧ ∑ i, (x i : ℕ) = 5}

instance (k : ℕ) : Fintype (InteriorPoint k) :=
  inferInstanceAs (Fintype {x : Fin k → Fin 6 //
    (∀ i, 0 < (x i : ℕ)) ∧ ∑ i, (x i : ℕ) = 5})

theorem main :
    (faces 2).card = 10 ∧ Fintype.card (InteriorPoint 2) = 4 ∧
    (faces 3).card = 10 ∧ Fintype.card (InteriorPoint 3) = 6 := by
  sorry

end OMA.S_arxiv_2002_03957
