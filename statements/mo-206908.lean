import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Presentation of the Rybnikov matroid

Source: https://mathoverflow.net/questions/206908

The matroid comes from the configuration `C₁₃` in §4 of Rybnikov's original
preprint (https://arxiv.org/abs/math/9805056v1). Its ground elements are the
lines of two MacLane configurations, with labels `0`, `1`, and `2` shared.
Labels `3` through `7` in the second copy become `8` through `12`, respectively.
The coordinate labels in §3 of the revised paper
(https://arxiv.org/abs/math/9805056v2) index each copy by the nonzero points of
the affine plane over `𝔽₃`. For distinct `P` and `Q`, the third point on their
affine line is `P + 2 (Q - P) = -P - Q`, so collinearity is tested by summing
the three points.

The concurrent triples in `C₁₃` come from the collinear triples in the two
copies. Each new intersection between unshared lines from different copies
is incident with just two lines. The independence condition in `main` encodes
this incidence structure for all subsets. The conclusion gives the ground
set, rank, and an explicit list of the triples to exclude from the bases.
-/

namespace OMA.S_mo_206908

/-- The two coordinate functions for the MacLane labels in Rybnikov's paper. -/
def macLaneX : Fin 8 → ZMod 3 := ![2, 0, 1, 2, 2, 1, 0, 1]

def macLaneY : Fin 8 → ZMod 3 := ![2, 1, 0, 0, 1, 2, 2, 1]

/-- The three-element collinear subsets of the punctured affine plane. -/
def macLaneTriples : Finset (Finset (Fin 8)) :=
  ((Finset.univ : Finset (Fin 8)).powersetCard 3).filter fun T =>
    T.sum macLaneX = 0 ∧ T.sum macLaneY = 0

/-- Relabel the second copy, keeping the labels on the shared triple. -/
def secondLabel : Fin 8 → Fin 13 := ![0, 1, 2, 8, 9, 10, 11, 12]

/-- The triple incidences in the two glued copies of the MacLane configuration. -/
def concurrentTriples : Finset (Finset (Fin 13)) :=
  (macLaneTriples.image (fun T => T.image (Fin.castLE (by decide : 8 ≤ 13)))) ∪
    (macLaneTriples.image (fun T => T.image secondLabel))

/-- The dependent triples, written in the preprint's numbering. -/
def excludedTriples : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {0, 8, 9}, {0, 10, 11},
   {1, 3, 5}, {1, 4, 7}, {1, 8, 10}, {1, 9, 12},
   {2, 4, 6}, {2, 5, 7}, {2, 9, 11}, {2, 10, 12}, {3, 6, 7}, {8, 11, 12}}

/-- The Rybnikov matroid has ground set `Fin 13`, rank three, and all triples
as bases except the fifteen listed in `excludedTriples`. -/
theorem main :
    ∃ M : Matroid (Fin 13),
      (∀ B : Finset (Fin 13), M.Indep (↑B : Set (Fin 13)) ↔
        B.card ≤ 3 ∧ ∀ T ∈ concurrentTriples, ¬ T ⊆ B) ∧
      M.E = Set.univ ∧ M.eRank = 3 ∧
      ∀ B : Finset (Fin 13), M.IsBase (↑B : Set (Fin 13)) ↔
        B.card = 3 ∧ B ∉ excludedTriples := by sorry

end OMA.S_mo_206908
