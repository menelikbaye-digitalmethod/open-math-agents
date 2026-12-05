import Mathlib

/-!
# Unique dissection into congruent convex pieces

Question: https://mathoverflow.net/questions/471819
Proposed range: https://mathoverflow.net/a/485847

The cut is recorded by the unordered collection of closed polygonal pieces.
Reordering the pieces or subdividing a drawn cut segment does not change the dissection.
Each piece has nonempty interior, and congruence allows any Euclidean isometry.
-/

namespace OMA.S_mo_471819

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsPolygon (P : Set Plane) : Prop :=
  (interior P).Nonempty ∧ ∃ vertices : Finset Plane,
    P = convexHull ℝ (vertices : Set Plane)

def IsDissection (n : ℕ) (P : Set Plane) (pieces : Set (Set Plane)) : Prop :=
  pieces.Finite ∧ pieces.ncard = n ∧ ⋃₀ pieces = P ∧
    (∀ A ∈ pieces, IsPolygon A) ∧
    (∀ A ∈ pieces, ∀ B ∈ pieces,
      (A ≠ B → Disjoint (interior A) (interior B)) ∧
        ∃ e : Plane ≃ᵢ Plane, e '' A = B)

theorem main :
    ∀ n : ℕ, 2 < n → ∃ P : Set Plane, IsPolygon P ∧
      ∃! pieces : Set (Set Plane), IsDissection n P pieces := by
  sorry

end OMA.S_mo_471819
