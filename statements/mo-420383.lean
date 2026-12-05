import Mathlib

/-!
# The open star of a convex open set in a polyhedral subdivision is a ball

Source: https://mathoverflow.net/questions/420383

Credit: Sudharsan Rajendiran

Let `P` be an `n`-dimensional polytope and `𝒞` a polyhedral subdivision of `P`: a finite
collection of polytopes with union `P` such that the intersection of any two members is a common
face of both and itself lies in `𝒞`. Let `U` be a convex open set contained in the interior of
`P`, and `A` the union of the relative interiors of the members of `𝒞` that meet `U`. The asker
wants to prove that `A` is homeomorphic to a ball (a weaker homological version would also
satisfy them). We state the claim that `A` is homeomorphic to an open ball.

Formalization conventions.
* Space: `EuclideanSpace ℝ (Fin n)`. A polytope is the convex hull of a nonempty finite set;
  `P` has dimension `n` means its interior is nonempty.
* Faces are exposed faces (`IsExposed ℝ Q F`), which for polytopes are exactly the faces.
  The intersection condition is imposed for intersecting pairs (the empty face is not a
  polytope). We also assume, as is standard for polyhedral subdivisions, that every nonempty
  face of a member of `𝒞` is in `𝒞`; the question notes that `A` is open, which uses this.
* `U` is assumed nonempty (otherwise `A` is empty and the claim fails trivially).
* Relative interior is `intrinsicInterior ℝ Q`; a ball is `Metric.ball 0 1`.
-/

namespace OMA.S_mo_420383

/-- A polytope: the convex hull of a nonempty finite set. -/
def IsPolytope {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ S : Finset (EuclideanSpace ℝ (Fin n)), S.Nonempty ∧ Q = convexHull ℝ (S : Set _)

/-- `C` is a polyhedral subdivision of `P`. -/
def IsSubdivision {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n)))
    (C : Finset (Set (EuclideanSpace ℝ (Fin n)))) : Prop :=
  (∀ Q ∈ C, IsPolytope Q) ∧
  (⋃ Q ∈ C, Q) = P ∧
  (∀ Q ∈ C, ∀ R ∈ C, (Q ∩ R).Nonempty →
    IsExposed ℝ Q (Q ∩ R) ∧ IsExposed ℝ R (Q ∩ R) ∧ Q ∩ R ∈ C) ∧
  (∀ Q ∈ C, ∀ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty → IsExposed ℝ Q F → F ∈ C)

/-- The union of the relative interiors of the cells of `C` meeting `U`. -/
def openStar {n : ℕ} (C : Finset (Set (EuclideanSpace ℝ (Fin n))))
    (U : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ Q ∈ C, ⋃ (_ : (Q ∩ U).Nonempty), intrinsicInterior ℝ Q

theorem main :
    ∀ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) (C : Finset (Set (EuclideanSpace ℝ (Fin n))))
      (U : Set (EuclideanSpace ℝ (Fin n))),
      IsPolytope P → (interior P).Nonempty → IsSubdivision P C →
      IsOpen U → Convex ℝ U → U.Nonempty → U ⊆ interior P →
      Nonempty (openStar C U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  sorry

end OMA.S_mo_420383
