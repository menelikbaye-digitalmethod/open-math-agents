import Mathlib

namespace OMA.S_mo_300815

/--
Let $A$ be a nonempty convex polytope in $\mathbb{R}^n$, and let $F$ be a nonempty face of $A$.
Consider the normal cone of $A$ at $F$:
$C_A(F) = \{v \in \mathbb{R}^n : \langle v, x \rangle \ge \langle v, y \rangle \text{ for all } x \in F, y \in A\}$.
Then the relative interior of $C_A(F)$ equals
$\{v \in \mathbb{R}^n : F = \arg\max_{x \in A} \langle v, x \rangle\}$.
-/
theorem main :
    ∀ (n : ℕ) (V : Finset (EuclideanSpace ℝ (Fin n))), V.Nonempty →
    ∀ (F : Set (EuclideanSpace ℝ (Fin n))), F.Nonempty →
      Convex ℝ F → IsExtreme ℝ (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) F →
      let A : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))
      let C : Set (EuclideanSpace ℝ (Fin n)) := {v | ∀ x ∈ F, ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v x}
      intrinsicInterior ℝ C = {v | F = {x ∈ A | ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v x}} := by
  sorry

end OMA.S_mo_300815
