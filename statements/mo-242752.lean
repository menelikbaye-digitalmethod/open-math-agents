import Mathlib

/-!
# Linear independence of the antichain indicator vectors of a finite poset

Source: https://mathoverflow.net/questions/242752

The question asks for a finite combinatorial criterion for independence in the matroid
represented by the real indicator vectors of the antichains of a finite poset.
The criterion here uses the determinant of the integer matrix of intersection sizes.

Formalization notes:
* An injective family of finite subsets, indexed by a finite type, represents a collection
  of distinct antichains. The set coercion and the non-strict order express the antichain
  condition on distinct elements.
* The embedding uses exactly the zero-one coordinate function in the question. The integer
  determinant uses only the cardinalities of the pairwise intersections in the collection.
-/

namespace OMA.S_mo_242752

def indicatorVector {P : Type*} [DecidableEq P] (A : Finset P) : P → ℝ :=
  fun p => if p ∈ A then 1 else 0

def intersectionMatrix {P ι : Type*} [DecidableEq P] (A : ι → Finset P) : Matrix ι ι ℤ :=
  Matrix.of fun i j => ((A i ∩ A j).card : ℤ)

theorem main : ∀ {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Finset P),
    Function.Injective A → (∀ i, IsAntichain (· ≤ ·) (A i : Set P)) →
    (LinearIndependent ℝ (indicatorVector ∘ A) ↔ (intersectionMatrix A).det ≠ 0) := by
  sorry

end OMA.S_mo_242752
