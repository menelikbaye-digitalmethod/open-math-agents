import Mathlib

/-!
# Are there sets in the unit cube that cannot be in the domain of any finitely-additive, isometry-invariant probability measure?

Source: https://mathoverflow.net/questions/408024
Credit: @jwr404

We formalize the title question (Question 2 of the post): does there exist a subset `X ⊆ [0, 1]³`
such that for every finitely additive, isometry-invariant probability measure `P` defined on an
isometry-invariant algebra of subsets of `[0, 1]³`, `X` is not in the domain of `P`?
(We leave out the stronger inner-measure-0 requirement of Question 1 and the finite-family
variant of Question 3.)
-/

namespace OMA.S_mo_408024

/-- The unit cube `[0, 1]³ ⊆ ℝ³`. -/
def unitCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A finitely additive, isometry-invariant probability measure defined on an isometry-invariant
algebra of subsets of `[0, 1]³`. -/
structure FinitelyAdditiveIsoProb where
  domain : Set (Set (EuclideanSpace ℝ (Fin 3)))
  subset_cube : ∀ A ∈ domain, A ⊆ unitCube
  empty_mem : ∅ ∈ domain
  cube_mem : unitCube ∈ domain
  sdiff_mem : ∀ A ∈ domain, unitCube \ A ∈ domain
  union_mem : ∀ A ∈ domain, ∀ B ∈ domain, A ∪ B ∈ domain
  val : Set (EuclideanSpace ℝ (Fin 3)) → ℝ
  nonneg : ∀ A ∈ domain, 0 ≤ val A
  val_empty : val ∅ = 0
  val_cube : val unitCube = 1
  add_disjoint : ∀ A ∈ domain, ∀ B ∈ domain, Disjoint A B → val (A ∪ B) = val A + val B
  iso_mem : ∀ (f : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)),
    ∀ A ∈ domain, f '' A ⊆ unitCube → f '' A ∈ domain
  iso_val : ∀ (f : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)),
    ∀ A ∈ domain, f '' A ⊆ unitCube → val (f '' A) = val A

theorem main :
    ∃ X : Set (EuclideanSpace ℝ (Fin 3)),
      X ⊆ unitCube ∧ ∀ P : FinitelyAdditiveIsoProb, X ∉ P.domain := by
  sorry

end OMA.S_mo_408024
