import Mathlib

/-!
# The rhombus criterion for products of polytopes

Source: Svante Linusson and Petter Restadh, https://arxiv.org/abs/2305.05275,
Proposition 2.8.

A polytope is described by its nonempty finite vertex set. Every vertex
admits a linear functional strictly maximized there. An edge is exposed
by a linear functional whose maximizers among the vertices are exactly
the two endpoints.
-/

namespace OMA.S_arxiv_2305_05275

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def ExposesVertex (P : Set E) (x : E) (f : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ y ∈ P, y ≠ x → f y < f x

def IsEdge (P : Set E) (x y : E) : Prop :=
  ∃ f : E →ₗ[ℝ] ℝ, f x = f y ∧ ∀ z ∈ P, z ≠ x → z ≠ y → f z < f x

def HasWitnesses (P : Set E) (x y : E) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x + y = a + b

def RhombusCriterion (P : Set E) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → IsEdge P x y ∨ HasWitnesses P x y

theorem main :
    ∀ m n : ℕ, ∀ (P : Set (Fin m → ℝ)) (Q : Set (Fin n → ℝ)),
      P.Finite → Q.Finite → P.Nonempty → Q.Nonempty →
      (∀ x ∈ P, ∃ f, ExposesVertex P x f) →
      (∀ y ∈ Q, ∃ g, ExposesVertex Q y g) →
      (RhombusCriterion (P ×ˢ Q) ↔ RhombusCriterion P ∧ RhombusCriterion Q) := by
  sorry

end OMA.S_arxiv_2305_05275
