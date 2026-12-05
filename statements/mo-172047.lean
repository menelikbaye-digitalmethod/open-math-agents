import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Zeeman's collapsibility conjecture

Source: https://mathoverflow.net/questions/172047
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This is the conjecture stated at the start of the post. The product is realized
as a union of prisms in Euclidean coordinates. A simplicial subdivision covers
the product and each of its simplices lies in one of the prisms.
-/

open Geometry

namespace OMA.S_mo_172047

/-- Delete a codimension-one face and its unique strict coface. -/
def ElementaryCollapse {E : Type*} (F G : Set (Finset E)) : Prop :=
  ∃ σ ∈ F, ∃ τ ∈ F,
    τ ⊂ σ ∧ τ.card + 1 = σ.card ∧
    (∀ ρ ∈ F, τ ⊂ ρ → ρ = σ) ∧ G = F \ {σ, τ}

def CollapsesToVertex {E : Type*} (F : Set (Finset E)) : Prop :=
  ∃ v : E, Relation.ReflTransGen ElementaryCollapse F {({v} : Finset E)}

theorem main :
    ∀ (n : ℕ) (K : SimplicialComplex ℝ (Fin n → ℝ)),
      K.faces.Finite → (∀ σ ∈ K.faces, σ.card ≤ 3) → ContractibleSpace K.space →
      ∃ L : SimplicialComplex ℝ ((Fin n → ℝ) × ℝ),
        L.faces.Finite ∧
        L.space = K.space ×ˢ Set.Icc (0 : ℝ) 1 ∧
        (∀ τ ∈ L.faces, ∃ σ ∈ K.faces,
          convexHull ℝ (τ : Set ((Fin n → ℝ) × ℝ)) ⊆
            convexHull ℝ (σ : Set (Fin n → ℝ)) ×ˢ Set.Icc (0 : ℝ) 1) ∧
        CollapsesToVertex L.faces := by
  sorry

end OMA.S_mo_172047
