import Mathlib

namespace OMA.S_mo_394762

open scoped BigOperators
open InnerProductSpace

/-- Riesz representatives give explicit Jacobson interpolants in any unital algebra of
bounded Hilbert space operators containing the rank-one operators. Such an algebra acts
irreducibly on a nonzero space and its module endomorphisms are precisely scalar maps.
Mathlib uses the inner product convention with the variable in the second slot. -/
theorem main :
    (∀ (R U : Type*) [Ring R] [AddCommGroup U] [Module R U] [IsSimpleModule R U]
      (φ : Module.End (Module.End R U) U) (X : Finset U),
      ∃ r : R, ∀ x ∈ X, φ x = r • x) ∧
    ∀ (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
      [CompleteSpace H],
      (∀ φ : H →L[𝕜] 𝕜, ∃! r : H, ∀ x : H, φ x = inner 𝕜 r x) ∧
      ∀ (A : Subalgebra 𝕜 (H →L[𝕜] H)),
        (∀ y u : H, rankOne 𝕜 y u ∈ A) →
        (Nontrivial H → IsSimpleModule A H ∧
          ∀ f : Module.End A H, ∃ c : 𝕜, ∀ x : H, f x = c • x) ∧
        ∀ (n : ℕ) (x : Fin n → H), LinearIndependent 𝕜 x →
          ∃ u : Fin n → Submodule.span 𝕜 (Set.range x),
            (∀ i j, inner 𝕜 (u i : H) (x j) = if i = j then 1 else 0) ∧
            ∀ y : Fin n → H,
              let T : H →L[𝕜] H := ∑ i, rankOne 𝕜 (y i) (u i : H)
              T ∈ A ∧ ∀ j, T (x j) = y j := by sorry

end OMA.S_mo_394762
