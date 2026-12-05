import Mathlib

/-!
# Non-split quotients and extensions of Q not contained in a G-extension

Source: https://mathoverflow.net/questions/449402

Credit: @max-otc

Claim (affirmative direction): for every surjection φ : G → H of finite groups that does not split, there is a Galois extension K/ℚ with Galois group isomorphic to H that is not contained in any Galois extension L/ℚ with Galois group isomorphic to G.
Conventions: extensions are intermediate fields of an algebraic closure of ℚ, and an A-extension is a Galois K/ℚ with Gal(K/ℚ) ≃* A. Containment is just K ≤ L, with no compatibility with φ required. Groups live in Type.
-/

namespace OMA.S_mo_449402

theorem main :
    ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H] (φ : G →* H),
      Function.Surjective φ →
      (¬ ∃ σ : H →* G, φ.comp σ = MonoidHom.id H) →
      ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ),
        IsGalois ℚ K ∧ Nonempty ((K ≃ₐ[ℚ] K) ≃* H) ∧
        ∀ L : IntermediateField ℚ (AlgebraicClosure ℚ),
          IsGalois ℚ L → K ≤ L → IsEmpty ((L ≃ₐ[ℚ] L) ≃* G) := by
  sorry

end OMA.S_mo_449402
