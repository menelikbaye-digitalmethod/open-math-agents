import Mathlib

/-!
# Completely positive maps with commuting ranges extend to the maximal tensor product

Source: https://mathoverflow.net/questions/252765

Let `A` and `B` be unital C*-algebras, `H` a Hilbert space, and `φ : A →CP (H →L[ℂ] H)`,
`ψ : B →CP (H →L[ℂ] H)` completely positive maps with commuting ranges (`φ a * ψ b = ψ b * φ a`
for all `a, b`). Then there exists a completely positive map `Φ : C →CP (H →L[ℂ] H)` on the
maximal C*-tensor product `C = A ⊗_max B` such that `Φ (ιA a * ιB b) = φ a * ψ b` for all
`a ∈ A` and `b ∈ B`.

Since Mathlib does not construct `A ⊗_max B` explicitly, we characterize `(C, ιA, ιB)` by its
defining universal property as the maximal C*-tensor product of `A` and `B`: `ιA : A →⋆ₐ[ℂ] C`
and `ιB : B →⋆ₐ[ℂ] C` have commuting ranges generating a dense subalgebra of `C`, and any pair
of commuting unital `⋆`-representations of `A` and `B` on a Hilbert space `K` extends to a unital
`⋆`-homomorphism `C →⋆ₐ[ℂ] (K →L[ℂ] K)`.
-/

namespace OMA.S_mo_252765

open scoped CStarAlgebra

/-- `(C, ιA, ιB)` is a maximal C*-tensor product of unital C*-algebras `A` and `B` when `ιA` and
`ιB` are unital `⋆`-homomorphisms with commuting ranges whose products span a dense subspace of
`C`, and every pair of commuting unital `⋆`-representations of `A` and `B` on a Hilbert space `K`
factors through a unital `⋆`-homomorphism from `C`. -/
def IsMaxTensorProduct (A B C : Type)
    [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    (ιA : A →⋆ₐ[ℂ] C) (ιB : B →⋆ₐ[ℂ] C) : Prop :=
  (∀ a b, ιA a * ιB b = ιB b * ιA a) ∧
  closure (Submodule.span ℂ {c : C | ∃ a b, c = ιA a * ιB b} : Set C) = Set.univ ∧
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (πA : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (πB : B →⋆ₐ[ℂ] (K →L[ℂ] K)),
    (∀ a b, πA a * πB b = πB b * πA a) →
    ∃ π : C →⋆ₐ[ℂ] (K →L[ℂ] K), ∀ a b, π (ιA a * ιB b) = πA a * πB b

/-- If `φ : A →CP B(H)` and `ψ : B →CP B(H)` are completely positive maps with commuting ranges,
there exists a completely positive map `Φ : (A ⊗_max B) →CP B(H)` satisfying
`Φ (a ⊗ b) = φ a * ψ b` for all `a ∈ A` and `b ∈ B`. -/
theorem main :
    ∀ (A B C H : Type)
      [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ιA : A →⋆ₐ[ℂ] C) (ιB : B →⋆ₐ[ℂ] C),
      IsMaxTensorProduct A B C ιA ιB →
      ∀ (φ : A →CP (H →L[ℂ] H)) (ψ : B →CP (H →L[ℂ] H)),
        (∀ a b, φ a * ψ b = ψ b * φ a) →
        ∃ Φ : C →CP (H →L[ℂ] H), ∀ a b, Φ (ιA a * ιB b) = φ a * ψ b := by
  sorry

end OMA.S_mo_252765
