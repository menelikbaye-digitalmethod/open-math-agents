import Mathlib

namespace OMA.S_mo_108177

/-- The intersection of two subspaces given by column maps can be computed by
finding the nullspace of the concatenated matrix with blocks `A` and `-B`,
then solving for the column span of its image under the first block. -/
theorem main : ∀ (K : Type) [Field K] (n r s : ℕ)
    (A : (Fin r → K) →ₗ[K] (Fin n → K))
    (B : (Fin s → K) →ₗ[K] (Fin n → K)),
    let left := A.comp (LinearMap.fst K (Fin r → K) (Fin s → K))
    let right := B.comp (LinearMap.snd K (Fin r → K) (Fin s → K))
    (left.comp (left - right).ker.subtype).range = A.range ⊓ B.range := by
  sorry

end OMA.S_mo_108177
