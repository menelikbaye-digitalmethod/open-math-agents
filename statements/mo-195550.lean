import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Matrix

namespace OMA.S_mo_195550

universe u

/-- Assemble the inverse using the inverse of the bottom-right pivot
and a supplied inverse of its Schur complement. -/
noncomputable def assembleInverse {R : Type u} [CommRing R]
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (Q : Matrix m m R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks Q (-(Q * B * D⁻¹)) (-(D⁻¹ * C * Q))
    (D⁻¹ + D⁻¹ * C * Q * B * D⁻¹)

/-- An inverse of a three-by-three block matrix from three individual
pivot inverses. The leading block `P` is itself split into two blocks. -/
theorem main : ∀ (R : Type u) [CommRing R] (a b c : ℕ)
    (P : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R)
    (B : Matrix (Fin a ⊕ Fin b) (Fin c) R)
    (C : Matrix (Fin c) (Fin a ⊕ Fin b) R)
    (D : Matrix (Fin c) (Fin c) R),
    let S := P - B * D⁻¹ * C
    let W := S.toBlocks₂₂
    let T := S.toBlocks₁₁ - S.toBlocks₁₂ * W⁻¹ * S.toBlocks₂₁
    IsUnit D → IsUnit W →
    (IsUnit (fromBlocks P B C D) ↔ IsUnit T) ∧
    (IsUnit (fromBlocks P B C D) →
      (fromBlocks P B C D)⁻¹ =
        assembleInverse B C D (assembleInverse S.toBlocks₁₂ S.toBlocks₂₁ W T⁻¹)) := by
  sorry

end OMA.S_mo_195550
