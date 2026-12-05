import Mathlib

open scoped TensorProduct

namespace OMA.S_mo_233260

local instance (priority := 100) {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing

abbrev Orthogonal (n : ℕ) := LieAlgebra.Orthogonal.so (Fin n) ℂ
abbrev U (n : ℕ) := UniversalEnvelopingAlgebra ℂ (Orthogonal n)
abbrev T (n : ℕ) := U n ⊗[ℂ] U n

noncomputable abbrev generator (n : ℕ) : Orthogonal n →ₗ⁅ℂ⁆ U n :=
  UniversalEnvelopingAlgebra.ι ℂ

noncomputable abbrev left (n : ℕ) : U n →ₐ[ℂ] T n :=
  Algebra.TensorProduct.includeLeft

noncomputable abbrev right (n : ℕ) : U n →ₐ[ℂ] T n :=
  Algebra.TensorProduct.includeRight

noncomputable def diagonalLie (n : ℕ) : Orthogonal n →ₗ⁅ℂ⁆ T n where
  toLinearMap := (left n).toLinearMap.comp (generator n).toLinearMap +
    (right n).toLinearMap.comp (generator n).toLinearMap
  map_lie' := by
    intro x y
    change left n (generator n ⁅x, y⁆) + right n (generator n ⁅x, y⁆) =
      ⁅left n (generator n x) + right n (generator n x),
        left n (generator n y) + right n (generator n y)⁆
    rw [(generator n).map_lie, Ring.lie_def, Ring.lie_def]
    simp only [map_sub, map_mul, add_mul, mul_add]
    have h₁ : left n (generator n x) * right n (generator n y) =
        right n (generator n y) * left n (generator n x) := by
      change ((generator n x) ⊗ₜ[ℂ] (1 : U n)) * (1 ⊗ₜ[ℂ] generator n y) =
        (1 ⊗ₜ[ℂ] generator n y) * ((generator n x) ⊗ₜ[ℂ] 1)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have h₂ : left n (generator n y) * right n (generator n x) =
        right n (generator n x) * left n (generator n y) := by
      change ((generator n y) ⊗ₜ[ℂ] (1 : U n)) * (1 ⊗ₜ[ℂ] generator n x) =
        (1 ⊗ₜ[ℂ] generator n x) * ((generator n y) ⊗ₜ[ℂ] 1)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [h₁, h₂]
    abel

noncomputable def diagonal (n : ℕ) : U n →ₐ[ℂ] T n :=
  UniversalEnvelopingAlgebra.lift ℂ (diagonalLie n)

noncomputable def invariants (n : ℕ) : Subalgebra ℂ (T n) :=
  Subalgebra.centralizer ℂ (Set.range (diagonalLie n))

noncomputable def centers (n : ℕ) : Set (T n) :=
  (left n '' (Subalgebra.center ℂ (U n) : Set (U n))) ∪
    (right n '' (Subalgebra.center ℂ (U n) : Set (U n))) ∪
    (diagonal n '' (Subalgebra.center ℂ (U n) : Set (U n)))

/-- Do the two copies of the center and the diagonal center generate
all diagonal invariants for the complex orthogonal Lie algebras? -/
theorem main : ∀ n : ℕ, invariants n = Algebra.adjoin ℂ (centers n) := by sorry

end OMA.S_mo_233260
