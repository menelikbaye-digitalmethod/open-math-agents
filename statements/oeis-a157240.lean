import Mathlib

/-!
# Arrow reversal and integer scalar sequences for floretions

Creighton Dement's conjecture in OEIS A157240 concerns every real floretion.
Dement's two commuting quaternion factors give the real tensor product of
Hamilton's quaternion algebras. The coordinate basis in each factor is
`1,i,j,k`, in that order. The scalar functional `tes` selects the coefficient
of `1 ⊗ 1`. Arrow reversal exchanges the factors, including on mixed bases.

Sources: https://oeis.org/A157240 and Creighton K. Dement, *Floretions 2009*,
sections 2.1 and 3.1, https://www.mrob.com/pub/seq/CKD-2010.pdf
-/

namespace OMA.S_oeis_a157240

open scoped Quaternion TensorProduct

abbrev Hamilton := QuaternionAlgebra ℝ (-1) 0 (-1)

abbrev Floretion := Hamilton ⊗[ℝ] Hamilton

noncomputable def quaternionBasis : Module.Basis (Fin 4) ℝ Hamilton :=
  QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)

noncomputable def coordinate (r s : Fin 4) : Floretion →ₗ[ℝ] ℝ :=
  (quaternionBasis.tensorProduct quaternionBasis).coord (r,s)

noncomputable def tes : Floretion →ₗ[ℝ] ℝ := coordinate 0 0

noncomputable def sigma : Floretion ≃ₗ[ℝ] Floretion := TensorProduct.comm ℝ _ _

def integralScalarPowers (x : Floretion) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, 4*tes (x^n)=(z : ℝ)

theorem main : ∀ x : Floretion, integralScalarPowers x → integralScalarPowers (x+sigma x) := by
  sorry

end OMA.S_oeis_a157240

