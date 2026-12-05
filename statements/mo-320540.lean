import Mathlib

/-!
# MathOverflow 320540

Source: https://mathoverflow.net/questions/320540

Let `g` be a complex semisimple Lie algebra and `G` its adjoint group. If
`x ∈ g` is regular semisimple, is the adjoint orbit `G · x` equal to the
orbit `{ Ad_{exp y} x | y ∈ g }` under the image of the exponential map?

Comments do not settle the question. A remark of YCor notes the equivalent
form `G = E C_x`, where `E` is the image of the exponential and `C_x` is
the stabilizer of `x`.

The adjoint group of a finite-dimensional complex semisimple Lie algebra
is the identity component of `Aut(g)`. An automorphism is taken to lie
in that identity component when it can be joined to the identity by a
continuous path in `Aut(g)`, with continuity expressed in a matrix
representation relative to any basis. The action of `exp(y)` is the
matrix exponential of `ad y` in the same basis.
-/

open NormedSpace
open scoped Matrix

namespace OMA.S_mo_320540

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An automorphism of `L` lies in the identity component of `Aut(L)`
when it can be joined to the identity by a path of automorphisms that
is continuous in the matrix topology induced by the basis `b`. -/
def IsInIdentityComponent (b : Module.Basis ι ℂ L) (φ : L ≃ₗ⁅ℂ⁆ L) : Prop :=
  ∃ (γ : ℝ → (L ≃ₗ⁅ℂ⁆ L)),
    Continuous (fun t : ℝ => LinearMap.toMatrix b b (γ t).toLinearEquiv.toLinearMap) ∧
      γ 0 = .refl ∧ γ 1 = φ

/-- The adjoint action of `exp(y)` on `x`, computed as the matrix
exponential of `ad y` in the basis `b`. -/
noncomputable def expAd (b : Module.Basis ι ℂ L) (y x : L) : L :=
  b.equivFun.symm
    (exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L y)) *ᵥ b.equivFun x)

/-- If `x` is regular semisimple in a finite-dimensional complex
semisimple Lie algebra, does the adjoint orbit of `x` coincide with
its orbit under the image of the exponential map? -/
theorem main :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [Module.Free ℂ L]
      [LieAlgebra.IsSemisimple ℂ L] (x : L),
      LieAlgebra.IsRegular ℂ x →
        (LieAlgebra.ad ℂ L x).IsSemisimple →
          ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ L),
            {φ x | (φ : L ≃ₗ⁅ℂ⁆ L) (_ : IsInIdentityComponent b φ)} =
              {expAd b y x | (y : L)} := by
  sorry

end OMA.S_mo_320540
