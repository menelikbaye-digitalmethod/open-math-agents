import Mathlib

/-!
# MathOverflow 471339

Source: https://mathoverflow.net/questions/471339

Let `A` be a finite-dimensional semisimple quasitriangular Hopf algebra
over `ℂ`, with universal `R`-matrix `ℛ` and Drinfeld element
`u = m(S ⊗ id) ℛ₂₁`. If `J` is a Drinfeld twist, is the Drinfeld element
of the twisted quasitriangular Hopf algebra `Aʲ` equal to `u`?
-/

open HopfAlgebra Bialgebra TensorProduct Algebra.TensorProduct

namespace OMA.S_mo_471339

variable {A : Type} [Ring A] [HopfAlgebra ℂ A]

/-- The flip `ℛ₂₁` of an element of `A ⊗ A`. -/
noncomputable def flip (x : A ⊗[ℂ] A) : A ⊗[ℂ] A :=
  (TensorProduct.comm ℂ A A) x

/-- The Drinfeld element `m(S ⊗ id) ℛ₂₁`. -/
noncomputable def drinfeldElement (R : A ⊗[ℂ] A) : A :=
  LinearMap.mul' ℂ A ((antipode ℂ).rTensor A (flip R))

/-- `(Δ ⊗ id)` applied to an element of `A ⊗ A`, valued in `(A ⊗ A) ⊗ A`. -/
noncomputable def comulLeft (x : A ⊗[ℂ] A) : (A ⊗[ℂ] A) ⊗[ℂ] A :=
  (comulAlgHom ℂ A).toLinearMap.rTensor A x

/-- `(id ⊗ Δ)` applied to an element of `A ⊗ A`, reassociated into `(A ⊗ A) ⊗ A`. -/
noncomputable def comulRight (x : A ⊗[ℂ] A) : (A ⊗[ℂ] A) ⊗[ℂ] A :=
  (Algebra.TensorProduct.assoc ℂ ℂ ℂ A A A).symm
    ((comulAlgHom ℂ A).toLinearMap.lTensor A x)

/-- The image of `ℛ` as `ℛ₁₂` in `(A ⊗ A) ⊗ A`. -/
noncomputable def r12 (R : A ⊗[ℂ] A) : (A ⊗[ℂ] A) ⊗[ℂ] A :=
  R ⊗ₜ 1

/-- The image of `ℛ` as `ℛ₂₃` in `(A ⊗ A) ⊗ A`. -/
noncomputable def r23 (R : A ⊗[ℂ] A) : (A ⊗[ℂ] A) ⊗[ℂ] A :=
  (Algebra.TensorProduct.assoc ℂ ℂ ℂ A A A).symm (1 ⊗ₜ R)

/-- The image of `ℛ` as `ℛ₁₃` in `(A ⊗ A) ⊗ A`. -/
noncomputable def r13 (R : A ⊗[ℂ] A) : (A ⊗[ℂ] A) ⊗[ℂ] A :=
  (Algebra.TensorProduct.assoc ℂ ℂ ℂ A A A).symm
    ((TensorProduct.comm ℂ A A).lTensor A
      (Algebra.TensorProduct.assoc ℂ ℂ ℂ A A A (R ⊗ₜ 1)))

/-- The quasitriangular axioms for an `R`-matrix. -/
def IsQuasitriangular (R : A ⊗[ℂ] A) : Prop :=
  comulLeft R = r13 R * r23 R ∧
    comulRight R = r13 R * r12 R

/-- The axioms for a Drinfeld twist, other than invertibility. -/
def IsDrinfeldTwist (J : A ⊗[ℂ] A) : Prop :=
  comulLeft J * r12 J = comulRight J * r23 J ∧
    TensorProduct.lid ℂ A ((counitAlgHom ℂ A).toLinearMap.rTensor A J) = 1 ∧
    TensorProduct.rid ℂ A ((counitAlgHom ℂ A).toLinearMap.lTensor A J) = 1

/-- The twisted `R`-matrix `J₂₁⁻¹ ℛ J`. -/
noncomputable def twistedR (R J : (A ⊗[ℂ] A)ˣ) : A ⊗[ℂ] A :=
  flip (↑J⁻¹) * (R : A ⊗[ℂ] A) * (J : A ⊗[ℂ] A)

/-- The element `w = m(S ⊗ id) J` appearing in the twisted antipode. -/
noncomputable def twistElement (J : A ⊗[ℂ] A) : A :=
  drinfeldElement J

/-- The twisted antipode `Sʲ(x) = w⁻¹ S(x) w`. -/
noncomputable def twistedAntipode (w : Aˣ) : A →ₗ[ℂ] A :=
  (LinearMap.mulRight ℂ (w : A)).comp
    ((LinearMap.mulLeft ℂ (↑w⁻¹ : A)).comp (antipode ℂ))

/-- The Drinfeld element of the twist: `m(Sʲ ⊗ id)(ℛʲ)₂₁`. -/
noncomputable def twistedDrinfeldElement (R J : (A ⊗[ℂ] A)ˣ) (hw : IsUnit (twistElement J.val)) :
    A :=
  LinearMap.mul' ℂ A
    ((twistedAntipode hw.unit).rTensor A (flip (twistedR R J)))

theorem main :
    ∀ (A : Type) [Ring A] [HopfAlgebra ℂ A]
      [Module.Finite ℂ A] [IsSemisimpleRing A]
      (R J : (A ⊗[ℂ] A)ˣ),
      IsQuasitriangular R.val →
      IsDrinfeldTwist J.val →
        ∀ (hw : IsUnit (twistElement J.val)),
          twistedDrinfeldElement R J hw = drinfeldElement R.val := by
  sorry

end OMA.S_mo_471339
