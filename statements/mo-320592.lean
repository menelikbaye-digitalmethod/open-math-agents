import Mathlib

/-!
# Field of Definition of Quotient of Elliptic Curve

Source: https://mathoverflow.net/questions/320592
Credit: @Andyi955

In Silverman's *The Arithmetic of Elliptic Curves*, Chapter III, Proposition 4.12 (and
Remark 4.13.2), if `E / F` is an elliptic curve and `Φ` is a `Gal(F̄ / F)`-invariant finite
subgroup of `E(F̄)`, then the quotient elliptic curve `E / Φ` and the quotient isogeny
`φ : E → E / Φ` are defined over `F`.

The question asks whether the converse holds: if `E / Φ` is defined over `F`, must `Φ`
necessarily be `Gal(F̄ / F)`-invariant?

## Encoding

* We work over an arbitrary field `F` of characteristic zero (`[Field F] [CharZero F]`), with
  algebraic closure `AlgebraicClosure F` and absolute Galois group
  `AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F`. In characteristic zero every field is perfect and
  every nonconstant isogeny of elliptic curves is automatically separable.
* An elliptic curve over `F` is represented by a nonsingular Weierstrass curve
  `E : WeierstrassCurve F` with `[E.IsElliptic]`. Its group of `F̄`-points is
  `(E.toAffine.baseChange (AlgebraicClosure F)).Point`, and the Galois action of
  `σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F` is `WeierstrassCurve.Affine.Point.map σ.toAlgHom`.
* `IsIsogeny φ` characterizes a nonconstant algebraic isogeny `φ : E₁(K) →+ E₂(K)` between
  elliptic curves over an algebraically closed field `K` of characteristic zero: `φ` is a
  surjective group homomorphism with finite kernel that is given on the complement of its kernel
  by bivariate rational functions `px / qx` and `py / qy` with nonvanishing denominators.
* The quotient elliptic curve `E / Φ` is defined over `F` precisely when there exist an elliptic
  curve `E' / F` and an isogeny `φ : E_{F̄} → E'_{F̄}` with `φ.ker = Φ`.
-/

namespace OMA.S_mo_320592

/-- A group homomorphism `φ : E₁(K) →+ E₂(K)` between Weierstrass curves in affine coordinates is
an algebraic isogeny if it is surjective, has finite kernel, and on the complement of its kernel is
given by bivariate rational functions `px / qx` and `py / qy` with nonvanishing denominators. -/
def IsIsogeny {K : Type*} [Field K] [DecidableEq K]
    {E₁ E₂ : WeierstrassCurve.Affine K}
    (φ : E₁.Point →+ E₂.Point) : Prop :=
  Function.Surjective φ ∧
  (φ.ker : Set E₁.Point).Finite ∧
  ∃ px qx py qy : Polynomial (Polynomial K),
    ∀ (x y : K) (h : E₁.Nonsingular x y),
      φ (.some x y h) ≠ 0 →
      qx.evalEval x y ≠ 0 ∧
      qy.evalEval x y ≠ 0 ∧
      ∃ h' : E₂.Nonsingular (px.evalEval x y / qx.evalEval x y)
          (py.evalEval x y / qy.evalEval x y),
        φ (.some x y h) =
          .some (px.evalEval x y / qx.evalEval x y)
            (py.evalEval x y / qy.evalEval x y) h'

/-- **MathOverflow #320592**: If `E / F` is an elliptic curve over a field of characteristic zero,
`Φ` is a finite subgroup of `E(F̄)`, and the quotient elliptic curve `E / Φ` is defined over `F`
(there exist an elliptic curve `E' / F` and an isogeny `φ : E_{F̄} → E'_{F̄}` with kernel `Φ`),
must `Φ` be `Gal(F̄ / F)`-invariant? -/
theorem main :
    ∀ (F : Type) [Field F] [CharZero F] [DecidableEq (AlgebraicClosure F)]
      (E : WeierstrassCurve F) [E.IsElliptic]
      (Φ : AddSubgroup (E.toAffine.baseChange (AlgebraicClosure F)).Point),
      (Φ : Set (E.toAffine.baseChange (AlgebraicClosure F)).Point).Finite →
      (∃ (E' : WeierstrassCurve F) (_ : E'.IsElliptic)
          (φ : (E.toAffine.baseChange (AlgebraicClosure F)).Point →+
               (E'.toAffine.baseChange (AlgebraicClosure F)).Point),
        IsIsogeny φ ∧ φ.ker = Φ) →
      ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
        (P : (E.toAffine.baseChange (AlgebraicClosure F)).Point),
        P ∈ Φ →
        WeierstrassCurve.Affine.Point.map σ.toAlgHom P ∈ Φ := by
  sorry

end OMA.S_mo_320592
