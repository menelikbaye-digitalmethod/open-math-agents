import Mathlib

/-! # Landweber Exact Functor Theorem for Cohomology
Source: https://mathoverflow.net/questions/287101

For a countably infinite discrete space, the restrictions to its points
are the coordinate projections on coefficient families. For the additive
formal group law the coefficient homomorphism kills the polynomial
generators. Additivity of the proposed base change would in particular
require surjectivity of the resulting comparison below (even allowing
all polynomial families, without any degree restriction).
-/
namespace OMA.S_mo_287101

abbrev MU := MvPolynomial ℕ ℤ

noncomputable def aug : MU →+* ℤ :=
  MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun _ => 0)

noncomputable instance : Algebra MU ℚ :=
  ((Int.castRingHom ℚ).comp aug).toAlgebra

noncomputable def comparison : TensorProduct MU (ℕ → MU) ℚ →ₗ[MU] (ℕ → ℚ) :=
  TensorProduct.lift (LinearMap.mk₂ MU (fun (a : ℕ → MU) (q : ℚ) n => (aug (a n) : ℚ) * q)
    (by intro x y q; funext n; simp [add_mul])
    (by intro c x q; funext n; change (aug (c * x n) : ℚ) * q = (aug c : ℚ) * ((aug (x n) : ℚ) * q); simp [mul_assoc])
    (by intro x q r; funext n; simp [mul_add])
    (by intro c x q; funext n; change (aug (x n) : ℚ) * ((aug c : ℚ) * q) = (aug c : ℚ) * ((aug (x n) : ℚ) * q); ring))

theorem main : Function.Surjective comparison := by sorry

end OMA.S_mo_287101
