import Mathlib

/-!
# Injective polynomial maps of algebraic integers with Jacobian one

Source: https://mathoverflow.net/questions/287511
Credit: @petepp2

Let `O` be the ring of algebraic integers and `F ∈ ℤ[x₁, …, x_n]^n` a polynomial map with Jacobian
determinant identically `1`. If `F : Oⁿ → Oⁿ` is injective, must it be invertible, i.e. bijective?

`O` is the integral closure of `ℤ` in an algebraic closure of `ℚ`. We read "invertible" as bijective
on `Oⁿ` and state the positive answer.
-/

namespace OMA.S_mo_287511

/-- The algebraic integers. -/
noncomputable abbrev O := integralClosure ℤ (AlgebraicClosure ℚ)

/-- MathOverflow 287511: an injective Jacobian-one integer polynomial map of `Oⁿ` is bijective. -/
theorem main : ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n) ℤ),
    (Matrix.of fun i j => MvPolynomial.pderiv j (F i)).det = 1 →
    Function.Injective (fun x : Fin n → O => fun i => MvPolynomial.aeval x (F i)) →
    Function.Bijective (fun x : Fin n → O => fun i => MvPolynomial.aeval x (F i)) := by
  sorry

end OMA.S_mo_287511
