import Mathlib

/-
Title: The definition of Langlands' L-function L(s, pi, r) in the case of GL₁
Source: https://mathoverflow.net/questions/356324

For GL₁, an unramified character is determined by its value α on a
uniformizer.  A finite-dimensional representation of the dual torus is a
direct sum of integral weight characters.  The following is the resulting
Euler-factor computation (with z = q^(-s)).
-/
namespace OMA.S_mo_356324

theorem main : ∀ (n : ℕ) (w : Fin n → ℤ) (α z : ℂ),
    let A : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal (fun i => α ^ (w i))
    ((1 - z • A).det)⁻¹ =
      (∏ i : Fin n, (1 - z * α ^ (w i)))⁻¹ := by sorry

end OMA.S_mo_356324
