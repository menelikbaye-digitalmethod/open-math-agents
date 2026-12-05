import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# An expression with an alternating trilinear form, written in terms of the determinant and a symmetric bilinear form

Source: https://mathoverflow.net/questions/128670 (j0equ1nn, 25 April 2013).
Credit: @yhay81

Let `V` be a vector space over a field `F`, let `f : V³ → F` be an alternating trilinear form
and let `σ : V² → F` be a symmetric bilinear form. The question asks whether it is true in
general that there is a constant `c ∈ F` with
`f(x₁, x₂, x₃) f(y₁, y₂, y₃) = c · det (σ(xᵢ, yⱼ))ᵢⱼ` for all `xᵢ, yⱼ ∈ V`.
This general question is stated here; the answer on the source page is that it is not true in
general.

The field and the space are arbitrary (in `Type`). The alternating form is an
`AlternatingMap` indexed by `Fin 3`, and the symmetric bilinear form is a bilinear map
`σ : V →ₗ[F] V →ₗ[F] F` with `σ u v = σ v u` for all `u, v`.

Not stated here: the special case `V = M₂(ℂ)`, `f(x₁, x₂, x₃) = tr (x₁ x₂ x₃)`,
`σ(x₁, x₂) = tr (x₁ x₂)` (with an extra condition) from the book that motivated the question.
-/

namespace OMA.S_mo_128670

theorem main :
    ∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
      (f : V [⋀^Fin 3]→ₗ[F] F) (σ : V →ₗ[F] V →ₗ[F] F), (∀ u v, σ u v = σ v u) →
      ∃ c : F, ∀ x y : Fin 3 → V,
        f x * f y = c * Matrix.det (Matrix.of fun i j => σ (x i) (y j)) := by
  sorry

end OMA.S_mo_128670
