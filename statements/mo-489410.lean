import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic

/-!
# Extensions of c.b. homomorphisms

Source: https://mathoverflow.net/questions/489410 (2025).
Credit: @yhay81

The question asks whether a Wittstock-type extension theorem holds for unital completely
bounded homomorphisms. It first explains why it fails in general: for `A = M₂(ℂ)` and the
diagonal subalgebra `M = ℂ ⊕ ℂ`, the unital homomorphism `φ(z, w) = z` "cannot be extended to a
unital c.b. homomorphism `ψ : A → ℂ`", since `A` is simple. A comment adds that for the
`(1,1)`-corner `C` of `M₂(ℂ)`, "the identity map `C → B(ℂ)` doesn't extend to a
`*`-representation out of `A`".

Both examples are stated here, for all homomorphisms (no boundedness or `*` condition is
needed, which makes the statements stronger):

* no unital algebra homomorphism `ψ : M₂(ℂ) → ℂ` satisfies `ψ(diag(z, w)) = z` for all `z, w`;
* no (not necessarily unital) multiplicative linear map `π : M₂(ℂ) → ℂ` satisfies
  `π(a E₁₁) = a` for all `a ∈ ℂ`, where `E₁₁ = Matrix.single 0 0 1`.

Not stated here: the question itself (which pairs `M ⊆ A` have the extension property).
-/

namespace OMA.S_mo_489410

/-- Neither `φ(z, w) = z` on the diagonal nor the identity of the `(1,1)`-corner extends to a
homomorphism `M₂(ℂ) → ℂ`. -/
theorem main :
    (∀ ψ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] ℂ,
      ¬ ∀ z w : ℂ, ψ (Matrix.diagonal ![z, w]) = z) ∧
    (∀ π : Matrix (Fin 2) (Fin 2) ℂ →ₙₐ[ℂ] ℂ,
      ¬ ∀ a : ℂ, π (Matrix.single 0 0 a) = a) := by
  sorry

end OMA.S_mo_489410
