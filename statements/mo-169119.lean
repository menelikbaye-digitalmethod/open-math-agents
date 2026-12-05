import Mathlib

/-!
# Adjoint of sum of two operators. Kato-Rellich

Source: https://mathoverflow.net/questions/169119
Credit: @Andyi955

Let `A` be a self-adjoint operator on a complex Hilbert space `H`, and let `B` be a symmetric
operator on `H` that is `A`-bounded with `A`-bound strictly less than `1`. Does it follow that
`(A + i B)* = A - i B`, or is there a counterexample?

Translation choices.
* Unbounded operators on a complex Hilbert space `H` are modeled using Mathlib's `LinearPMap`
  (`H →ₗ.[ℂ] H`), with `LinearPMap.adjoint` for the Hilbert space adjoint and `IsSelfAdjoint A`
  for self-adjointness (`A.adjoint = A`, which automatically implies `Dense (A.domain : Set H)`
  via `IsSelfAdjoint.dense_domain`).
* Symmetry of `B` is expressed via Mathlib's `B.IsFormalAdjoint B`, i.e.
  `⟪B x, y⟫ = ⟪x, B y⟫` for all `x, y ∈ B.domain`. Since `A.domain ≤ B.domain` and `A.domain`
  is dense, `B.domain` is automatically dense as well, so `B.IsFormalAdjoint B` is equivalent
  to `B ≤ B.adjoint`.
* `HasRelBoundLtOne A B` is the standard Kato-Rellich condition that `B` is `A`-bounded with
  relative bound strictly less than `1`: `A.domain ≤ B.domain` and there exist real constants
  `0 ≤ a < 1` and `b ≥ 0` such that `‖B x‖ ≤ a * ‖A x‖ + b * ‖x‖` for all `x ∈ A.domain`.
* Both `A + Complex.I • B` and `A - Complex.I • B` have domain `A.domain ⊓ B.domain = A.domain`,
  and equality `(A + Complex.I • B).adjoint = A - Complex.I • B` asserts equality of both
  domains and operator values.
-/

namespace OMA.S_mo_169119

/-- An operator `B` is `A`-bounded with relative bound strictly less than `1` if
`A.domain ≤ B.domain` and there exist `0 ≤ a < 1` and `0 ≤ b` such that
`‖B x‖ ≤ a * ‖A x‖ + b * ‖x‖` for all `x ∈ A.domain`. -/
def HasRelBoundLtOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →ₗ.[ℂ] H) : Prop :=
  ∃ (hdom : A.domain ≤ B.domain) (a b : ℝ),
    0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧
    ∀ x : A.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A B : H →ₗ.[ℂ] H),
      IsSelfAdjoint A →
      B.IsFormalAdjoint B →
      HasRelBoundLtOne A B →
      (A + Complex.I • B).adjoint = A - Complex.I • B := by
  sorry

end OMA.S_mo_169119
