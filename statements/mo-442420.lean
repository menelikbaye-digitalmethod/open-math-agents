import Mathlib

/-!
# Existence of more than two C*-norms on an algebraic tensor product of C*-algebras

Source: https://mathoverflow.net/questions/442420

Question: let `A` and `B` be C*-algebras such that `(A, B)` is not a nuclear pair, i.e. the
maximal and the minimal C*-norms on the algebraic tensor product `A ⊙ B` are different. Is there
then always another C*-norm on `A ⊙ B`, different from both the maximal and the minimal one?
`main` states the positive answer.

Conventions:
* `A ⊙ B` is the algebraic tensor product `A ⊗[ℂ] B` with its ring structure and the involution
  `(a ⊗ b)* = a* ⊗ b*`. The C*-algebras need not be unital.
* A C*-norm on `A ⊙ B` is a norm of the complex vector space `A ⊙ B` that is submultiplicative
  and satisfies the C*-identity `‖x* x‖ = ‖x‖²` (this forces `‖x*‖ = ‖x‖`).
* Every C*-norm on `A ⊙ B` lies between the minimal and the maximal one (Takesaki). Hence
  `(A, B)` is not a nuclear pair exactly when `A ⊙ B` carries two different C*-norms, and a
  C*-norm different from both the minimal and the maximal one exists exactly when `A ⊙ B`
  carries three pairwise different C*-norms. `main` is stated in this form.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_442420

open scoped TensorProduct

/-- `ν` is a C*-norm on the algebraic tensor product `A ⊗[ℂ] B`. -/
def IsCStarNorm (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (ν : A ⊗[ℂ] B → ℝ) : Prop :=
  (∀ x, ν x = 0 → x = 0) ∧ (∀ x y, ν (x + y) ≤ ν x + ν y) ∧
    (∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x) ∧ (∀ x y, ν (x * y) ≤ ν x * ν y) ∧
    ∀ x, ν (star x * x) = ν x ^ 2

theorem main :
    ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
      (∃ ν₁ ν₂ : A ⊗[ℂ] B → ℝ, IsCStarNorm A B ν₁ ∧ IsCStarNorm A B ν₂ ∧ ν₁ ≠ ν₂) →
      ∃ ν₁ ν₂ ν₃ : A ⊗[ℂ] B → ℝ, IsCStarNorm A B ν₁ ∧ IsCStarNorm A B ν₂ ∧
        IsCStarNorm A B ν₃ ∧ ν₁ ≠ ν₂ ∧ ν₁ ≠ ν₃ ∧ ν₂ ≠ ν₃ := by
  sorry

end OMA.S_mo_442420
