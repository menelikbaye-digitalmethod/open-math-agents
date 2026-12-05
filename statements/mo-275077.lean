import Mathlib

/-!
# Algebraic-closures of division rings

Source: https://mathoverflow.net/questions/275077
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_275077

/-- Right evaluation of a polynomial `p ∈ K[X]` (where `X` commutes with `K`) at `α ∈ L`
along a ring homomorphism `f : K →+* L`: `∑_n f(a_n) * α^n`. -/
def rightEval {K L : Type*} [Ring K] [Ring L] (f : K →+* L) (p : Polynomial K) (α : L) : L :=
  p.sum fun n a => f a * α ^ n

/-- A ring `R` is algebraically closed (in the sense of the source) if every nonconstant
polynomial in `R[X]` can be written as a product of polynomials of degree `1`. -/
def IsAlgClosedRing (R : Type*) [Ring R] : Prop :=
  ∀ p : Polynomial R, 1 ≤ p.natDegree →
    ∃ factors : List (Polynomial R),
      (∀ q ∈ factors, q.natDegree = 1) ∧ factors.prod = p

/-- A ring homomorphism `f : K →+* L` is right algebraic if every element of `L` is a right root
of some nonzero polynomial in `K[X]`. -/
def IsRightAlgebraic {K L : Type*} [Ring K] [Ring L] (f : K →+* L) : Prop :=
  ∀ α : L, ∃ p : Polynomial K, p ≠ 0 ∧ rightEval f p α = 0

/-- A right algebraic closure of a ring `K` is a nontrivial algebraically closed ring `L`
equipped with a right-algebraic ring homomorphism `f : K →+* L`. -/
def IsRightAlgClosure {K L : Type*} [Ring K] [Ring L] (f : K →+* L) : Prop :=
  Nontrivial L ∧ IsAlgClosedRing L ∧ IsRightAlgebraic f

/-- Does every division ring `K` possess a right algebraic closure, and is it unique up to
`K`-ring isomorphism? (By passing to opposite rings `Kᵐᵒᵖ`, this is equivalent to the left
algebraic closure question.) -/
theorem main :
    ∀ {K : Type} [DivisionRing K],
      (∃ (L : Type) (_ : Ring L) (f : K →+* L), IsRightAlgClosure f) ∧
      (∀ (L₁ L₂ : Type) [Ring L₁] [Ring L₂] (f₁ : K →+* L₁) (f₂ : K →+* L₂),
        IsRightAlgClosure f₁ → IsRightAlgClosure f₂ →
        ∃ e : L₁ ≃+* L₂, e.toRingHom.comp f₁ = f₂) := by
  sorry

end OMA.S_mo_275077
