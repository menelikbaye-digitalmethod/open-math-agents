import Mathlib

/-! # How can I find a basis of H⁰(Y, −K_Y) for the del Pezzo surface Y of degree 5?
Source: https://mathoverflow.net/questions/252155

Counterexample to the premise: the displayed equation is not invariant under projective rescaling. -/
namespace OMA.S_mo_252155

def equation {K : Type*} [Field K] (x y z t s : K) : Prop :=
  s^3*y^2 + t^3*y*z = (t+s)*x^2 + t*s*x*z + t*(t^2+s^2)*z^2

theorem main : ∀ (k : Type) [Field k] [Fintype k] [CharP k 2]
    (d : ℕ), Fintype.card k = 2^d → Nat.Coprime d 6 →
    ∃ x y z t s u : AlgebraicClosure k,
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (t ≠ 0 ∨ s ≠ 0) ∧ u ≠ 0 ∧
      equation x y z t s ∧ ¬ equation x y z (u*t) (u*s) := by sorry

end OMA.S_mo_252155
