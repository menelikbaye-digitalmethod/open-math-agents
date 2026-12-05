import Mathlib

/-! # Are W*-Morita equivalent algebras algebraically Morita equivalent?
Source: https://mathoverflow.net/questions/177489
-/

open CategoryTheory
open scoped InnerProductSpace
namespace OMA.S_mo_177489

/-- A counterexample in the concrete class `(ℂ, B(H))`. The column Hilbert
space is the equivalence bimodule: the left inner product is the rank-one
operator, and the two annihilator conditions give von Neumann fullness.
The last clause rules out algebraic Morita equivalence, without imposing
complex linearity on the equivalence of module categories. -/
theorem main : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (L : H → H → (H →L[ℂ] H)),
    (∀ x y z, L x y z = ⟪y, z⟫_ℂ • x) ∧
    (∀ T : H →L[ℂ] H, (∀ x y, T * L x y = 0) → T = 0) ∧
    (∀ c : ℂ, (∀ x y : H, c * ⟪x, y⟫_ℂ = 0) → c = 0) ∧
    ¬ Nonempty (ModuleCat.{0} ℂ ≌ ModuleCat.{0} (H →L[ℂ] H)) := by sorry
end OMA.S_mo_177489
