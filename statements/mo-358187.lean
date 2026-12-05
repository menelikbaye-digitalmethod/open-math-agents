import Mathlib

/-!
# Polynomial bijections Q^2 → Q versus Q^3 → Q

Source: https://mathoverflow.net/questions/358187

Credit: @max-otc

Claim: if no polynomial in Q[x,y] gives a bijection Q × Q → Q, then no polynomial in Q[x,y,z] gives a bijection Q × Q × Q → Q.
Conventions: a polynomial in n variables is an element of MvPolynomial (Fin n) ℚ. Its evaluation map is taken on Fin n → ℚ, which is identified with Q^n.
The statement is the implication as asked (the asker expects it to hold).
-/

namespace OMA.S_mo_358187

/-- There is a polynomial in `n` variables over ℚ whose evaluation map `ℚ^n → ℚ` is bijective. -/
def HasPolyBij (n : ℕ) : Prop :=
  ∃ f : MvPolynomial (Fin n) ℚ, Function.Bijective (fun v : Fin n → ℚ => MvPolynomial.eval v f)

theorem main : ¬ HasPolyBij 2 → ¬ HasPolyBij 3 := by
  sorry

end OMA.S_mo_358187
