import Mathlib

/-!
# Mixed quantifier prefixes over Diophantine equations: the ∀²∃² conjecture over ℤ

Source: https://arxiv.org/abs/2103.08302
Credit: @max-otc

Conjecture: the ∀²∃² fragment over ℤ is undecidable. That is, there is no algorithm that decides,
for a polynomial P(x1,x2,x3,x4) with integer coefficients, whether
∀ x1 x2 ∃ x3 x4 (P = 0) with all variables ranging over ℤ.
Conventions: a polynomial is encoded as a finite list of terms (coefficient, exponent vector),
and its value is the sum of the terms. Undecidability is stated as the set of such lists
satisfying the sentence not being a ComputablePred.
-/

namespace OMA.S_arxiv_2103_08302

/-- A term is an integer coefficient and an exponent vector in 4 variables. -/
abbrev Poly4 := List (ℤ × (Fin 4 → ℕ))

/-- Evaluate the polynomial encoded by a list of terms at a point of ℤ^4. -/
def evalPoly (L : Poly4) (x : Fin 4 → ℤ) : ℤ :=
  (L.map fun t => t.1 * ∏ i : Fin 4, x i ^ (t.2 i)).sum

/-- The ∀∀∃∃ sentence over ℤ for the polynomial encoded by L. -/
def Sentence (L : Poly4) : Prop :=
  ∀ a b : ℤ, ∃ c d : ℤ, evalPoly L ![a, b, c, d] = 0

theorem main : ¬ ComputablePred Sentence := by
  sorry

end OMA.S_arxiv_2103_08302
