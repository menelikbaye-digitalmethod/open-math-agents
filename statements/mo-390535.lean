import Mathlib

/-!
# Is decidability reducible to unique decidability?

Source: https://mathoverflow.net/questions/390535

Formalize the source's explicit restatement as a uniform computable map from
integer polynomial equations to equations with at most one integer solution.
The range of this map gives the family of output equations.
-/

namespace OMA.S_mo_390535

open scoped BigOperators

/-- A polynomial equation is encoded by its arity and a finite list of
monomials. Each monomial consists of its coefficient and its exponent list.
Missing exponent entries are zero and entries past the arity are ignored. -/
abbrev Equation := ℕ × List (ℤ × List ℕ)

def evaluate (equation : Equation) (x : Fin equation.1 → ℤ) : ℤ :=
  (equation.2.map fun monomial =>
    monomial.1 * ∏ i : Fin equation.1, x i ^ (monomial.2[i.val]?).getD 0).sum

def solutions (equation : Equation) : Set (Fin equation.1 → ℤ) :=
  {x | evaluate equation x = 0}

theorem main :
    ∃ reduce : Equation → Equation, Computable reduce ∧
      ∀ equation : Equation,
        (solutions (reduce equation)).Subsingleton ∧
        ((solutions equation).Nonempty ↔ (solutions (reduce equation)).Nonempty) := by
  sorry

end OMA.S_mo_390535
