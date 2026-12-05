import Mathlib

/-!
# OEIS A073365: Schanuel's conjecture and the algebraic independence of log(log(Pi)) and Pi

Source: https://oeis.org/A073365
Credit: Sudharsan Rajendiran

A073365 is the decimal expansion of `log(log(Pi))`. The entry (Charles R Greathouse IV, Dec 2019)
notes that Cheng, Dietel, Herblot, Huang, Krieger, Marques, Mason, Mereb and Wilson show, expanding
a remark by S. Lang, that Schanuel's conjecture implies that this constant and `Pi` are
algebraically independent over a field `E` containing the algebraic numbers. We state this
implication for the algebraic numbers (equivalently over `ℚ`), the case named explicitly in the
entry; the general field `E` is defined only in the paper.

Conventions: `log(log(Pi))` is `Real.log (Real.log Real.pi)` (note `log Pi > 0`). Schanuel's
conjecture is stated in its transcendence-degree form: for `ℚ`-linearly independent
`z_1, ..., z_n ∈ ℂ`, the field `ℚ(z_1, ..., z_n, e^z_1, ..., e^z_n)` has transcendence degree at
least `n` over `ℚ`. Algebraic independence over `ℚ` of two complex numbers is equivalent to
algebraic independence over the field of algebraic numbers.
-/

namespace OMA.S_oeis_a073365

/-- Schanuel's conjecture in its transcendence-degree formulation. -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    n ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem main : SchanuelConjecture →
    AlgebraicIndependent ℚ ![((Real.log (Real.log Real.pi) : ℝ) : ℂ), ((Real.pi : ℝ) : ℂ)] := by
  sorry

end OMA.S_oeis_a073365
