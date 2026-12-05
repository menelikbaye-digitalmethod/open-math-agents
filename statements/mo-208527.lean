import Mathlib

/-!
# Scholz's minimal discriminant conjecture: D_397 > D_400

Source: https://mathoverflow.net/questions/208527
Credit: Sudharsan Rajendiran

Let D_n be the minimal absolute value of the discriminant of a number field of degree n.
As recalled in the question, Arnold Scholz conjectured in 1936 that D_397 > D_400
(he constructed a degree-400 field of small discriminant as the Hilbert class field of the
55th cyclotomic field); the question describes this as still open.

Formalization: since absolute discriminants are natural numbers, the minimum D_n is attained,
so D_397 > D_400 is equivalent to the existence of a number field K of degree 400 whose
absolute discriminant is strictly smaller than that of every number field of degree 397.
Degree is Module.finrank ℚ, discriminant is NumberField.discr.
-/

namespace OMA.S_mo_208527

theorem main :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 400 ∧
      ∀ (L : Type) [Field L] [NumberField L], Module.finrank ℚ L = 397 →
        |NumberField.discr K| < |NumberField.discr L| := by
  sorry

end OMA.S_mo_208527
