import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# When does sum of algebraically independent polynomial become dependent?

Source: https://mathoverflow.net/questions/468958
Credit: @yhay81

Let `f_1, …, f_n ∈ F[x_1, …, x_n]` with `f_n = g + h`, where `{f_1, …, f_{n-1}, g}` and
`{f_1, …, f_{n-1}, h}` are algebraically independent. The question asks for a characterisation
of when `{f_1, …, f_n}` is algebraically independent, and gives an example where algebraic
independence is not preserved: over `F = 𝔽_2`, `f_1 = x_1 + x_2^2`, `g = x_1^2`, `h = x_2^4`
and `f_2 = g + h = x_1^2 + x_2^4`.

That example is stated here: in `𝔽_2[x_1, x_2]` (with `x_1 = X 0`, `x_2 = X 1`) the pairs
`(f_1, g)` and `(f_1, h)` are algebraically independent over `𝔽_2`, and `(f_1, f_2)` is not.

Not stated here: the characterisation and the efficient test the question asks for.
-/

namespace OMA.S_mo_468958

open MvPolynomial

/-- `f_1 = x_1 + x_2^2`. -/
noncomputable def f1 : MvPolynomial (Fin 2) (ZMod 2) := X 0 + X 1 ^ 2

/-- `g = x_1^2`. -/
noncomputable def g : MvPolynomial (Fin 2) (ZMod 2) := X 0 ^ 2

/-- `h = x_2^4`. -/
noncomputable def h : MvPolynomial (Fin 2) (ZMod 2) := X 1 ^ 4

/-- `f_2 = g + h = x_1^2 + x_2^4`. -/
noncomputable def f2 : MvPolynomial (Fin 2) (ZMod 2) := g + h

/-- `{f_1, g}` and `{f_1, h}` are algebraically independent over `𝔽_2`, but `{f_1, f_2}` is not. -/
theorem main :
    AlgebraicIndependent (ZMod 2) ![f1, g] ∧ AlgebraicIndependent (ZMod 2) ![f1, h] ∧
      ¬ AlgebraicIndependent (ZMod 2) ![f1, f2] := by
  sorry

end OMA.S_mo_468958
