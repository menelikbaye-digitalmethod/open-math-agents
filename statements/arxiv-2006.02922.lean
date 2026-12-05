import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2006_02922

open Polynomial

abbrev Coeff := Polynomial (ZMod 3)
abbrev Plane := Polynomial Coeff

noncomputable def shift : Plane := X + C (X : Coeff)

noncomputable def orbit : Plane := X ^ 3 - C ((X : Coeff) ^ 2) * X

noncomputable def shiftWithExterior (p : TrivSqZeroExt Plane Plane) : TrivSqZeroExt Plane Plane :=
  ⟨p.fst.comp shift, p.snd.comp shift⟩

/-- Lemma 3.3. The outer variable is y, the coefficient variable is z,
and the square-zero summand is the coefficient of the exterior generator w. -/
theorem main :
    (∀ p : Plane, p.comp shift = p ↔ ∃ q : Plane, p = q.comp orbit) ∧
    (∀ p : TrivSqZeroExt Plane Plane, shiftWithExterior p = p ↔
      ∃ q r : Plane, p = ⟨q.comp orbit, r.comp orbit⟩) := by sorry

end OMA.S_arxiv_2006_02922
