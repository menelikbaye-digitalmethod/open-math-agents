import Mathlib

/-!
# Can an ideal in the ring of entire functions be non-finitely generated?

Source: https://mathoverflow.net/questions/481478 (asked by Haze)

Let `I` be an ideal in the ring `R` of all holomorphic functions of a single complex variable on
the complex plane. Is it possible for `I` to be non-finitely generated?

Formalization notes:
* `R` is the subring `entire` of `ℂ → ℂ` (with pointwise operations) consisting of the
  complex-differentiable (equivalently, holomorphic) functions `ℂ → ℂ`.
* `main` is the affirmative answer: some ideal of `R` is not finitely generated.
-/

namespace OMA.S_mo_481478

/-- The ring of entire functions. -/
def entire : Subring (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  mul_mem' ha hb := Differentiable.mul ha hb
  one_mem' := differentiable_const 1
  add_mem' ha hb := Differentiable.add ha hb
  zero_mem' := differentiable_const 0
  neg_mem' ha := Differentiable.neg ha

/-- The ring of entire functions has an ideal that is not finitely generated. -/
theorem main : ∃ I : Ideal entire, ¬ I.FG := by
  sorry

end OMA.S_mo_481478
