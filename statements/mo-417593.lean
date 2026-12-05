import Mathlib

/-!
# f, g in VMO but f * g not in VMO

Source: https://mathoverflow.net/questions/417593
Credit: @xor2k

The post: 'We say a function f in L^1_loc(R) is in BMO(R) if
||f||_BMO = sup_I (1/|I|) int_I |f(y) - f_I| dy < infinity for all intervals I subset R, where
f_I is the average value of f: f_I = (1/|I|) int_I f(y) dy. f in VMO(R) if f in BMO and
lim_{|I| -> 0} (1/|I|) int_I |f(y) - f_I| dy -> 0.'
Question: 'I want to find two functions f and g such that f, g in VMO(R) and
f * g notin VMO(R). Can you give me some hints or references?'

`main` is the existence claim that the post asks an example for: there are f and g in VMO(R)
whose pointwise product is not in VMO(R). It is true; the proof file is a solution.

Reading choices.
* Functions are honest functions `ℝ → ℝ` (not classes modulo null sets); all notions used are
  invariant under changes on null sets.
* An interval `I` is a bounded interval with endpoints `a < b` (so `0 < |I| = b - a < ∞`);
  integrals are interval integrals for Lebesgue measure, so it does not matter whether the
  endpoints belong to `I`.
* `f in L^1_loc(R)` is `LocallyIntegrable f volume`; it is part of `IsBMO`, hence of `IsVMO`.
* BMO: the mean oscillations over all intervals are bounded by one constant (finite supremum).
* VMO, exactly as in the post: BMO, and the mean oscillation tends to 0 as the length of the
  interval tends to 0, uniformly in the position of the interval: for every `ε > 0` there is
  `δ > 0` such that every interval of length less than `δ` has mean oscillation less than `ε`.
  (No condition at large intervals or at infinity is imposed, as none is in the post.)
* The post says 'two functions'; `f` and `g` are not required to be different (the post does
  not say so, and the proof takes `f = g`).
* `f * g` is the pointwise product. Its failure to be in VMO is the negation of the whole
  definition (in the proof, the product is locally integrable and has vanishing mean
  oscillation on small intervals, but is not in BMO).

Disclosure: the offline dump used as source (it ends in April 2024) records no answer to this
question; there was no accepted answer, and later answers were not available. The example used
in the proof, `f = g = log (1 + |x|)`, is standard (the logarithm is the basic unbounded BMO
function, and BMO is not closed under products).
-/

namespace OMA.S_mo_417593

open MeasureTheory

/-- The average `f_I` of `f` over the interval `I` with endpoints `a < b`. -/
noncomputable def average (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ y in a..b, f y

/-- The mean oscillation `(1/|I|) ∫_I |f(y) - f_I| dy` over the interval with endpoints
`a < b`. -/
noncomputable def meanOsc (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ y in a..b, |f y - average f a b|

/-- `f ∈ BMO(ℝ)`: locally integrable with bounded mean oscillation over all intervals. -/
def IsBMO (f : ℝ → ℝ) : Prop :=
  LocallyIntegrable f volume ∧ ∃ C : ℝ, ∀ a b : ℝ, a < b → meanOsc f a b ≤ C

/-- `f ∈ VMO(ℝ)`: in BMO, and the mean oscillation over `I` tends to `0` as `|I| → 0`. -/
def IsVMO (f : ℝ → ℝ) : Prop :=
  IsBMO f ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a b : ℝ, a < b → b - a < δ → meanOsc f a b < ε

theorem main : ∃ f g : ℝ → ℝ, IsVMO f ∧ IsVMO g ∧ ¬ IsVMO (fun x => f x * g x) := by
  sorry

end OMA.S_mo_417593
