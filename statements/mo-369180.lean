import Mathlib

/-!
# Frêchet differentiability of the composition on a suitable Banach space

Source: https://mathoverflow.net/questions/369180
Credit: @thomasfredrickson

The question, as updated by the asker (following a comment of Giorgio Metafune):
let `E = C_0(ℝ)` and `T : E → E`, `T(f) = f ∘ f`. Show (if true) that `T` is Fréchet
differentiable at all `f ∈ C^1(ℝ)`.

Formalization notes:
* `E = C_0(ℝ)` is Mathlib's `ZeroAtInftyContinuousMap ℝ ℝ` (continuous real functions on `ℝ`
  tending to `0` at infinity) with its sup norm.
* For `f ∈ C_0(ℝ)` the function `f ∘ f` tends to `f 0` at infinity, so it is bounded and
  continuous but in general not in `C_0(ℝ)`. We therefore take the codomain of `T` to be the
  Banach space `BoundedContinuousFunction ℝ ℝ` of bounded continuous functions with the sup
  norm, which contains `C_0(ℝ)` isometrically (via `toBCF`). Fréchet differentiability into
  any normed subspace containing the values of `T` implies Fréchet differentiability into this
  space, so this is the widest reading of the claim.
* Fréchet differentiable at `f` is `DifferentiableAt ℝ T f` (a continuous linear map `L` with
  `T (f + h) - T f - L h = o(‖h‖)`), and `f ∈ C^1(ℝ)` is `ContDiff ℝ 1 f`.
-/

namespace OMA.S_mo_369180

/-- `T f = f ∘ f`, viewed as a bounded continuous function on `ℝ`. -/
noncomputable def T (f : ZeroAtInftyContinuousMap ℝ ℝ) : BoundedContinuousFunction ℝ ℝ :=
  f.toBCF.compContinuous f.toContinuousMap

/-- The asker's updated claim: `T` is Fréchet differentiable at every `f ∈ C_0(ℝ)` that is
`C^1`. -/
theorem main : ∀ f : ZeroAtInftyContinuousMap ℝ ℝ, ContDiff ℝ 1 (f : ℝ → ℝ) →
    DifferentiableAt ℝ T f := by
  sorry

end OMA.S_mo_369180
