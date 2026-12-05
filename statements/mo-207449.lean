import Mathlib

/-!
# Accuracy of the truncated Hausdorff moment problem

Source: https://mathoverflow.net/questions/207449
Credit: @harryxo

Among measurable functions from the unit interval to itself with prescribed
moments through degree n, the question asks for lower bounds on the largest
and smallest possible diameter in the L¹, L², and L∞ norms.

Formalization notes:
* Profiles are measurable functions on ℝ with values in [0,1]. Their values
  outside [0,1] are irrelevant, and every profile on [0,1] extends by zero.
* Moment indices run from zero through n, inclusive. The zeroth moment is
  allowed to vary, as in the displayed definition of the source.
* The Lᵖ distance uses Lebesgue measure restricted to (0,1]. Omitting the left
  endpoint does not change the norm. In particular, the L∞ norm is essential.
* The outer extrema range over realized moment data, parameterized by profiles.

`main` gives the sharp lower bounds, namely one for the largest diameter and
zero for the smallest diameter, and asserts that these are exact.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_207449

/-- A measurable profile taking values in the unit interval. -/
def Profile := {f : ℝ → ℝ // Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1}

/-- The moment of degree i with respect to Lebesgue measure. -/
noncomputable def moment (f : Profile) (i : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ i * f.val x

/-- The diameter in Lᵖ of the set of profiles with the given moment data. -/
noncomputable def diameter (n : ℕ) (p : ℝ≥0∞) (s : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ⨆ (f : {f : Profile // ∀ i : Fin (n + 1), moment f i = s i})
    (g : {g : Profile // ∀ i : Fin (n + 1), moment g i = s i}),
    eLpNorm (fun x => f.val.val x - g.val.val x) p (volume.restrict (Ioc (0 : ℝ) 1))

theorem main : ∀ (n : ℕ) (p : ℝ≥0∞), (p = 1 ∨ p = 2 ∨ p = ⊤) →
    (⨆ f : Profile, diameter n p (fun i => moment f i)) = 1 ∧
    (⨅ f : Profile, diameter n p (fun i => moment f i)) = 0 := by
  sorry

end OMA.S_mo_207449
