import Mathlib

/-!
# Absence of fixed points of a singular integral transform on `L²(0, ∞)`

Source: https://mathoverflow.net/questions/306790
Credit: Sudharsan Rajendiran

For `f ∈ L²(0, ∞)` and a fixed `x₀ ∈ (0, ∞)` set
`g_f(y) = (1 / (y - x₀)) ∫₀^∞ f(x) x y / (x² + y² + 1) dx`.
The asker reports that numerically there seems to be no function with `g_f = f`, and asks
for a proof that always `g_f ≠ f`. We state this claim.

Conventions:
* `f` is real valued; this loses nothing, since the kernel is real, so the real and
  imaginary parts of a complex fixed point would be real fixed points;
* `f = 0` is trivially a fixed point, so we require `f` to be nonzero as an element of
  `L²(0, ∞)`, i.e. not almost everywhere zero on `(0, ∞)`;
* `g_f = f` is read as equality almost everywhere on `(0, ∞)` (the set `{x₀}` is null).
-/

namespace OMA.S_mo_306790

open MeasureTheory Set

/-- The transform `g_f(y) = (1 / (y - x₀)) ∫₀^∞ f(x) x y / (x² + y² + 1) dx`. -/
noncomputable def transform (x₀ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 / (y - x₀)) * ∫ x in Ioi (0 : ℝ), f x * (x * y / (x ^ 2 + y ^ 2 + 1))

/-- No nonzero `f ∈ L²(0, ∞)` is a fixed point of the transform. -/
theorem main :
    ∀ x₀ : ℝ, 0 < x₀ → ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Ioi 0)) →
      ¬ (f =ᵐ[volume.restrict (Ioi 0)] 0) →
        ¬ (∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), transform x₀ f y = f y) := by
  sorry

end OMA.S_mo_306790
