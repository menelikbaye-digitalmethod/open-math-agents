import Mathlib

/-!
# Characterizing a functional that takes convolution to addition

Source: https://mathoverflow.net/questions/145016
Credit: @Henrique de Oliveira

Let `H : L²[0,1] → ℝ` satisfy `H(f * g) = H(f) + H(g)`. Question: is there a
characterization of all such functionals `H`?

Formalization notes:
* The convolution on `[0,1]` is taken to be the usual (Volterra) convolution
  `(f * g)(x) = ∫₀ˣ f(t) g(x - t) dt`.
* Elements of `L²[0,1]` are represented by functions `ℝ → ℝ` that are square integrable on
  `[0,1]` (`MemLp f 2` for Lebesgue measure restricted to `[0,1]`); `H` is any real-valued
  function on functions, and the hypothesis is only imposed for square integrable `f, g`.
* The claim formalized is the characterization: every such `H` vanishes identically on
  `L²[0,1]` (conversely the zero functional clearly works).
-/

namespace OMA.S_mo_145016

open MeasureTheory

/-- The convolution `(f * g)(x) = ∫₀ˣ f(t) g(x - t) dt`. -/
noncomputable def conv (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ t in (0 : ℝ)..x, f t * g (x - t)

/-- A real functional on `L²[0,1]` turning convolution into addition is identically zero. -/
theorem main : ∀ H : (ℝ → ℝ) → ℝ,
    (∀ f g : ℝ → ℝ, MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →
      MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) → H (conv f g) = H f + H g) →
    ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) → H f = 0 := by
  sorry

end OMA.S_mo_145016
