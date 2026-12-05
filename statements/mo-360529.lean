import Mathlib

/-!
# Condition on a function to have a Fourier transform in $L^{2-\varepsilon}$

Source: https://mathoverflow.net/questions/360529

A sufficient structural condition is that the function is a finite
linear combination of bounded interval indicators. No continuity or
differentiability is imposed. Each such transform belongs to every
finite (L^p) with (p>1).
-/

namespace OMA.S_mo_360529

open MeasureTheory Set
open scoped FourierTransform

theorem main :
    ∀ {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (c : ι → ℂ)
      (f : ℝ → ℂ),
      (∀ x, f x = ∑ i ∈ s, (Ioc (a i) (b i)).indicator (fun _ => c i) x) →
      ∀ p : ℝ, 1 < p → MemLp (𝓕 f) (ENNReal.ofReal p) := by
  sorry

end OMA.S_mo_360529
