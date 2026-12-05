import Mathlib

/-!
# MathOverflow 154646: Carleson's theorem on the two-dimensional torus

Source: https://mathoverflow.net/questions/154646

For an L² function on the flat two-dimensional torus, do its Laplace spectral partial sums
converge almost everywhere? The discussion singles out this case of the manifold question.
We sum whole eigenspaces at once, by squared frequency, and use normalized Haar measure.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_154646

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators

/-- The product of the normalized Haar measures on the two circles. -/
noncomputable def torusMeasure : Measure (UnitAddTorus (Fin 2)) :=
  Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle (T := 1))

/-- The Fourier sum through squared frequency `N`, including the entire boundary shell. -/
noncomputable def spectralSum (f : UnitAddTorus (Fin 2) → ℂ) (N : ℕ)
    (x : UnitAddTorus (Fin 2)) : ℂ :=
  ∑ k ∈ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
      (fun k => k.1 ^ 2 + k.2 ^ 2 ≤ (N : ℤ)),
    let χ := mFourier (![k.1, k.2] : Fin 2 → ℤ)
    (∫ y, star (χ y) * f y ∂torusMeasure) * χ x

theorem main : ∀ f : UnitAddTorus (Fin 2) → ℂ,
    MemLp f 2 torusMeasure →
    ∀ᵐ x ∂torusMeasure, Tendsto (fun N => spectralSum f N x) atTop (nhds (f x)) := by
  sorry

end OMA.S_mo_154646
