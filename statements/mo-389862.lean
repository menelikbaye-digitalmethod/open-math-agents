import Mathlib.Analysis.Fourier.AddCircle

/-!
# Weak-type inequality for the partial Fourier sum operator

Source: https://mathoverflow.net/questions/389862

We use the period-one circle with its probability Haar measure. A fundamental interval has
length one, so this is the Lebesgue measure and Fourier normalization on `[0,1]`, with its
endpoints identified up to a null set. The Fourier coefficient is indexed by the integer
frequency. The symmetric partial sum includes both endpoints `-N` and `N`.

The first assertion bounds the measure of each superlevel set by the same constant,
equivalently bounding the supremum over positive cutoffs. The second assertion gives
a strictly increasing sequence of positive cutoffs for each integrable function, with
pointwise convergence to the function almost everywhere.
-/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_mo_389862

noncomputable def partialSum (N : ℕ) (f : AddCircle (1 : ℝ) → ℂ)
    (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierCoeff f n * fourier n x

theorem main :
    (∃ C : ℝ, 0 < C ∧
      ∀ (f : AddCircle (1 : ℝ) → ℂ), Integrable f AddCircle.haarAddCircle →
        ∀ (a : ℝ), 0 < a → ∀ N : ℕ, 0 < N →
          AddCircle.haarAddCircle.real {x | a < ‖partialSum N f x‖} ≤
            C / a * ∫ x, ‖f x‖ ∂AddCircle.haarAddCircle) ∧
    (∀ (f : AddCircle (1 : ℝ) → ℂ), Integrable f AddCircle.haarAddCircle →
      ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ m, 0 < u m) ∧
        ∀ᵐ x ∂AddCircle.haarAddCircle,
          Tendsto (fun m => partialSum (u m) f x) atTop (𝓝 (f x))) := by
  sorry

end OMA.S_mo_389862
