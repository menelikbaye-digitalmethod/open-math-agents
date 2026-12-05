import Mathlib

/-!
# A reciprocal-tail integral bound for measures on `[ℓ, L]` (Lemma 4.2)

Source: arXiv:2610.35760, Zhouyu Long, "Endpoint gradient bounds for centered convex maximal
operators and probability kernels", Lemma 4.2 (Section 4, "Concentration for compact probability
profiles").

This file formalizes a PROVEN result of the paper (Lemma 4.2), not the catalogue's open
conjecture. The catalogue sentence is: "The estimates retain the fixed body's regularity data; the
endpoint for arbitrary $C^1$ and nonsmooth convex bodies remains open here."

Lemma 4.2 (verbatim). "For a finite positive measure σ on [ℓ, L] and 0 < h ≤ 1/2, set
Wh (a) = σ([a(1 − h), L]). Then
                ∫ dσ(a) / Wh (a) ≤ Cℓ,L h−1 .
The denominator is positive for σ-almost every a."

Translation choices:
* `0 < ℓ < L` (the paper's `[ℓ, L]` is a nondegenerate interval of positive radii).
* "a finite positive measure σ on [ℓ, L]": a finite measure `σ` on `ℝ` with `σ [ℓ, L]ᶜ = 0`.
* `Wh (a) = σ([a(1 − h), L])` is `σ (Set.Icc (a * (1 - h)) L)`.
* The integral `∫ dσ(a)/Wh(a)` is the lower Lebesgue integral in `ℝ≥0∞` of `1 / Wh(a)`
  (with `1 / 0 = ∞`), so no integrability side condition is needed.
* `Cℓ,L` (a constant depending only on `ℓ, L`) is given explicitly as `2L/ℓ`; this is stronger
  than the existential form.
* Both assertions are stated for every `h ∈ (0, 1/2]`: `Wh(a) > 0` for `σ`-a.e. `a`, and the
  integral bound.
-/

namespace OMA.S_arxiv_2610_35760

open MeasureTheory

/-- Lemma 4.2 of arXiv:2610.35760, with the explicit constant `Cℓ,L = 2L/ℓ`. -/
theorem main : ∀ (ℓ L : ℝ), 0 < ℓ → ℓ < L → ∀ (σ : Measure ℝ), IsFiniteMeasure σ →
    σ (Set.Icc ℓ L)ᶜ = 0 → ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
      (∀ᵐ a ∂σ, 0 < σ (Set.Icc (a * (1 - h)) L)) ∧
      ∫⁻ a, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ ≤ ENNReal.ofReal (2 * L / ℓ / h) := by
  sorry

end OMA.S_arxiv_2610_35760
