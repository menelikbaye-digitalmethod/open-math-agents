import Mathlib

/-!
# L^p norms of Littlewood-Paley blocks

Source: https://mathoverflow.net/questions/118316
Credit: @Aryan-Poonacha

Quoted ask: Is it possible to show that all the L^p(ℝ^n) norms of a given Littlewood-Paley block
are equivalent or else find a counterexample?
The question explains: by Littlewood-Paley blocks I mean functions whose Fourier transform is
supported in an annulus [...] for a block supported in {2^{j-1} ≤ |ξ| ≤ 2^{j+1}}.

Left out: nothing.

Reading. Equivalence of all the norms means: for every dimension n, every block index j and all
exponents p, q ∈ [1, ∞] there is a constant C > 0 with ‖f‖_q ≤ C ‖f‖_p for every f ∈ L^p(ℝ^n)
whose Fourier transform is supported in the closed annulus 2^{j-1} ≤ |ξ| ≤ 2^{j+1}. Since p and q
range over all pairs, this gives both directions of each comparison. The Fourier support is
meant in the sense of distributions: ∫ f · 𝓕φ = 0 for every smooth compactly supported φ whose
support misses the annulus. ℝ^n is `EuclideanSpace ℝ (Fin n)` and 𝓕 is Mathlib's Fourier
transform.

Answer: no. Already for n = 1, j = 0, the functions f whose Fourier transforms are narrower and
narrower smooth bumps of height one at ξ = 1 have ‖f‖_1 ≥ 1 while ‖f‖_∞ tends to zero.

I read the question page on 2026-11-29 (UTC). It had no answers and no comments. The answer and
the proof here are this submission's own, not taken from the source. The statement below is the
claim as asked; it is false.
-/

open MeasureTheory
open scoped ENNReal FourierTransform

namespace OMA.S_mo_118316

theorem main :
    ∀ (n : ℕ) (j : ℤ) (p q : ℝ≥0∞), 0 < n → 1 ≤ p → 1 ≤ q →
      ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, MemLp f p volume →
        (∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, HasCompactSupport (φ : _ → ℂ) →
          Disjoint (tsupport (φ : _ → ℂ))
            {ξ : EuclideanSpace ℝ (Fin n) | (2 : ℝ) ^ (j - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (j + 1)} →
          (∫ x, f x * (𝓕 (φ : _ → ℂ)) x) = 0) →
        eLpNorm f q volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  sorry

end OMA.S_mo_118316
