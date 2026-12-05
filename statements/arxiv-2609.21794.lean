import Mathlib

/-! # Area bound for a concave section
Source: https://arxiv.org/abs/2609.21794, proof of Theorem 1.5, equation (2.12).
Authors: Antoine Henrot, Idriss Mazari-Fouquer, Yannick Privat, Dominik Stantejsky.
A nonnegative concave cross-section over an interval has integral at least
half the product of its width and the value at any interior point. This is
the normalized continuous-section estimate used in the area bound; the
geometric projection and Maxwell eigenvalue estimates are not included.
-/
namespace OMA.S_arxiv_2609_21794

open MeasureTheory intervalIntegral Set

theorem main : ∀ (f : ℝ → ℝ) (t : ℝ),
    Continuous f → ConcaveOn ℝ (Icc 0 1) f →
    0 < t → t < 1 → 0 ≤ f 0 → 0 ≤ f 1 →
    f t / 2 ≤ ∫ x in (0 : ℝ)..1, f x := by
  sorry

end OMA.S_arxiv_2609_21794