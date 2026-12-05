import Mathlib

/-!
# Smooth weighted primitives away from zero

Stefan Buschenhenke, Isroil A. Ikromov, and Detlef Müller,
*Estimates for maximal functions associated to hypersurfaces in ℝ³ with height
h < 2, Part II*, Lemma 7.1.
https://arxiv.org/abs/2209.07352

For any smooth real function V on a real interval excluding zero and any natural
number B, a smooth U exists whose product with z^(B+1) has derivative V(z) z^B
on the interval. Derivatives at included endpoints are taken within the interval.
-/

open scoped ContDiff

namespace OMA.S_arxiv_2209_07352

theorem main : ∀ (B : ℕ) (I : Set ℝ), I.OrdConnected → 0 ∉ I →
    ∀ (V : ℝ → ℝ), ContDiffOn ℝ ∞ V I →
    ∃ U : ℝ → ℝ, ContDiffOn ℝ ∞ U I ∧
      ∀ z ∈ I, HasDerivWithinAt (fun x => U x * x ^ (B + 1)) (V z * z ^ B) I z := by
  sorry

end OMA.S_arxiv_2209_07352
