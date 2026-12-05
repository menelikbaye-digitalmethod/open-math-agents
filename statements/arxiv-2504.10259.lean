import Mathlib

/-!
# Opposite translations preserve the blurred image

Markus Juvonen, Bjørn Jensen, Ilmari Pohjola, Yiqiu Dong, and Samuli Siltanen,
*Dual-grid parameter choice method with application to image deblurring*,
Section 2.1, equation (4).
https://arxiv.org/abs/2504.10259

The continuous forward model is a two-dimensional convolution. Translating the
image and the point spread function by opposite displacements leaves the
measured image unchanged at every point.
-/

namespace OMA.S_arxiv_2504_10259

noncomputable def blur (p f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ y, f (x - y) * p y

theorem main : ∀ (p f : ℝ × ℝ → ℝ) (s : ℝ × ℝ),
    blur p f = blur (fun x => p (x - s)) (fun x => f (x + s)) := by
  sorry

end OMA.S_arxiv_2504_10259
