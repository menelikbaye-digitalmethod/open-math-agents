import Mathlib

/-!
# The square positivity certificate for billiard codes

George Tokarsky, Jacob Garber, Boyan Marinov, and Kenneth Moore,
*One Hundred and Twelve Point Three Degree Theorem*,
Section 13, The Gradient Algorithm.
https://arxiv.org/abs/1808.06667

A boundary function is a finite sum of sine or cosine terms with linear phases.
If its value at the center exceeds the radius times the stated coefficient
bound, the function is positive everywhere on the closed square. Applying the
certificate simultaneously to the defining inequalities certifies a code region.
-/

namespace OMA.S_arxiv_1808_06667

noncomputable def trigSum (useSine : Bool) {k : ℕ}
    (u m n : Fin k → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, u i * (if useSine then Real.sin else Real.cos) (m i * x + n i * y)

noncomputable def gradientBound {k : ℕ} (u m n : Fin k → ℝ) : ℝ :=
  ∑ i, |u i| * (|m i| + |n i|)

theorem main : ∀ {J : Type*} (k : J → ℕ) (useSine : J → Bool)
    (u m n : (j : J) → Fin (k j) → ℝ)
    (b₁ b₂ r : ℝ) (hr : 0 < r)
    (hcenter : ∀ j, 0 < trigSum (useSine j) (u j) (m j) (n j) b₁ b₂)
    (hmargin : ∀ j, 0 < trigSum (useSine j) (u j) (m j) (n j) b₁ b₂ -
      r * gradientBound (u j) (m j) (n j)),
    ∀ a₁ a₂ : ℝ, |a₁ - b₁| ≤ r → |a₂ - b₂| ≤ r →
      ∀ j, 0 < trigSum (useSine j) (u j) (m j) (n j) a₁ a₂ := by
  sorry

end OMA.S_arxiv_1808_06667
