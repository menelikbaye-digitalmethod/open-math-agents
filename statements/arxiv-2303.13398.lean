import Mathlib

/-!
# Product of SO(3) curve operators

Honghuai Fang, *SO(3)-Berezin-Toeplitz quantization and the AJ conjecture*,
equation (22) in the proof of Theorem 4.1.
https://arxiv.org/abs/2303.13398

Use the coordinate action (20) for the two opposite translations in each
curve operator. The identity holds on the quantization space by restriction
of this pointwise identity on coordinate functions.
-/

namespace OMA.S_arxiv_2303_13398

noncomputable def phase (r : ℕ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I / (2 * (r : ℂ) + 1))

noncomputable def magneticTranslate (r : ℕ) (a b : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * ((a : ℂ) * (q : ℂ) - (b : ℂ) * (p : ℂ))) *
    φ (p + a / (2 * (r : ℝ) + 1)) (q + b / (2 * (r : ℝ) + 1))

noncomputable def curve (r : ℕ) (a b : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ) : ℂ :=
  -(magneticTranslate r a b φ p q + magneticTranslate r (-a) (-b) φ p q)

theorem main : ∀ (r : ℕ) (a b c d : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ),
    curve r c d (curve r a b φ) p q =
      -(phase r ^ (a * d - b * c)) * curve r (a + c) (b + d) φ p q -
      phase r ^ (b * c - a * d) * curve r (a - c) (b - d) φ p q := by
  sorry

end OMA.S_arxiv_2303_13398
