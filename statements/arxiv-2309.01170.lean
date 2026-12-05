import Mathlib

/-!
# Horizontal segments in the Heisenberg group

Bin Chen, Juan Zhang, Peibiao Zhao, and Xia Zhao, *The Minkowski problem in
Heisenberg groups*, equation (2.5).
https://arxiv.org/abs/2309.01170

The twisted combination uses the multiplication and anisotropic dilation
in the coordinates of Section 2. On a horizontal plane it agrees with
the ordinary affine combination of the same two points.
-/

namespace OMA.S_arxiv_2309_01170

abbrev Point (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × ℝ

def multiply {n : ℕ} (p q : Point n) : Point n :=
  (p.1 + q.1, p.2.1 + q.2.1,
    p.2.2 + q.2.2 + 2 * ∑ i, (p.1 i * q.2.1 i - q.1 i * p.2.1 i))

def dilate {n : ℕ} (s : ℝ) (p : Point n) : Point n :=
  (s • p.1, s • p.2.1, s ^ 2 * p.2.2)

theorem main : ∀ (n : ℕ) (p q : Point n) (s : ℝ), s ∈ Set.Icc 0 1 →
    (multiply (-p) q).2.2 = 0 →
    multiply p (dilate s (multiply (-p) q)) = (1 - s) • p + s • q := by
  sorry

end OMA.S_arxiv_2309_01170
