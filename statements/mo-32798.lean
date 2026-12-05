import Mathlib

/-!
# Theorems in affine geometry which can be proved using only dilations, generalized to metric spaces

Source: https://mathoverflow.net/questions/32798
Credit: @bry789123-star

The post states, as the fact behind Menelaus' theorem, that in an affine space the composition
of two dilations (homotheties) of coefficients ε, μ ∈ (0,1) is a dilation of coefficient εμ.
Stated here for a real affine space: for any centers x, y and ε, μ ∈ (0,1), the composition
of the dilation of center x and ratio ε with the dilation of center y and ratio μ equals the
dilation of some center z and ratio εμ. The post's wider question (other theorems provable by
dilations alone, and the metric-space generalization) is not what is stated.
-/

namespace OMA.S_mo_32798

theorem main : ∀ (V P : Type) [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (x y : P) (ε μ : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 → μ ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ z : P, (AffineMap.homothety x ε).comp (AffineMap.homothety y μ) =
      AffineMap.homothety z (ε * μ) := by
  sorry

end OMA.S_mo_32798
