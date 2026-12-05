import Mathlib

/-!
# Worst-case lower bound for gradient descent with constant stepsize

Benjamin Grimmer, Kevin Shu, and Alex L. Wang, *A Strengthened Conjecture on
the Minimax Optimal Constant Stepsize for Gradient Descent*, Lemma 1.
https://arxiv.org/abs/2407.11739

For every constant stepsize and every positive dimension, a smooth convex
objective attains at least the conjectured minimax objective gap in the
L = D = 1 normalization. The rate is the common value where the quadratic and Huber
test objective gaps intersect at a stepsize of at least one.
-/

namespace OMA.S_arxiv_2407_11739

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

noncomputable def iterate {d : ℕ} (f : Vec d → ℝ) (stepsize : ℝ) (x : Vec d) (n : ℕ) :
    Vec d :=
  (fun y => y - stepsize • gradient f y)^[n] x

theorem main : ∀ (d n : ℕ) (α h : ℝ), 1 ≤ α →
    (1 - α) ^ (2 * n) / 2 = 1 / (2 * (2 * (n : ℝ) * α + 1)) →
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ f (iterate f h x n) - f minimizer := by
  sorry

end OMA.S_arxiv_2407_11739
