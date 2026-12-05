import Mathlib

/-!
# A polynomially accelerated fixed-point iteration for vector problems

Source: https://arxiv.org/abs/2511.09012 (Proposition 1 and equations 13–16)
-/

open Asymptotics Filter
open scoped InnerProductSpace Topology

namespace OMA.S_arxiv_2511_09012

noncomputable def blend {d : ℕ} (w : ℝ)
    (x y z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 - w) ^ 2 • x + (2 * w * (1 - w)) • y + w ^ 2 • z

noncomputable def fittedWeight {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : ℝ) (r s : E) : ℝ :=
  (⟪r - s, r⟫_ℝ + θ ^ 2) / (‖r - s‖ ^ 2 + θ ^ 2)

noncomputable def fitLoss {d : ℕ} (θ : ℝ) (r s : EuclideanSpace ℝ (Fin d)) (w : ℝ) : ℝ :=
  ‖w • (r - s) - r‖ ^ 2 + θ ^ 2 * (w - 1) ^ 2

/--
The quadratic blend of three errors has the unique constant-preserving coefficients
that give a double zero at the dominant multiplier. It cancels the dominant mode
under assumptions A1 and A2, and is exact for a geometric error sequence.
The residual fit has the stated unique minimum for positive regularization.
For the fixed positive regularization in equation 15, exact scalar recovery fails
even on nonzero geometric errors. The last conjunct gives the remaining error.
-/
theorem main :
    (∀ (d : ℕ) (m : ℝ) (e : ℕ → EuclideanSpace ℝ (Fin d)),
      |m| < 1 →
      (∀ᶠ n in atTop, ‖e (n + 1)‖ < ‖e n‖) →
      (fun n => e (n + 1) - m • e n) =o[atTop] e →
      (∀ a b : ℝ, (1 - a - b + a * m + b * m ^ 2 = 0 ∧ a + 2 * b * m = 0) ↔
        (a = -2 * m / (1 - m) ^ 2 ∧ b = 1 / (1 - m) ^ 2)) ∧
      (fun n => blend (1 - m)⁻¹ (e n) (e (n + 1)) (e (n + 2))) =o[atTop] e ∧
      ((∀ n, e (n + 1) = m • e n) →
        ∀ n, blend (1 - m)⁻¹ (e n) (e (n + 1)) (e (n + 2)) = 0)) ∧
    (∀ (d : ℕ) (θ : ℝ) (r s : EuclideanSpace ℝ (Fin d)), 0 < θ →
      ∀ w : ℝ, w ≠ fittedWeight θ r s → fitLoss θ r s (fittedWeight θ r s) < fitLoss θ r s w) ∧
    (∀ θ m x : ℝ, 0 < θ → m ≠ 0 → |m| < 1 → x ≠ 0 →
      let r := m * x - x
      let w := fittedWeight θ r (m * r)
      let y := (1 - w) ^ 2 * x + (2 * w * (1 - w)) * (m * x) + w ^ 2 * (m ^ 2 * x)
      w ≠ (1 - m)⁻¹ ∧
        y = (m * θ ^ 2 / ((1 - m) ^ 4 * x ^ 2 + θ ^ 2)) ^ 2 * x ∧ y ≠ 0) := by
  sorry

end OMA.S_arxiv_2511_09012
