import Mathlib

namespace OMA.S_arxiv_2512_04523

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
open scoped InnerProductSpace

/-- A bundle update minimizes the proximal model and passes the usual descent test. -/
def SeriousStep {n : ℕ} (f m : Space n → ℝ) (M β : ℝ) (y p : Space n) : Prop :=
  (∀ u, m p + M / 2 * ‖p - y‖ ^ 2 ≤ m u + M / 2 * ‖u - y‖ ^ 2) ∧
  β * (f y - m p) ≤ f y - f p

/-- First-order characterization of a convex function with an M-Lipschitz gradient. -/
def SmoothConvex {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n) (M : ℝ) : Prop :=
  ∀ y u, f y + ⟪g y, u - y⟫_ℝ ≤ f u ∧
    f u ≤ f y + ⟪g y, u - y⟫_ℝ + M / 2 * ‖u - y‖ ^ 2

/-- A model at the start of a bundle call, before any null step. -/
def ModelAt {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n) (y : Space n) (m : Space n → ℝ) : Prop :=
  ConvexOn ℝ Set.univ m ∧ ∀ u, f y + ⟪g y, u - y⟫_ℝ ≤ m u ∧ m u ≤ f u

theorem main :
    ∃ (A a : ℕ → ℝ) (β : ℝ), A 0 = 0 ∧ 0 < β ∧ β < 1 ∧
    (∀ k, 0 < a k ∧ A (k+1) = A k + a k) ∧
    ∀ (n : ℕ) (f : Space n → ℝ) (g : Space n → Space n) (M : ℝ), 0 < M → SmoothConvex f g M →
    ∀ (x₀ : Space n) (model : ℕ → Space n → Space n → ℝ), (∀ k y, ModelAt f g y (model k y)) →
    ∃ (x z y : ℕ → Space n), x 0 = x₀ ∧ z 0 = x₀ ∧
      (∀ k, y k = (A k / A (k+1)) • x k + (a k / A (k+1)) • z k ∧
        SeriousStep f (model k (y k)) M β (y k) (x (k+1)) ∧
        z (k+1) = z k - a k • (y k - x (k+1))) ∧
      ∀ u, (∀ v, f u ≤ f v) → ∀ k : ℕ, 0 < k →
        (k : ℝ)^2 * (f (x k) - f u) ≤ 2 * M * ‖x₀ - u‖^2 := by
  sorry

end OMA.S_arxiv_2512_04523
