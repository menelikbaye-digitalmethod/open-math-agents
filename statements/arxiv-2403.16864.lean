import Mathlib

/-!
# Tightness of the four finite-iteration DCA rates

Source: https://arxiv.org/abs/2403.16864, Conjecture 3.2, Theorem 3.2 (2),
and Table I. The reciprocal upper curvature is zero for an infinite upper
curvature. At finite upper curvature, the two quadratic support inequalities
characterize the curvature class (Definition 2.1 and Lemma 2.1). The iterates
solve the global minimization subproblem in (DCA).
-/

open scoped RealInnerProductSpace

noncomputable section

namespace OMA.S_arxiv_2403_16864

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Subgrad {d : ℕ} (μ l : ℝ) (f : Space d → ℝ) (x g : Space d) : Prop :=
  ∀ y, (μ / 2) * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪g, y - x⟫ ∧
    (0 < l → f y - f x - ⟪g, y - x⟫ ≤ (l⁻¹ / 2) * ‖y - x‖ ^ 2)

def Curvature {d : ℕ} (μ l : ℝ) (f : Space d → ℝ) : Prop :=
  LowerSemicontinuous f ∧
    if l = 0 then ConvexOn ℝ Set.univ (fun x => f x - (μ / 2) * ‖x‖ ^ 2)
    else ∀ x, ∃ g, Subgrad μ l f x g

inductive Regime where
  | p1 | p2 | p3 | p4

def threshold (μ₁ μ₂ l₂ : ℝ) : ℝ := μ₁⁻¹ + μ₂⁻¹ + l₂

def domainOne (μ₁ μ₂ l₁ l₂ : ℝ) : Prop :=
  0 < l₂ ∧ l₁ ≤ l₂ ∧ 0 ≤ μ₁ ∧ μ₁ * l₂ < 1 ∧
    (0 ≤ μ₂ ∨
      (0 < -μ₂ ∧ -μ₂ < μ₁ ∧ threshold μ₁ μ₂ l₂ ≤ l₁ * (2 + (l₂ * μ₂)⁻¹)))

def domainThree (μ₁ μ₂ l₁ l₂ : ℝ) : Prop :=
  0 < -μ₂ ∧ -μ₂ < μ₁ ∧ μ₁ * l₂ < 1 ∧ μ₂ * l₁ < 1 ∧
    threshold μ₁ μ₂ l₂ ≤ 0 ∧
    (0 < l₂ → l₁ * (2 + (l₂ * μ₂)⁻¹) ≤ threshold μ₁ μ₂ l₂)

def domain : Regime → ℝ → ℝ → ℝ → ℝ → Prop
  | .p1, μ₁, μ₂, l₁, l₂ => domainOne μ₁ μ₂ l₁ l₂
  | .p2, μ₁, μ₂, l₁, l₂ => domainOne μ₂ μ₁ l₂ l₁
  | .p3, μ₁, μ₂, l₁, l₂ => domainThree μ₁ μ₂ l₁ l₂
  | .p4, μ₁, μ₂, l₁, l₂ => domainThree μ₂ μ₁ l₂ l₁

def rateOne (μ l₁ l₂ : ℝ) : ℝ :=
  l₁ * (1 - μ * l₂) / (1 - μ * l₁) +
    l₂ * (1 + μ * (l₂ - l₁) / (1 - μ * l₁))

def rateThree (μ₁ μ₂ l₁ l₂ : ℝ) : ℝ :=
  l₁ * threshold μ₁ μ₂ l₂ / (threshold μ₁ μ₂ l₂ - l₁) + l₂ / (1 + μ₂ * l₂)

def rate : Regime → ℝ → ℝ → ℝ → ℝ → ℝ
  | .p1, μ₁, _, l₁, l₂ => rateOne μ₁ l₁ l₂
  | .p2, _, μ₂, l₁, l₂ => rateOne μ₂ l₂ l₁
  | .p3, μ₁, μ₂, l₁, l₂ => rateThree μ₁ μ₂ l₁ l₂
  | .p4, μ₁, μ₂, l₁, l₂ => rateThree μ₂ μ₁ l₂ l₁

def Trajectory {d : ℕ} (μ₁ μ₂ l₁ l₂ : ℝ) (f₁ f₂ : Space d → ℝ) (N : ℕ)
    (x g₁ g₂ : ℕ → Space d) : Prop :=
  (∀ k ≤ N, Subgrad μ₁ l₁ f₁ (x k) (g₁ k) ∧ Subgrad μ₂ l₂ f₂ (x k) (g₂ k)) ∧
    ∀ k < N, ∀ w, f₁ (x (k + 1)) - ⟪g₂ k, x (k + 1)⟫ ≤ f₁ w - ⟪g₂ k, w⟫

/-- Each coefficient in (2) is unimprovable for each positive iteration count. -/
theorem main : ∀ (r : Regime) (μ₁ μ₂ l₁ l₂ : ℝ),
    0 ≤ l₁ → 0 ≤ l₂ → 0 < l₁ + l₂ → μ₁ * l₁ < 1 → μ₂ * l₂ < 1 →
    (0 < μ₁ + μ₂ ∨ (μ₁ = 0 ∧ μ₂ = 0)) →
    domain r μ₁ μ₂ l₁ l₂ → ∀ N : ℕ, 0 < N →
    ∀ c : ℝ, rate r μ₁ μ₂ l₁ l₂ < c →
    ∃ (d : ℕ) (f₁ f₂ : Space d → ℝ) (x g₁ g₂ : ℕ → Space d),
      Curvature μ₁ l₁ f₁ ∧ Curvature μ₂ l₂ f₂ ∧
      (∃ b : ℝ, ∀ z, b ≤ f₁ z - f₂ z) ∧
      Trajectory μ₁ μ₂ l₁ l₂ f₁ f₂ N x g₁ g₂ ∧
      ∀ k ≤ N, f₁ (x 0) - f₂ (x 0) - (f₁ (x N) - f₂ (x N)) <
        c * (N : ℝ) * (‖g₁ k - g₂ k‖ ^ 2 / 2) := by sorry

end OMA.S_arxiv_2403_16864
