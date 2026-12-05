import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R2
import Mathlib

-- Reduction HasseWeil.exists_hasMeromorphicContinuation.R2.H2.R1 of step HasseWeil.exists_hasMeromorphicContinuation.R2.H2

/-!
# Hecke Half-Plane Functional-Equation Gluing for Completed Hasse-Weil L-Functions

Reduces `HasseWeil.exists_hasMeromorphicContinuation.R2.H2` (existence of a globally meromorphic
completed Hasse-Weil `L`-function analytic on `Re s > 3/2`) to constructing a completed
`L`-function `Λ₀` holomorphic only on the right half-plane `Re s > 1/2` and satisfying the
involution functional equation `Λ₀ (2 - s) = w * Λ₀ s` (`w ^ 2 = 1`) on the critical strip
`1/2 < Re s < 3/2`.
-/

namespace OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R2_H2_R1

open WeierstrassCurve HasseWeil NumberField

/-- Hecke gluing: any function `Λ₀` holomorphic on `Re s > 1/2` satisfying
`Λ₀ (2 - s) = w * Λ₀ s` (`w ^ 2 = 1`) on `1/2 < Re s < 3/2` extends to an entire (hence
globally meromorphic and analytic on `Re s > 3/2`) function agreeing with `Λ₀` on `x > 2`. -/
def H1 : Prop :=
  ∀ (w : ℂ) (Λ₀ : ℂ → ℂ),
    w ^ 2 = 1 →
    DifferentiableOn ℂ Λ₀ {s : ℂ | (1 / 2 : ℝ) < s.re} →
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < (3 / 2 : ℝ) → Λ₀ (2 - s) = w * Λ₀ s) →
    ∃ Λ : ℂ → ℂ, Meromorphic Λ ∧
      AnalyticOnNhd ℂ Λ {s : ℂ | (3 / 2 : ℝ) < s.re} ∧
      ∀ x : ℝ, 2 < x → Λ x = Λ₀ x

/-- Existence of a half-plane completed Hasse-Weil `L`-function `Λ₀` holomorphic on `Re s > 1/2`
with strip functional equation `Λ₀ (2 - s) = w * Λ₀ s` (`w ^ 2 = 1`), matching
`c ^ (-x) * Γ(x)^[K : ℚ] * E.LSeries x` on the real ray `x > 2`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ (c : ℝ) (w : ℂ) (Λ₀ : ℂ → ℂ),
      0 < c ∧ w ^ 2 = 1 ∧
      DifferentiableOn ℂ Λ₀ {s : ℂ | (1 / 2 : ℝ) < s.re} ∧
      (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < (3 / 2 : ℝ) → Λ₀ (2 - s) = w * Λ₀ s) ∧
      ∀ x : ℝ, 2 < x →
        Λ₀ x = (c : ℂ) ^ (-(x : ℂ)) * Complex.Gamma x ^ Module.finrank ℚ K * E.LSeries x

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R2.H2 := by
  intro h1 h2 K _ _ E _
  obtain ⟨c, w, Λ₀, hc, hw, hdiff, hfe, hray⟩ := h2 K E
  obtain ⟨Λ, hmer, han, heq⟩ := h1 w Λ₀ hw hdiff hfe
  exact ⟨c, Λ, hc, hmer, han, fun x hx => (heq x hx).trans (hray x hx)⟩

end OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R2_H2_R1
