import Mathlib

/-! # Periodic solution for a linear parabolic equation — existence and regularity
Source: https://mathoverflow.net/questions/433454

This formalizes the basic energy formulation on the smooth connected bounded domain
(0,1) in one space dimension. The spatial flux `g` is characterized weakly, and
the second identity is the space-time weak equation with periodic test functions.
-/
namespace OMA.S_mo_433454
open MeasureTheory Set
open scoped ContDiff
abbrev Q (T : ℝ) := Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1
noncomputable abbrev μ (T : ℝ) := (volume : Measure (ℝ × ℝ)).restrict (Q T)
def periodic (T : ℝ) (v : ℝ × ℝ → ℝ) := ∀ t x, v (t + T, x) = v (t, x)
def energySolution (T : ℝ) (c f u g : ℝ × ℝ → ℝ) : Prop :=
  MemLp u 2 (μ T) ∧ MemLp g 2 (μ T) ∧
  (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Q T → HasCompactSupport φ →
    (∫ p, u p * deriv (fun x => φ (p.1, x)) p.2 ∂μ T) =
      -(∫ p, g p * φ p ∂μ T)) ∧
  (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → periodic T φ →
    (∫ p, -u p * deriv (fun t => φ (t, p.2)) p.1 +
        g p * deriv (fun x => φ (p.1, x)) p.2 + c p * u p * φ p ∂μ T) =
      ∫ p, f p * φ p ∂μ T)
theorem main : ∀ T : ℝ, 0 < T → ∀ c f : ℝ × ℝ → ℝ, periodic T c → periodic T f →
    MemLp c ⊤ (μ T) → MemLp f 2 (μ T) → ∃ u g, energySolution T c f u g := by sorry
end OMA.S_mo_433454
