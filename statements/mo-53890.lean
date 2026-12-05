import Mathlib

/-! # Radon transform and Log-concavity
https://mathoverflow.net/questions/53890

A characterization by the superlevel geometry of parallel sections of exponential tilts of the input density. The measure on the orthogonal complement is its intrinsic Lebesgue measure.
-/

open MeasureTheory Set
noncomputable section
namespace OMA.S_mo_53890

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def normalSpace {n : ℕ} (w : Space n) : Submodule ℝ (Space n) :=
  (ℝ ∙ w)ᗮ

def profile {n : ℕ} (f : Space n → ℝ) (w : Space n) (t : ℝ) : ℝ :=
  ∫ y : normalSpace w, f (t • w + (y : Space n))

def positiveSet (g : ℝ → ℝ) : Set ℝ := {t | 0 < g t}

def logConcave (g : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (positiveSet g) (fun t => Real.log (g t))

theorem main : ∀ (n : ℕ) (f : Space n → ℝ),
    (∀ x, 0 ≤ f x) →
    (∀ (w : Space n), ‖w‖ = 1 → ∀ t : ℝ,
      Integrable (fun y : normalSpace w => f (t • w + (y : Space n)))) →
    ((∀ w : Space n, ‖w‖ = 1 → logConcave (profile f w)) ↔
      ∀ (w : Space n), ‖w‖ = 1 → ∀ a b : ℝ,
        Convex ℝ {t : ℝ | 1 ≤ profile (fun x => Real.exp (a * inner ℝ w x + b) * f x) w t}) := by
  sorry

end OMA.S_mo_53890
