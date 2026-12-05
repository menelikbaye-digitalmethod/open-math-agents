import Mathlib

/-! # Notion of infinite distance in information geometry
https://mathoverflow.net/questions/491126

Angular coordinates for the binary probability simplex. A finite Fisher-length
path from an interior distribution to a boundary distribution bounds their
distance in the metric completion, even though the forward KL is infinite.
-/
namespace OMA.S_mo_491126
open scoped ENNReal
noncomputable section

def prob (t : ℝ) := Real.sin t ^ 2

def speed (t : ℝ) := Real.sqrt ((deriv prob t)^2 / prob t +
  (deriv (fun s => 1 - prob s) t)^2 / (1 - prob t))

def kl (p q : ℝ) : ℝ≥0∞ :=
  if (0 < p ∧ q = 0) ∨ (p < 1 ∧ q = 1) then ∞ else
    ENNReal.ofReal (p * Real.log (p/q) + (1-p) * Real.log ((1-p)/(1-q)))

theorem main : ∃ a : ℝ, 0 < a ∧ a < Real.pi/2 ∧ 0 < prob a ∧ prob a < 1 ∧
    (∀ t ∈ Set.Ioo 0 a, speed t = 2) ∧ IntervalIntegrable speed MeasureTheory.volume 0 a ∧
    kl (prob a) (prob 0) = ∞ := by sorry
end
end OMA.S_mo_491126
