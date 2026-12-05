import Mathlib
/-! # Galton Watson tree with various kinds of offspring
https://mathoverflow.net/questions/312101
-/
namespace OMA.S_mo_312101
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
abbrev Pop := ℕ × ℕ
def rate (a b : ℝ≥0) (x : Pop) : ℝ := x.1 * (a : ℝ) + x.2 * (b : ℝ)
def mass (r : ℝ) (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-r) * (r^k / k.factorial))
def iter (a b c d : ℝ≥0) : ℕ → ℝ × ℝ
| 0 => (0,0)
| n+1 => (Real.exp ((a : ℝ) * ((iter a b c d n).1 - 1) + b * ((iter a b c d n).2 - 1)), Real.exp ((c : ℝ) * ((iter a b c d n).1 - 1) + d * ((iter a b c d n).2 - 1)))
-- First-step branching law: independent Poisson counts aggregate by adding their rates.
-- Height is counted in occupied levels, including the initial level.
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (a b c d : ℝ≥0) (Z : Pop → ℕ → Ω → Pop), (∀ x : Pop, Z x 0 = fun _ => x) → (∀ x : Pop, ∀ n : ℕ, MeasurableSet {w | Z x n w = (0,0)}) → (∀ x : Pop, ∀ n : ℕ, ∀ z : Pop, μ {w | Z x (n+1) w = z} = ∑' y : Pop, (mass (rate a c x) y.1 * mass (rate b d x) y.2) * μ {w | Z y n w = z}) → ∀ x : Pop, (∫⁻ w, ∑' n : ℕ, {v | Z x n v ≠ (0,0)}.indicator (1 : Ω → ℝ≥0∞) w ∂μ) = ∑' n : ℕ, (1 - ENNReal.ofReal ((iter a b c d n).1 ^ x.1 * (iter a b c d n).2 ^ x.2)) := by sorry
end
end OMA.S_mo_312101
