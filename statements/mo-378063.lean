import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_378063

def LocalCosineEstimate (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ ε ω : ℝ, 0 < ε → 0 < ω →
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∀ x : ℝ,
      ε / n ≤ x → x ≤ ω →
      |f (n, x) - Real.cos (n * x)| ≤ C * |x / n|

def ExponentialTail (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ n : ℕ,
    Tendsto (fun x : ℝ => f (n, x) / (Real.exp (-x) / (n + 1))) atTop (𝓝 1)

-- Source https://mathoverflow.net/questions/378063.
-- The big-O bound is uniform on each window with fixed positive ε and ω.
theorem main :
    ∀ f : ℝ × ℝ → ℝ, Continuous f → LocalCosineEstimate f → ExponentialTail f →
      ∃ C : ℝ, ∀ (n : ℕ) (x : ℝ), 0 < x → |f (n, x)| ≤ C := by sorry

end OMA.S_mo_378063
