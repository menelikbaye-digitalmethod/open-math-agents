import Mathlib

/-! On Ford's distribution of integers with a divisor in a given interval.
https://mathoverflow.net/questions/398000
Obstruction to extending the uniform comparison to unrestricted short windows. -/
namespace OMA.S_mo_398000

noncomputable def H (x y z : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter (fun n => ∃ d : ℕ, d ∣ n ∧ y < d ∧ d ≤ z)).card

theorem main : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x y z Δ : ℕ,
    N ≤ y → 2 ≤ y → y < z → z ^ 2 ≤ x → N ≤ Δ → 0 < Δ → Δ ≤ x →
    c * (Δ : ℝ) / (x : ℝ) * (H x y z : ℝ) ≤
      (H x y z : ℝ) - (H (x - Δ) y z : ℝ) := by sorry
end OMA.S_mo_398000
