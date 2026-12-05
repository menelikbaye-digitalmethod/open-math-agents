import Mathlib

/-!
# Lower interval bounds for the abundancy distribution
Source: https://mathoverflow.net/questions/445573
Credit: @RGerhardt-Pressmind.
-/
namespace OMA.S_mo_445573

open Filter Topology
noncomputable def abundancy (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ)⁻¹
noncomputable def countAt (x : ℝ) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 N).filter (fun n => abundancy n ≤ x)).card : ℕ) |> Nat.cast
def HasDistribution (F : ℝ → ℝ) : Prop := ∀ x : ℝ,
  Tendsto (fun N : ℕ => countAt x N / N) atTop (𝓝 (F x))
theorem main : ∀ F : ℝ → ℝ, HasDistribution F → ∀ m : ℕ, 0 < m →
  ∀ h : ℝ, 0 < h → h < abundancy m / m →
  (F (1 + h / abundancy m) - F 1) / m ≤ F (abundancy m + h) - F (abundancy m) := by
  sorry

end OMA.S_mo_445573
