import Mathlib

/-!
# Fixed gaps obstruct a smooth log-linear histogram under prime-pair predictions
Source: https://mathoverflow.net/questions/217526
Credit: @RGerhardt-Pressmind.
-/
namespace OMA.S_mo_217526

open Filter Topology
noncomputable def cnt (h : ℕ) (test : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc X (2*X)).filter (fun p =>
    p+h ≤ 2*X ∧ p.Prime ∧ (p+h).Prime ∧ test p)).card : ℕ) |> Nat.cast
noncomputable def pairs (h X : ℕ) := cnt h (fun _ => True) X
noncomputable def gaps (h X : ℕ) :=
  cnt h (fun p => ∀ j : ℕ, 0 < j → j < h → ¬(p+j).Prime) X
noncomputable def scale (X : ℕ) : ℝ := X / (Real.log X)^2
theorem main : ∀ A : ℝ, 0 < A →
  Tendsto (fun X => pairs 2 X / scale X) atTop (𝓝 A) →
  Tendsto (fun X => pairs 6 X / scale X) atTop (𝓝 (2*A)) →
  Tendsto (fun X => gaps 6 X / gaps 2 X) atTop (𝓝 2) := by
  sorry

end OMA.S_mo_217526
