import Mathlib
/-! # Inequalities in paper by Jean Bourgain
https://mathoverflow.net/questions/140095

Use real representatives of the circle parameters and symmetric Fourier partial sums.
-/
namespace OMA.S_mo_140095
open Filter
noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
noncomputable def avg (R : ℕ) (x : ℝ) : ℂ := (∑ j ∈ Finset.range R, phase x ^ (j+1)) / R
noncomputable def d (x : ℝ) := |x - (round x : ℝ)|
noncomputable def band (N : ℕ) : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).erase 0
noncomputable def term (φ : ℤ → ℂ) (R : ℕ) (ω θ : ℝ) (k : ℤ) := φ k * avg R (k*ω) * phase (k*θ)
theorem main : ∀ (φ : ℤ → ℂ) (A : ℝ), 0 ≤ A → (∀ k : ℤ, k ≠ 0 → ‖φ k‖ ≤ A / |(k : ℝ)|) → ∃ C : ℝ, 0 ≤ C ∧ ∀ (R K : ℕ), 0 < R → R < K → ∀ (ω θ : ℝ) (s t : ℂ), Tendsto (fun N => ∑ k ∈ band N, term φ R ω θ k) atTop (nhds s) → Tendsto (fun N => ∑ k ∈ band N \ band K, term φ R ω θ k) atTop (nhds t) → ‖s‖ ≤ C * (∑ k ∈ band K, 1 / |(k : ℝ)| / (R * d (k*ω) + 1)) + ‖t‖ := by sorry
end OMA.S_mo_140095
