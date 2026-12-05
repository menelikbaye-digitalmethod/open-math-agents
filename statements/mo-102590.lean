import Mathlib
/-! # Does a certain Theorem on Boltzmann Distributions exist?
https://mathoverflow.net/questions/102590 -/
namespace OMA.S_mo_102590
open Filter Topology
noncomputable def part (c : ℕ → ℕ → ℝ) (n : ℕ) (z : ℝ) := ∑ j : Fin (n+1), c n (j.val+1) * z^(j.val+1)
theorem main : ∀ (c : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (L R : ℝ → ℝ) (z : ℝ) (U : Set ℝ), 0 < z → IsCompact U → U ∈ 𝓝 z → (∀ n j, 0 ≤ c n j) → (∀ n x, 0 < x → 0 < part c n x) → (∀ n, 0 < a n) → Tendsto a atTop atTop → AnalyticOnNhd ℝ L U → AnalyticOnNhd ℝ R U → TendstoUniformlyOn (fun n x => Real.log (part c n x) - a n * L x - R x) 0 atTop U → let G := fun s => L (z * Real.exp s); ∀ t : ℝ, Tendsto (fun n => ∑ j : Fin (n+1), c n (j.val+1)*z^(j.val+1)/part c n z * Real.exp (t * (((j.val+1 : ℕ) : ℝ)/Real.sqrt (a n) - Real.sqrt (a n)*deriv G 0))) atTop (𝓝 (Real.exp (deriv (deriv G) 0 * t^2 / 2))) := by sorry
end OMA.S_mo_102590
