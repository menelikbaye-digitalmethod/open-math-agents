import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_300569

/-- The continuous value at the central mesh point is N + 1. The remaining
mesh points lie in (-π, π), where the usual quotient is defined. -/
noncomputable def fejer (N : ℕ) (t : ℝ) : ℝ := by
  classical
  exact if t = 0 then (N : ℝ) + 1 else
    Real.sin (((N : ℝ) + 1) * t / 2) ^ 2 /
      (((N : ℝ) + 1) * Real.sin (t / 2) ^ 2)

noncomputable def remainder (N n : ℕ) : ℝ := by
  classical
  let bound := Real.pi * (n : ℝ)
  let indices := (Finset.Icc (-⌈bound⌉) ⌈bound⌉).filter
    (fun j : ℤ => -bound < (j : ℝ) ∧ (j : ℝ) < bound)
  exact 2 * Real.pi - (∑ j ∈ indices, fejer N ((j : ℝ) / (n : ℝ))) / (n : ℝ)

/-- MathOverflow 300569. Does the uniform Riemann sum error have a
first-order asymptotic when the inverse mesh size grows like K N²? -/
theorem main :
    ∀ K : ℝ, 0 < K → ∃ c : ℝ, ∀ n : ℕ → ℕ,
      Tendsto (fun N : ℕ => (n N : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 K) →
      Tendsto (fun N : ℕ => (N : ℝ) * remainder N (n N)) atTop (𝓝 c) := by
  sorry

end OMA.S_mo_300569
