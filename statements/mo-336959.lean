import Mathlib

/-!
Source: https://mathoverflow.net/questions/336959
Credit: @futurum-dev

What is the limit of the sum from 2 to n of (-1)^(log log x), interpreted in the
question as exp(i π log log x)? The proposed scale is -log n. The limit does
not exist: as observed in a comment, the sum is n exp(i π log log n) + o(n).
-/

namespace OMA.S_mo_336959

open Filter
open scoped Topology

noncomputable def phase (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi * Real.log (Real.log n) : ℝ) : ℂ))

noncomputable def partialSum (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 2 n, phase k

theorem main :
    (¬ ∃ z : ℂ, Tendsto partialSum atTop (𝓝 z)) ∧
    Tendsto (fun n : ℕ => partialSum n / (n : ℂ) - phase n) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_336959
