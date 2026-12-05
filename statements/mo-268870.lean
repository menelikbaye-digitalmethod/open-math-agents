import Mathlib
/-! # Hankel transform
https://mathoverflow.net/questions/268870

A convergent finite-sum expression in terms of the standard Bessel kernel, with an explicit error bound. -/
namespace OMA.S_mo_268870
noncomputable def J (x : ℝ) := (∫ t in (0:ℝ)..Real.pi, Real.cos (x * Real.sin t)) / Real.pi
noncomputable def w (b x : ℝ) := Real.sqrt (x^2+b^2)
noncomputable def Q (a b s : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, J (s*(i*(a/n))) * (w b ((i+1:ℕ)*(a/n)) - w b (i*(a/n)))
/-- With the Heaviside cutoff the defining integral is supported on [0,a]. -/
theorem main : ∀ (a b s : ℝ), 0 < a → 0 < b → ∀ n : ℕ, 0 < n →
 |(∫ r in 0..a, J (s*r) * (r / w b r)) - Q a b s n| ≤ |s| * (a/n) * (w b a - b) := by sorry
end OMA.S_mo_268870
