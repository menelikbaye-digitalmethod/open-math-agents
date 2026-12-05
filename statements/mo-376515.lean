import Mathlib
/-! # A two-exponent zeta series with concurrent derivative shifts
https://mathoverflow.net/questions/376515 -/
namespace OMA.S_mo_376515
noncomputable def term (s t p : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ)+1)^(-s) * ((n : ℝ)+2)^(-t) * Real.exp (p * (((n : ℝ)+1)⁻¹ * ((n : ℝ)+2)⁻¹))
noncomputable def Z (s t p : ℝ) : ℝ := ∑' n, term s t p n
theorem main : ∀ s t p : ℝ, 1 < s → 0 < t → p < 0 →
    Summable (term s t p) ∧ HasDerivAt (Z s t) (Z (s+1) (t+1) p) p := by sorry
end OMA.S_mo_376515
