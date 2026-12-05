import Mathlib

namespace OMA.S_oeis_a120362

/-- The incomplete elliptic integral of the second kind, with parameter m. -/
noncomputable def elliptic (m x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, Real.sqrt (1 - m * (Real.sin y)^2)

/-- Ordinary parameter Taylor coefficient of the angle derivative of E. -/
noncomputable def column (s : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv s (fun m => deriv (elliptic m) x) 0 / (s.factorial : ℝ)

/-- The entry at angle exponent 2r+1 and parameter exponent s, with exponential
normalization in the angle and ordinary normalization in the parameter. -/
noncomputable def t (r s : ℕ) : ℝ := iteratedDeriv (2*r) (column s) 0

theorem main :
    (∀ r s : ℕ, t (r+1) (s+1) =
      -(4*((s:ℝ)+1)^2*t r (s+1)) + (4*(s:ℝ)^2-1)*t r s) ∧
    (∀ r s : ℕ, t (r+1) (s+1) = -(4*((s:ℝ)+1)^2*t r (s+1) +
      ∑ j ∈ Finset.range (s+1), (t r j + t (r+1) j))) ∧
    (∀ s : ℕ, t 0 s = if s = 0 then 1 else 0) ∧
    (∀ r : ℕ, t (r+1) 0 = 0) ∧
    (∀ r s : ℕ, r < s → t r s = 0) ∧
    (∀ r s : ℕ, iteratedDeriv (2*r+1) (column s) 0 = 0) ∧
    (∀ r : ℕ, t (r+1) 1 = -((-4:ℝ)^r)) ∧
    (∀ r : ℕ, t (r+1) 2 = ((-16:ℝ)^r-(-4:ℝ)^r)/4) ∧
    (∀ r s : ℕ, ∃ z : ℤ, t r s = z) := by
  sorry

end OMA.S_oeis_a120362
