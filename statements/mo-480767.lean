import Mathlib

/-!
# Bounds for an exponential expectation of a Rademacher sum

Source: https://mathoverflow.net/questions/480767

Enumerating sign vectors represents the expectation for independent fair
signs. The bounds depend on the least attainable absolute signed sum.
Their ratio is exactly `2^n`, uniformly over the coefficient vector.
-/

namespace OMA.S_mo_480767

noncomputable def signedSum {n : ℕ} (a : Fin n → ℝ) (s : Fin n → Bool) : ℝ :=
  ∑ i, if s i then a i else -a i

noncomputable def rademacherExpectation {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (∑ s : Fin n → Bool, Real.exp (-|signedSum a s| / 2)) / (2 : ℝ)^n

theorem main : ∀ (n : ℕ) (a : Fin n → ℝ), ∃ s₀ : Fin n → Bool,
    (∀ s, |signedSum a s₀| ≤ |signedSum a s|) ∧
    0 < Real.exp (-|signedSum a s₀| / 2) / (2 : ℝ)^n ∧
    Real.exp (-|signedSum a s₀| / 2) / (2 : ℝ)^n ≤ rademacherExpectation a ∧
    rademacherExpectation a ≤ Real.exp (-|signedSum a s₀| / 2) ∧
    Real.exp (-|signedSum a s₀| / 2) /
      (Real.exp (-|signedSum a s₀| / 2) / (2 : ℝ)^n) = (2 : ℝ)^n := by
  sorry

end OMA.S_mo_480767
