import Mathlib

namespace OMA.S_mo_405725

/-- The sum at any completion of the cyclotomic field over p. -/
theorem main : ∀ (p q : ℕ) [Fact p.Prime], q.Prime → p ≠ q →
    ∀ (K : Type) [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
      [NormedAlgebra ℚ_[p] K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
      [IsCyclotomicExtension {p * q} ℚ_[p] K] (ζ : K), ζ ^ p = 1 →
      ∃ x : ℤ_[p], (x : ℚ_[p]) = (p : ℚ_[p]) / q ∧
        HasSum (fun k : ℕ => Ring.choose x k • (ζ - 1)^k) (1 : K) := by
  sorry

end OMA.S_mo_405725
