import Mathlib

namespace OMA.S_mo_291619

open scoped Matrix.Norms.Elementwise

/-- The largest p-adic norm of a k-rowed minor. For an invertible matrix it is
p to the negative sum of the first k Smith exponents. -/
noncomputable def minorNorm {p d : ℕ} [Fact p.Prime] (k : ℕ)
    (A : Matrix (Fin d) (Fin d) ℤ_[p]) : ℝ :=
  ‖(Matrix.of fun (s t : Set.powersetCard (Fin d) k) =>
    (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
      (Set.powersetCard.ofFinEmbEquiv.symm t)).det)‖

/-- A finite table and a rational multiplier for each minor size encode
the determinantal divisors of every power. Each rational takes two integers
to specify. Beyond N, advancing T steps multiplies the norm by ratio. -/
theorem main : ∀ (p d : ℕ) [Fact p.Prime] (A : Matrix (Fin d) (Fin d) ℤ_[p]),
    A.det ≠ 0 → ∀ k ≤ d, ∃ (N T : ℕ) (initial : Fin (N + T) → ℚ) (ratio : ℚ),
      0 < T ∧ (∀ i : Fin (N + T), minorNorm k (A ^ (i : ℕ)) = (initial i : ℝ)) ∧
      ∀ n ≥ N, minorNorm k (A ^ (n + T)) = (ratio : ℝ) * minorNorm k (A ^ n) := by
  sorry

end OMA.S_mo_291619
