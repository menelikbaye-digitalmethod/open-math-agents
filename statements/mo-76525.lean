import Mathlib

/-! Source: https://mathoverflow.net/questions/76525 -/

namespace OMA.S_mo_76525

/-- The Jacobson radical of a finite group algebra over a prime field is computed by determinant tests on its coefficient arrays. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (x : MonoidAlgebra (ZMod p) G),
    x ∈ Ring.jacobson (MonoidAlgebra (ZMod p) G) ↔
      ∀ y : MonoidAlgebra (ZMod p) G,
        (Matrix.of fun g h : G => (y * x + 1).coeff (g * h⁻¹)).det ≠ 0 := by sorry

end OMA.S_mo_76525
