import Mathlib

/-! # Geometrization/sheafification of elementary formulas
https://mathoverflow.net/questions/361093

A geometric realization of the gcd: intersect the two power-map fibers over the identity in the complex multiplicative torus.
-/
namespace OMA.S_mo_361093

theorem main : ∀ m n : ℕ, 0 < m → 0 < n →
    Nat.card {z : ℂˣ // z ^ m = 1 ∧ z ^ n = 1} = Nat.gcd m n := by sorry

end OMA.S_mo_361093
