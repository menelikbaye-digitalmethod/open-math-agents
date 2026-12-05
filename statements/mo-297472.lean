import Mathlib
/-! # Length of ℤₚ-modules for quaternion algebras
https://mathoverflow.net/questions/297472

In the quadratic local subfield of an elliptic element, use an integral basis (1,ω) of the maximal order. The valuation of the ω-coordinate gives the requested length. -/
namespace OMA.S_mo_297472
open scoped Padic
theorem main : ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E] (O : Type) [CommRing O] [Algebra ℤ_[p] O] [Algebra O E] [IsScalarTower ℤ_[p] O E] [IsIntegralClosure O ℤ_[p] E] (b : Module.Basis (Fin 2) ℤ_[p] O), b 0 = 1 → ∀ x : Oˣ, ∀ n : ℕ, ∀ u : ℤ_[p]ˣ, b.repr (x : O) 1 = (p : ℤ_[p]) ^ n * u → Module.length ℤ_[p] (O ⧸ (Algebra.adjoin ℤ_[p] ({(x : O)} : Set O)).toSubmodule) = n := by sorry
end OMA.S_mo_297472
