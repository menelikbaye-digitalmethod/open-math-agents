import Mathlib

/-! Original question: https://mathoverflow.net/questions/240153 -/
namespace OMA.S_mo_240153

open Polynomial
/-- The noncommutative Weyl-algebra action (x d/dx - a) on polynomials. -/
noncomputable def euler {K : Type*} [Field K] (a : ℕ) (p : Polynomial K) : Polynomial K :=
  X * p.derivative - C (a : K) * p

theorem main : ∀ (K : Type) [Field K] [CharZero K] (a : ℕ) (p : Polynomial K),
  (∃ h : Polynomial K, euler a h = p) ↔ p.coeff a = 0 := by
  sorry

end OMA.S_mo_240153
