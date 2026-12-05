import Mathlib
/-! # Inhomogeneous approximation mod p
Source: https://mathoverflow.net/questions/252973

A polynomial gcd test for the existence of an approximant. -/
namespace OMA.S_mo_252973
open Polynomial Finset
noncomputable def constraintPoly {p : ℕ} (x y : ZMod p) (d : ℝ) : (ZMod p)[X] :=
  ∏ e ∈ Finset.Icc (-⌊d * p⌋) ⌊d * p⌋, (C x * X - C (y + (e : ZMod p)))
theorem main : ∀ (p n : ℕ) [Fact p.Prime], 0 < n → ∀ (x y : Fin n → ZMod p), Function.Injective x → ∀ d : ℝ, 0 < d → d < 1 →
  ((∃ r : ZMod p, ∀ i, ∃ e : ℤ, |(e : ℝ)| ≤ d * p ∧ r * x i = y i + (e : ZMod p)) ↔
  ¬ IsCoprime (Finset.univ.gcd (fun i => constraintPoly (x i) (y i) d)) (∏ a : ZMod p, (X - C a))) := by sorry
end OMA.S_mo_252973
