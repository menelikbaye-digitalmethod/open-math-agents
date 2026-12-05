import Mathlib

/-!
# A doubling equation for y² = x³ + B

Source: https://mathoverflow.net/questions/461736

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For a point with y ≠ 0 on y²=x³+B, the doubling-formula condition that the
new x-coordinate equals x is equivalent to 3x(x³+4B)=0. This is an algebraic
part of the stated m=3 case; no elliptic-curve group law or reduction map is
formalized.
-/
namespace OMA.S_mo_461736

theorem main : ∀ {K : Type*} [Field K] [CharZero K] (x y B : K) (hy : y ≠ 0) (hcurve : y^2 = x^3+B),
    (3*x^2/(2*y))^2 = 3*x ↔ 3*x*(x^3+4*B) = 0 := by
  sorry
end OMA.S_mo_461736
