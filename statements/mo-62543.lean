import Mathlib
/-! # Hypocycloids and ideals
Source: https://mathoverflow.net/questions/62543

The three-cusped hypocycloid (deltoid) gives a concrete example of a plane
curve recovered from a polynomial in its vanishing ideal. The coordinates
below are those of 2u + u⁻² for u = a + bi on the unit circle.
-/
namespace OMA.S_mo_62543
noncomputable section
abbrev R := MvPolynomial (Fin 2) ℝ
def deltoid : Set (Fin 2 → ℝ) := {p | ∃ a b : ℝ, a^2 + b^2 = 1 ∧ p 0 = 2*a + 2*a^2 - 1 ∧ p 1 = 2*b - 2*a*b}
def vanishingIdeal : Ideal R := ⨅ p : deltoid, RingHom.ker (MvPolynomial.eval p.val)
def quartic : R := (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)^2 + 18*(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) - 8*(MvPolynomial.X 0 ^ 3 - 3*MvPolynomial.X 0*MvPolynomial.X 1 ^ 2) - 27
theorem main :
    (∀ f : R, f ∈ vanishingIdeal ↔ ∀ p ∈ deltoid, MvPolynomial.eval p f = 0) ∧
    (∀ p, p ∈ deltoid ↔ MvPolynomial.eval p quartic = 0) ∧
    quartic ∈ vanishingIdeal ∧ quartic ≠ 0 ∧ vanishingIdeal ≠ ⊤ := by sorry
end
end OMA.S_mo_62543
