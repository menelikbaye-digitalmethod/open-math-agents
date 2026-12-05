import Mathlib

/-! # Bezout-type theorem for p-adic analytic plane curves
Source: https://mathoverflow.net/questions/464528

This formalizes a precise negative answer to the proposed max-degree approach:
there is no bound depending only on the maximal total degrees of unit-norm
coefficients. The counterexamples are polynomials, hence everywhere convergent
power series. This does not claim that no bound using other invariants exists.
-/
namespace OMA.S_mo_464528

/-- Largest total degree of a unit coefficient. For integral polynomials having
a unit coefficient, these are precisely the maximal-norm coefficients. -/
def degreeAtUnitNorm (p : ℕ) [Fact p.Prime]
    (F : MvPolynomial (Fin 2) ℤ_[p]) (d : ℕ) : Prop :=
  (∃ m, IsUnit (MvPolynomial.coeff m F) ∧ m.sum (fun _ e => e) = d) ∧
  ∀ m, IsUnit (MvPolynomial.coeff m F) → m.sum (fun _ e => e) ≤ d

/-- No function of the two proposed degrees bounds the number of intersections,
even when the common zero set is finite. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ¬ ∃ B : ℕ → ℕ → ℕ,
      ∀ (F G : MvPolynomial (Fin 2) ℤ_[p]) (d e : ℕ),
        degreeAtUnitNorm p F d → degreeAtUnitNorm p G e →
        ∀ s : Finset (Fin 2 → ℤ_[p]),
          (∀ z : Fin 2 → ℤ_[p], z ∈ s ↔
            MvPolynomial.eval z F = 0 ∧ MvPolynomial.eval z G = 0) →
          s.card ≤ B d e := by sorry

end OMA.S_mo_464528
