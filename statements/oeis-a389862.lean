import Mathlib

namespace OMA.S_oeis_a389862

def sopfr (n : ℕ) : ℕ := n.primeFactorsList.sum

def cubic {R : Type} [Ring R] (a b c d x : R) : R := a*x^3+b*x^2+c*x+d

/-- Bunyakovsky restricted to cubics. For a cubic over the rationals,
having no rational root is equivalent to irreducibility. -/
def bunyakovskyCubics : Prop :=
  ∀ a b c d : ℤ, 0 < a →
    (∀ x : ℚ, cubic (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) x ≠ 0) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ ((p : ℤ) ∣ cubic a b c d t)) →
    ∀ N : ℕ, ∃ t p : ℕ, N ≤ t ∧ p.Prime ∧ cubic a b c d t = (p : ℤ)

/-- The stated Bunyakovsky implication. The parameter c is the integral
quotient (s³ - sopfr b)/(b+1) guaranteed by the congruence. -/
theorem main :
    bunyakovskyCubics →
    ∀ (b : ℕ) (s c : ℤ), 0 < b →
      (∀ x : ℤ, x^3 ≠ (sopfr b : ℤ)) →
      s^3 - (sopfr b : ℤ) = ((b : ℤ)+1)*c →
      (∀ p : ℕ, p.Prime → ∃ t : ℕ,
        ¬ ((p : ℤ) ∣ cubic (((b : ℤ)+1)^2) (3*s*((b : ℤ)+1)) (3*s^2) c t)) →
      ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧
        ∃ x : ℤ, ((b*p + sopfr (b*p) : ℕ) : ℤ) = x^3 := by
  sorry

end OMA.S_oeis_a389862
