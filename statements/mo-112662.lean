import Mathlib

/-!
# Forbidden polynomial identities in two variables

Source: https://mathoverflow.net/questions/112662
Credit: @coulterj

Joro asks whether three configurations are impossible and asks for an
unconditional proof. All degrees are total degrees. We write the degree gaps
additively. Relative primality means having no common nonunit divisor in
ℤ[x,y]. Since a+b=c, relative primality of a and b gives it for each pair.

The quartic factor is in the same integer polynomial ring. For nonzero k,
the smooth model of v²=u⁴+k has two rational points at infinity. By the
Mordell–Weil theorem its rank over ℚ is positive exactly when its affine
rational points form an infinite set.
-/

namespace OMA.S_mo_112662

abbrev Poly := MvPolynomial (Fin 2) ℤ

/-- The product of the distinct irreducible factors, up to a unit. -/
noncomputable def rad (p : Poly) : Poly :=
  letI : StrongNormalizationMonoid Poly := UniqueFactorizationMonoid.strongNormalizationMonoid
  UniqueFactorizationMonoid.radical p

def positiveRankQuartic (k : ℤ) : Prop :=
  k ≠ 0 ∧ {p : ℚ × ℚ | p.1 ^ 4 + (k : ℚ) = p.2 ^ 2}.Infinite

theorem main : ∀ a b c : Poly, a * b * c ≠ 0 → IsRelPrime a b → a + b = c →
    let x : Poly := MvPolynomial.X 0
    let y : Poly := MvPolynomial.X 1
    let product := a * b * c
    let radical := rad product
    let conic := x ^ 2 - y ^ 2 - 1
    (x * y ∣ radical → radical.totalDegree ≠ c.totalDegree + 1) ∧
    (x * y * conic ∣ radical → ¬ conic ∣ c → radical.totalDegree ≠ c.totalDegree + 2) ∧
    (∀ k : ℤ, positiveRankQuartic k → x ^ 4 + MvPolynomial.C k * y ^ 4 ∣ product →
      radical.totalDegree ≠ c.totalDegree + 1) := by
  sorry

end OMA.S_mo_112662
