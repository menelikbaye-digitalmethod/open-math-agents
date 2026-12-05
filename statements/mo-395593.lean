import Mathlib

/-!
# Belyi functions with a prescribed rational value

Source: https://mathoverflow.net/questions/395593
Credit: @liquidk

The three marked points on the projective line are zero, one, and infinity.
The source and target points outside this set have finite rational coordinates.
We use Mathlib's rational functions with their reduced numerator and denominator.
-/

namespace OMA.S_mo_395593

/-- The image of a finite complex point is infinity, zero, or one. -/
def hasMarkedImage (f : RatFunc ℚ) (z : ℂ) : Prop :=
  Polynomial.aeval z f.denom = 0 ∨ Polynomial.aeval z f.num = 0 ∨
    Polynomial.aeval z f.num = Polynomial.aeval z f.denom

/-- Unequal degrees give zero or infinity at infinity. At equal degrees the
value is the ratio of leading coefficients, which is one exactly when they agree. -/
def infinityHasMarkedImage (f : RatFunc ℚ) : Prop :=
  f.num.degree ≠ f.denom.degree ∨ f.num.leadingCoeff = f.denom.leadingCoeff

/-- A nonconstant rational map carrying the marked set into itself and having
all critical values in that set. At a finite nonpole the derivative vanishes
exactly where the numerator of the quotient rule vanishes. Every pole maps to
infinity, and the image of infinity is included explicitly. -/
def isMarkedBelyi (f : RatFunc ℚ) : Prop :=
  (∀ c : ℚ, f ≠ RatFunc.C c) ∧
    hasMarkedImage f 0 ∧ hasMarkedImage f 1 ∧ infinityHasMarkedImage f ∧
    ∀ z : ℂ, Polynomial.aeval z (f.num.derivative * f.denom - f.num * f.denom.derivative) = 0 →
      hasMarkedImage f z

theorem main :
    ∀ a b : ℚ, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 →
      ∃ f : RatFunc ℚ, isMarkedBelyi f ∧ f.denom.eval a ≠ 0 ∧
        f.num.eval a = b * f.denom.eval a := by
  sorry

end OMA.S_mo_395593
