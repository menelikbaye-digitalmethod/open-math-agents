import Mathlib

/-!
# OEIS A261862: Even orders of 2 modulo minimal trinomial divisibility indices

Sources: https://oeis.org/A261862 and https://oeis.org/A261524

Jianing Song's conjecture concerns the positive even values of the multiplicative
order of 2 modulo a term of A261862. The proposed exclusions are 12 and twice
each Mersenne prime exponent.
-/

namespace OMA.S_oeis_a261862

/-- The odd indices in A261524 are those with a nonconstant common divisor
of the two polynomials over the field with two elements. -/
def HasCommonFactor (n : ℕ) : Prop :=
  Odd n ∧ ∃ f : Polynomial (ZMod 2), 0 < f.natDegree ∧
    f ∣ 1 + Polynomial.X ^ n ∧ f ∣ 1 + (1 + Polynomial.X) ^ n

/-- A261862 consists of the divisibility-minimal terms of A261524. -/
def IsTerm (n : ℕ) : Prop :=
  HasCommonFactor n ∧
    ∀ m : ℕ, m < n → m ∣ n → ¬ HasCommonFactor m

/-- The least positive exponent with 2^d congruent to 1 modulo n is d. -/
def HasOrder (n d : ℕ) : Prop :=
  IsLeast {e : ℕ | 0 < e ∧ Nat.ModEq n (2 ^ e) 1} d

theorem main : ∀ d : ℕ, 0 < d → Even d →
    ((∃ n : ℕ, IsTerm n ∧ HasOrder n d) ↔
      d ≠ 12 ∧ ∀ p : ℕ, Nat.Prime (2 ^ p - 1) → d ≠ 2 * p) := by
  sorry

end OMA.S_oeis_a261862
