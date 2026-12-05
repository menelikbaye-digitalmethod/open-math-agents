import Mathlib

/-!
# Prime divisors of coordinates in a general Pell-type equation

Source: https://mathoverflow.net/questions/507680/ax2-by2-c-and-prime-divisors-of-a-b-x-y
Credit: @romechenko

The bound follows by reducing each prime-divisor restriction to a two-term
unit equation in the real quadratic field. The quantitative input is
Beukers and Schlickewei, Acta Arithmetica 78 (1996), Theorem 1.1.
-/

namespace OMA.S_mo_507680

def positiveSolutions (a b : ℕ) (c : ℤ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧
    (a : ℤ) * (p.1 : ℤ) ^ 2 - (b : ℤ) * (p.2 : ℤ) ^ 2 = c}

def SupportedOnPrimeDivisors (n a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ∣ a

def firstRestricted (a b : ℕ) (c : ℤ) : Set (ℕ × ℕ) :=
  {p ∈ positiveSolutions a b c | SupportedOnPrimeDivisors p.1 a}

def secondRestricted (a b : ℕ) (c : ℤ) : Set (ℕ × ℕ) :=
  {p ∈ positiveSolutions a b c | SupportedOnPrimeDivisors p.2 b}

/-- Each rational prime has at most two places above it in the quadratic field. -/
def unitEquationBound (n : ℕ) : ℕ :=
  2 ^ (8 * (2 + 2 * n.primeFactors.card))

theorem main :
    ∀ (a b : ℕ) (c : ℤ), 0 < a → 0 < b → a.Coprime b → ¬ IsSquare (a * b) →
      (c = 0 → positiveSolutions a b c = ∅) ∧
      (c ≠ 0 →
        (firstRestricted a b c).Finite ∧ (secondRestricted a b c).Finite ∧
        Nat.card (firstRestricted a b c) ≤ unitEquationBound (2 * a * c.natAbs) ∧
        Nat.card (secondRestricted a b c) ≤ unitEquationBound (2 * a * b * c.natAbs) ∧
        Nat.card (↥(firstRestricted a b c ∪ secondRestricted a b c)) ≤
          unitEquationBound (2 * a * c.natAbs) + unitEquationBound (2 * a * b * c.natAbs)) := by
  sorry

end OMA.S_mo_507680
