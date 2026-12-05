import Mathlib

/-!
# A205526: Least positive integer y such that Kronecker(y^2 - 4, p(n)) == -1 and (x+2)^(p(n)+1) == 5 -+ 2*y (mod p(n), mod x^2 +- y*x + 1).

Source: https://oeis.org/A205526
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a205526

open Polynomial

noncomputable section

/-- The Kronecker symbol with denominator `2`. -/
def kroneckerAtTwo (a : ℤ) : ℤ :=
  if a % 2 = 0 then 0 else if a % 8 = 1 ∨ a % 8 = 7 then 1 else -1

/-- The Kronecker symbol with an integer numerator and natural denominator. -/
def kroneckerSym (a : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then
    if a = 1 ∨ a = -1 then 1 else 0
  else
    kroneckerAtTwo a ^ n.factorization 2 * jacobiSym a (n / 2 ^ n.factorization 2)

/-- The polynomial `x² - yx + 1` over `ZMod n`. -/
def minusModulus (n y : ℕ) : (ZMod n)[X] :=
  X ^ 2 - C (y : ZMod n) * X + 1

/-- The polynomial `x² + yx + 1` over `ZMod n`. -/
def plusModulus (n y : ℕ) : (ZMod n)[X] :=
  X ^ 2 + C (y : ZMod n) * X + 1

/-- The two simultaneous congruences in the PARI program for A205526. -/
def selfridgeCongruences (n y : ℕ) : Prop :=
  (AdjoinRoot.root (minusModulus n y) + 2) ^ (n + 1) =
      (5 + 2 * (y : AdjoinRoot (minusModulus n y)) : AdjoinRoot (minusModulus n y)) ∧
    (AdjoinRoot.root (plusModulus n y) + 2) ^ (n + 1) =
      (5 - 2 * (y : AdjoinRoot (plusModulus n y)) : AdjoinRoot (plusModulus n y))

/-- Underwood's 4.X Selfridge conjecture: a natural number is prime exactly when
there is a positive `y` satisfying the Kronecker condition and both congruences. -/
theorem main : ∀ n : ℕ, n.Prime ↔ ∃ y : ℕ, 0 < y ∧
    kroneckerSym ((y : ℤ) ^ 2 - 4) n = -1 ∧ selfridgeCongruences n y := by
  sorry

end

end OMA.S_oeis_a205526
