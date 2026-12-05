import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A205531: P. Underwood's 4.X Selfridge Conjecture

Source: https://oeis.org/A205531
Credit: @scipher888

Conjecture (P. Underwood, 4.X Selfridge Conjecture): A natural number `p` is prime if and only
if there exists a nonnegative integer `y` such that `Kronecker(y^2 - 4, p) = -1` and
`(x + 2)^(p + 1) ≡ 5 + 2*y (mod p, x^2 - y*x + 1)` and
`(x + 2)^(p + 1) ≡ 5 - 2*y (mod p, x^2 + y*x + 1)`.
-/

namespace OMA.S_oeis_a205531

open Polynomial

/-- The Kronecker symbol `(a / 2)` for `a : ℤ`. -/
def kroneckerTwo (a : ℤ) : ℤ :=
  if a % 2 = 0 then 0
  else if a % 8 = 1 ∨ a % 8 = 7 then 1
  else -1

/-- The Kronecker symbol `(a / n)` for `a : ℤ` and `n : ℕ`. -/
def kronecker (a : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then
    if |a| = 1 then 1 else 0
  else
    let k := n.factorization 2
    kroneckerTwo a ^ k * jacobiSym a (n / 2 ^ k)

/-- `y : ℕ` satisfies the Underwood 4.X Selfridge witness condition for `p : ℕ`. -/
def IsUnderwoodWitness (p y : ℕ) : Prop :=
  kronecker ((y : ℤ) ^ 2 - 4) p = -1 ∧
  (X ^ 2 - C (y : ZMod p) * X + 1 : Polynomial (ZMod p)) ∣
    ((X + C 2) ^ (p + 1) - C (5 + 2 * (y : ZMod p))) ∧
  (X ^ 2 + C (y : ZMod p) * X + 1 : Polynomial (ZMod p)) ∣
    ((X + C 2) ^ (p + 1) - C (5 - 2 * (y : ZMod p)))

theorem main :
    ∀ p : ℕ, Nat.Prime p ↔ ∃ y : ℕ, IsUnderwoodWitness p y := by
  sorry

end OMA.S_oeis_a205531
