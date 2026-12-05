import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Divisibility of the positive-factor exponents of the Catalan series
Source: https://oeis.org/A378424 and https://oeis.org/A327937
Credit: @NOELOO6

Thomas Scheuerle defines the exponents by the formal product of
(1+x^k)^a(k) for k starting at one. The coefficient in degree n
stabilizes once all factors through degree n are included. The proposed
divisor is multiplicative, with value p^min(e,p−1) at p^e.
-/

namespace OMA.S_oeis_a378424
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

def partialProduct (a : ℕ → ℕ) : ℕ → ℚ⟦X⟧
  | 0 => 1
  | k+1 => partialProduct a k*(1+X^(k+1))^(a (k+1))

def represents (a : ℕ → ℕ) := ∀ n N : ℕ,n≤N →
    coeff n (partialProduct a N)=(catalan n:ℚ)

def divisor (n : ℕ) := ∏ p∈n.primeFactors,p^min (n.factorization p) (p-1)

theorem main : (∃ a,represents a) ∧
    ∀ a,represents a → ∀ n,0<n → divisor n∣a n := by
  sorry

end
end OMA.S_oeis_a378424
