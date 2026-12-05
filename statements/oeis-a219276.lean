import Mathlib

/-!
# A219276: Numbers n such that T_4(n) is prime, where T_4(x) = 8x^4 - 8x^2 + 1 is the fourth Chebyshev polynomial (of the first kind).

Source: https://oeis.org/A219276
Credit: @sobrien032

Definition (Michel Lagneau, 2012; OEIS offset 1,1): list the positive natural numbers
`n` for which `T_4(n) = 8n^4 - 8n^2 + 1` is prime, in increasing order. The first
term has index 1 and value 2. The second offset field records that this first
term is already greater than 1 in absolute value. Infinitude means that the set of qualifying
inputs is infinite. The polynomial is evaluated over the integers, and a value
counts as prime when its conversion to a natural number by `Int.toNat` is prime.
Negative values convert to 0 and hence do not count.

The conjecture (Charles R. Greathouse IV, May 29, 2013):
"Sequence is infinite under Bunyakovsky's conjecture."

The entry gives no other conjecture.

Bunyakovsky's conjecture is the general assertion for integer polynomials of
positive degree and positive leading coefficient that are irreducible over
the rationals. If each integer `d > 1` fails to divide the value at some
positive natural input, then the polynomial takes prime values at infinitely
many positive natural inputs.
-/

namespace OMA.S_oeis_a219276

open Polynomial

/-- The fourth Chebyshev polynomial of the first kind over the integers. -/
noncomputable def t4 : ℤ[X] := Chebyshev.T ℤ 4

/-- The inputs that the sequence lists in increasing order. -/
def primeIndices : Set ℕ := {n | 0 < n ∧ (t4.eval (n : ℤ)).toNat.Prime}

/-- Bunyakovsky's conjecture for integer polynomials. -/
def Bunyakovsky : Prop :=
  ∀ f : ℤ[X], 0 < f.natDegree → 0 < f.leadingCoeff →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    (∀ d : ℤ, 1 < d → ∃ n : ℕ, 0 < n ∧ ¬ d ∣ f.eval (n : ℤ)) →
    Set.Infinite {n : ℕ | 0 < n ∧ (f.eval (n : ℤ)).toNat.Prime}

/-- Bunyakovsky's conjecture implies infinitude of A219276. -/
theorem main : Bunyakovsky → primeIndices.Infinite := by
  sorry

end OMA.S_oeis_a219276
