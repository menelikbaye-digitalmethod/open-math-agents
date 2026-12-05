import Mathlib

/-!
# A143512: sum of the reciprocals of the numbers 3^a * 5^b * 17^c * 257^d * 65537^e

Source: https://oeis.org/A143512
Credit: @kristianstoyl

NAME: Numbers of the form 3^a * 5^b * 17^c * 257^d * 65537^e; products of Fermat primes.
Offset 1. Data: 1, 3, 5, 9, 15, 17, 25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 255, 257, ...

The statement formalized here, from the comments of the entry (Vladimir Shevelev and T. D. Noe,
Dec 01 2010):

  "If the well-known conjecture that there are only five prime Fermat numbers
  F_k = 2^(2^k) + 1, k=0,1,2,3,4, is true, then we have exactly
  Sum_{n>=1} 1/a(n) = Product_{k=0..4} F_k/(F_k-1) = 4294967295/2147483648 =
  1.9999999995343387126922607421875."

Formalization notes.
* a(n) runs over the numbers of the NAME, i.e. the positive integers of the form
  3^a * 5^b * 17^c * 257^d * 65537^e with a, b, c, d, e >= 0 (`IsTerm`). For this set the displayed
  equality does not depend on the conjecture about Fermat primes (the hypothesis in the comment
  concerns the second description in the NAME, "products of Fermat primes", which coincides with
  the first exactly when there are only five Fermat primes). The equality is stated for the set
  given by the explicit form.
* Sum_{n>=1} 1/a(n) is the sum of 1/m over all terms m of the sequence; since the sequence lists
  each such m once, it is written as the (unconditional) sum over the subtype of terms, and the
  statement `HasSum` asserts both convergence and the value 4294967295/2147483648
  (= (3/2)*(5/4)*(17/16)*(257/256)*(65537/65536)).

Data check: the numbers m <= 257 satisfying `IsTerm` (exponents searched up to 6) are exactly the
20 DATA terms listed above.
-/

namespace OMA.S_oeis_a143512

/-- The terms of A143512: numbers of the form `3^a * 5^b * 17^c * 257^d * 65537^e`. -/
def IsTerm (m : ℕ) : Prop := ∃ a b c d e : ℕ, m = 3 ^ a * 5 ^ b * 17 ^ c * 257 ^ d * 65537 ^ e

/-- The sum of the reciprocals of the terms of A143512 is `4294967295/2147483648`. -/
theorem main :
    HasSum (fun m : {m : ℕ // IsTerm m} => 1 / ((m : ℕ) : ℝ)) (4294967295 / 2147483648) := by
  sorry

end OMA.S_oeis_a143512
