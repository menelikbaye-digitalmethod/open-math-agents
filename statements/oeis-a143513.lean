import Mathlib

/-!
# A143513: the reciprocal sums of the products of 2 and the five Fermat primes

Source: https://oeis.org/A143513
Credit: @ivillar

Status: known result for the sequence as defined (Vladimir Shevelev and T. D. Noe, Dec 01 2010;
stated in the formula section without proof).

A143513 (offset 1): numbers of the form 2^a * 3^b * 5^c * 17^d * 257^e * 65537^f; products of 2
and the Fermat primes; data 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 17, 18, 20, ...

Formula (Vladimir Shevelev and T. D. Noe, Dec 01 2010): Sum_{a(n) is odd} 1/a(n) =
Sum_{a(n) is even} 1/a(n). If there are only five Fermat primes: 3, 5, 17, 257, 65537 (this is
a well-known conjecture), then we have exactly Sum_{n>=1} 1/a(n) = 4294967295/1073741824.

Formalization: the set of terms is defined exactly as in the name, with the five known Fermat
primes listed explicitly; for this set the hypothesis about Fermat primes is not needed, and both
identities are stated for it. The sums are sums over the set of terms (each term occurs once in
the sequence), as real infinite sums `tsum`; the value of the second sum is nonzero, so in
particular that series converges.
-/

namespace OMA.S_oeis_a143513

/-- The terms of A143513. -/
def A143513 : Set ℕ :=
  {m | ∃ a b c d e f : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c * 17 ^ d * 257 ^ e * 65537 ^ f}

/-- The two reciprocal-sum identities stated in A143513. -/
theorem main :
    ((∑' m : {m : ℕ | m ∈ A143513 ∧ Odd m}, (1 : ℝ) / (m : ℕ)) =
        ∑' m : {m : ℕ | m ∈ A143513 ∧ Even m}, (1 : ℝ) / (m : ℕ)) ∧
      (∑' m : A143513, (1 : ℝ) / (m : ℕ)) = 4294967295 / 1073741824 := by
  sorry

end OMA.S_oeis_a143513
