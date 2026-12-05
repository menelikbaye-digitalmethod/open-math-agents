import Mathlib

/-!
# A392319: no palindromic perfect power with prime exponent greater than 3

Source: https://oeis.org/A392319
Credit: @eltociear

A392319 lists the palindromes of the form b^k + 1 or b^k - 1 with b, k > 1, that is, the
predecessors and successors of perfect powers that read the same in both directions.

The source says, in its COMMENTS section:

  This sequence explores the predecessors and successors of perfect powers. Sequence A075786
  gives the perfect powers that are palindromes, where it is conjectured that there are no
  palindromic perfect powers with prime exponent > 3.

The statement below is that conjecture, in its negative form: for every base b > 1 and every
prime exponent k > 3, the power b^k is not a palindrome in base 10. The entry works with
b^k + 1 and b^k - 1, and the conjecture it quotes is about the power b^k itself, so the
statement is written on b^k with the same palindrome that the entry uses on its own terms.

The bound is needed: palindromes among perfect powers do exist with small exponent
(11^2 = 121, 22^2 = 484, 11^3 = 1331, 11^4 = 14641, 1001^2 = 1002001), and the exponent 3
and the composite exponent 4 are the ones the conjecture leaves out. A base that is a power
of 10 is not excluded: 10^k is 1 followed by zeros, which is not a palindrome for k >= 1.

Check that the statement is not trivially false: a search here over every b^k below 10^18
with k prime and 3 < k finds no palindromic power, while the same palindrome test returns
11^2 = 121, 11^4 = 14641 and 22^2 = 484 at the exponents the conjecture excludes.
-/

namespace OMA.S_oeis_a392319

def isPalindrome (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

theorem main :
    ∀ b k : ℕ, 1 < b → Nat.Prime k → 3 < k → ¬ isPalindrome (b ^ k) := by
  sorry

end OMA.S_oeis_a392319
