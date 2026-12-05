import Mathlib

/-!
# OEIS A281312: numbers n such that sigma(4*(n-1)) is prime

Source: https://oeis.org/A281312
Credit: Sudharsan Rajendiran

A281312 lists the numbers `n` such that `sigma(4*(n-1))` is prime (offset 1; data 2, 5, 17, 1025,
16385, 65537, 268435457, ...). The entry states three conjectures: the terms after 268435457 are
288230376151711745, 77371252455336267181195265, 20282409603651670423947251286017,
21267647932558653966460912964485513217 (i.e. these are `a(8), ..., a(11)`); the prime terms are
2, 5, 17, 65537; the corresponding primes `sigma(4*(n-1))` are Mersenne primes greater than 3.
(Charles R Greathouse IV remarks that every term has the form `2^m + 1`.)

Conventions: `sigma` is `ArithmeticFunction.sigma 1`; note `sigma 0 = 0` is not prime, so
`n = 1` is not a term, as in the entry. `S` is the set of terms and `a(k) = Nat.nth S (k - 1)`
(offset 1, `Nat.nth` is 0-indexed). A Mersenne prime is a prime of the form `2^q - 1`.
-/

namespace OMA.S_oeis_a281312

open ArithmeticFunction

/-- The set of terms of A281312. -/
def S : Set ℕ := {n : ℕ | (sigma 1 (4 * (n - 1))).Prime}

theorem main :
    (Nat.nth (· ∈ S) 7 = 288230376151711745 ∧
      Nat.nth (· ∈ S) 8 = 77371252455336267181195265 ∧
      Nat.nth (· ∈ S) 9 = 20282409603651670423947251286017 ∧
      Nat.nth (· ∈ S) 10 = 21267647932558653966460912964485513217) ∧
    {n : ℕ | n ∈ S ∧ n.Prime} = ({2, 5, 17, 65537} : Set ℕ) ∧
    ∀ n ∈ S, 3 < sigma 1 (4 * (n - 1)) ∧ ∃ q : ℕ, sigma 1 (4 * (n - 1)) = 2 ^ q - 1 := by
  sorry

end OMA.S_oeis_a281312
