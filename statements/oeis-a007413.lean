import Mathlib

/-!
# A007413: A squarefree (or Thue-Morse) ternary sequence: closed under 1->123, 2->13, 3->2. Start with 1.

Source: https://oeis.org/A007413

The conjecture formalized here (Vladimir Shevelev, May 31 2009, comment in A007413):
* Conjecture. The sequence is formed by the numbers of 1's between every pair of consecutive 2's
  in A076826.

A076826 (offset 0): a(n) = 2*(Sum_{k=0..n} A010060(k)) - n, where A010060 is a Thue-Morse sequence.
A010060 (offset 0) is the Thue-Morse sequence; its term n is the parity of the number of 1's in the
binary expansion of n (formula section of A010060: a(n) = A000120(n) mod 2).

The underlying fact is classical: the gaps between consecutive 1's of the Thue-Morse word form the
ternary Thue-Morse (vtm) word, the fixed point of 1->123, 2->13, 3->2 (see J.-P. Allouche and
J. Shallit, Automatic Sequences, Cambridge University Press, 2003, and the references in the entry).

Conventions:
* sigma is the morphism 1 -> 123, 2 -> 13, 3 -> 2 on finite words (lists of natural numbers); the
  words sigma^k(1) start with one another and their lengths 1, 3, 6, 12, ... exceed k, so the
  fixed point starting with 1 has its n-th letter (n >= 1, offset 1) at position n - 1 of
  sigma^n(1). `a n` is that letter.
* `tm n` is A010060(n), `b n` is A076826(n) (an integer).
* The k-th 2 of A076826 (k = 1, 2, ...) is at the index Nat.nth (fun m => b m = 2) (k - 1). The
  "numbers of 1's between every pair of consecutive 2's" are, for the n-th and (n+1)-th 2's, the
  number of indices m strictly between them with b m = 1. The conjecture says that this number is
  a(n) for every n >= 1.

Numerical check: Python copies of the definitions give a(1..30) = 1, 2, 3, 1, 3, 2, 1, 2, 3, 2, 1, 3,
1, 2, 3, 1, 3, 2, 1, 3, 1, 2, 3, 2, 1, 2, 3, 1, 3, 2 (the DATA of the entry), and the counts of 1's
between consecutive 2's of A076826 agree with them for n <= 2000.
-/

namespace OMA.S_oeis_a007413

/-- The morphism 1 -> 123, 2 -> 13, 3 -> 2. -/
def sigmaLetter : ℕ → List ℕ
  | 1 => [1, 2, 3]
  | 2 => [1, 3]
  | 3 => [2]
  | _ => []

/-- The morphism applied to a finite word. -/
def sigma (w : List ℕ) : List ℕ := w.flatMap sigmaLetter

/-- A007413(n), n >= 1: the n-th letter of the fixed point of sigma starting with 1, read from
sigma^n(1). -/
def a (n : ℕ) : ℕ := (sigma^[n] [1]).getD (n - 1) 0

/-- A010060(n): the Thue-Morse sequence, the parity of the binary weight of n. -/
def tm (n : ℕ) : ℕ := (Nat.digits 2 n).count 1 % 2

/-- A076826(n) = 2 * (tm 0 + ... + tm n) - n. -/
def b (n : ℕ) : ℤ := 2 * ∑ k ∈ Finset.range (n + 1), (tm k : ℤ) - n

/-- Shevelev's conjecture: for every n >= 1, a(n) is the number of 1's of A076826 strictly between
its n-th and (n+1)-th 2's. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = ((Finset.Ioo (Nat.nth (fun m => b m = 2) (n - 1)) (Nat.nth (fun m => b m = 2) n)).filter
      (fun m => b m = 1)).card := by
  sorry

end OMA.S_oeis_a007413
