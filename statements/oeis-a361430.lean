import Mathlib

/-!
# A361430: Multiplicative with a(p^e) = e - 1.

Source: https://oeis.org/A361430
Credit: @xor2k

Formula section of A361430 (unsigned; the same sentence is in A298826 as
`Conjecture: abs(a(n)) = A361430(n). - Vaclav Kotesovec, Mar 12 2023`):
  Conjecture: a(n) = abs(A298826(n)).

`main` is exactly this sentence, for every n ≥ 1 (both sequences have offset 1).

Definitions, each taken from the entry of the sequence itself:
* A361430 (name): the multiplicative function with a(p^e) = e - 1, that is, the product of e - 1
  over the prime powers p^e exactly dividing n (as in the Mathematica, PARI and Python programs of
  the entry); a(1) = 1 is the empty product.
* A298674 (formula section, h = 2): A(n,k) = 1 if k divides n, otherwise 0;
  B(n,k) = A008683(n)*n if n divides k, otherwise 0; T = A.B (matrix product of the infinite
  matrices; in row n only the columns j ≤ n of A are nonzero, so the product is the finite sum
  over j = 1..n). Row n of A298674 consists of the first columns of the Dirichlet convolutions,
  made precise by the Mathematica program of the entry:
  A298674(n,k) = Sum_{d | k} T(k/d, n) * T(d, n+2).
* A298824 is the transpose of the upper triangular part of A298674 and A298825 is its row sums;
  the formula of A298826 spells this out: A298825(n) = Sum_{k=1..n} A298674(k,n).
* A298826 (name): A298826(n) = A298825(n)/n. The quotient is taken in ℚ, so no integrality is
  assumed by the definition, and the claim is stated in ℚ.

Other conjectures of the two entries (the signed multiplicative form of Werner Schulte, the
divisor sum forms of Daniel Suteu and Ridouane Oudra, the Dirichlet generating functions of
Mats Granvik and Steven Foster Clark) are separate sentences and are not part of `main`.

Numerical check: Python copies of these definitions were compared with DATA: identical for the
first 78 terms of A298674 (read by antidiagonals up), 91 terms of A298824, 88 terms of A298825,
108 terms of A298826 (1, 0, 0, 1, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, ...) and
87 terms of A361430 (1, 0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, ...).
-/

namespace OMA.S_oeis_a361430

/-- A361430: multiplicative with a(p^e) = e - 1. -/
def a (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (n.factorization p - 1)

/-- A(n,k) = 1 if k divides n, otherwise 0. -/
def A (n k : ℕ) : ℤ := if k ∣ n then 1 else 0

/-- B(n,k) = mu(n)*n if n divides k, otherwise 0. -/
def B (n k : ℕ) : ℤ := if n ∣ k then ArithmeticFunction.moebius n * (n : ℤ) else 0

/-- T = A.B (matrix product; A(n,j) = 0 for j > n). -/
def T (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 n, A n j * B j k

/-- A298674(n,k), n, k ≥ 1: first column entry k of the Dirichlet convolution built from
column n and column n+2 of T (h = 2). -/
def A298674 (n k : ℕ) : ℤ := ∑ d ∈ k.divisors, T (k / d) n * T d (n + 2)

/-- A298825(n) = Sum_{k=1..n} A298674(k,n), the row sums of the triangle A298824. -/
def A298825 (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, A298674 k n

/-- A298826(n) = A298825(n)/n. -/
def A298826 (n : ℕ) : ℚ := (A298825 n : ℚ) / (n : ℚ)

/-- Conjecture: a(n) = abs(A298826(n)). -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = |A298826 n| := by
  sorry

end OMA.S_oeis_a361430
