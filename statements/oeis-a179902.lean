import Mathlib

/-!
# A179902: the row sums of A179901 are even exactly when n == 2 (mod 4)

Source: https://oeis.org/A179902
Credit: @ivillar

Status: open conjecture (Gary W. Adamson, Jul 31 2010), as listed in the entry.

A179902 (offset 1, Gary W. Adamson, Jul 31 2010): row sums of triangle A179901; data 1, 2, 5, 11,
23, 46, 87, 155, 261, 418, 641, 947, ... (a(10) corrected and a(15) onwards by Andrew Howroyd).

Comment of the entry: Conjectured mod 2 parity: (1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1,...).

A179901 (offset 1): triangle read by rows, antidiagonals of an array generated from
(1, r, r, r, ...) convolved with (1, 0, r, r, r, ...). The entry shows the array (rows r = 1, 2,
3, 4: 1, 1, 2, 3, 4, ...; 1, 2, 4, 8, 12, ...; 1, 3, 6, 15, 24, ...; 1, 4, 8, 24, 40, ...) and the
triangle (rows 1, 1 1, 1 2 2, 1 3 4 3, 1 4 6 8 4, 1 5 8 15 12 5, ...): row n is the antidiagonal
A(n, 0), A(n-1, 1), ..., A(1, n-1) of the array A(r, j) (r >= 1, j >= 0).

Formalization notes:
* `u r i` and `w r i` are the i-th terms (i >= 0) of (1, r, r, r, ...) and (1, 0, r, r, r, ...),
  and `arr r j` = Sum_{i=0..j} u(r, i) w(r, j - i) is the j-th term of their convolution, the entry
  A(r, j) of the array (row r = (1, r, 2r, 2r + r^2, ...), as in the example of the entry).
* Row n of the triangle is A(n - k, k) for k = 0..n-1, so `a n` = Sum_{k=0..n-1} A(n - k, k)
  (for instance a(5) = 1 + 4 + 6 + 8 + 4 = 23, as in the example of A179902).
* The pattern shown is periodic with period 4 from n = 1 on: a(n) is even exactly when
  n == 2 (mod 4). `main` states it for every n >= 1 (the offset is 1): a(n) mod 2 is 0 if
  n == 2 (mod 4) and 1 otherwise.
-/

namespace OMA.S_oeis_a179902

/-- The i-th term of (1, r, r, r, ...). -/
def u (r i : ℕ) : ℕ := if i = 0 then 1 else r

/-- The i-th term of (1, 0, r, r, r, ...). -/
def w (r i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else r

/-- The array of A179901: the j-th term of the convolution of the two sequences, for row r. -/
def arr (r j : ℕ) : ℕ := ∑ i ∈ Finset.range (j + 1), u r i * w r (j - i)

/-- A179902(n): the sum of row n of A179901, the antidiagonal A(n, 0), ..., A(1, n - 1). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, arr (n - k) k

/-- Adamson's conjecture: for n >= 1, a(n) mod 2 is 0 if n == 2 (mod 4) and 1 otherwise. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n % 2 = if n % 4 = 2 then 0 else 1 := by
  sorry

end OMA.S_oeis_a179902
