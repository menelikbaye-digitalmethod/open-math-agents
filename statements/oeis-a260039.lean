import Mathlib

/-!
# A260039: Triangle read by rows giving numbers B(n,k) arising in the enumeration of doubly rooted tree maps.

Source: https://oeis.org/A260039
Credit: @kristianstoyl

The conjecture stated here, from the FORMULA section of the entry (R. J. Mathar, Jul 22 2015):

  Conjecture: T(n,0) = n*A168452(n-1).

Conventions.
* The triangle has offset 1: rows n >= 1, columns 0 <= k < n. The entry refers to Mullin (1967)
  for the definition and gives no formula in the NAME; the definition used here is the one of the
  Maple program in the entry (R. J. Mathar, Jul 22 2015; the same as the Mathematica program),
  which implements Mullin's equations (64) and (65):
    b(k,u) = (k+1)*(2u+k)!*(2u+k+2)! / (u!*(u+k+2)!*(u+k+1)!*(u+1)!),
    T(n,k) = n * Sum_{u=0..n-k-1} b(k,u)*b(k,n-k-1-u).
  The quotient b(k,u) is computed in ℚ (it is in fact an integer), so no truncation occurs.
  This definition was evaluated against all 45 terms of the OEIS DATA (rows 1..9):
  1; 8, 2; 72, 30, 3; 720, 380, 72, 4; 7780, 4690, 1245, 140, 5; ...
* `A168452` is the sequence A168452 (offset 0), defined as in its NAME: the self-convolution of
  A005568, where A005568(n) = C(n)*C(n+1) is the product of two successive Catalan numbers
  (`catalan` in Mathlib): A168452(n) = Sum_{k=0..n} A005568(k)*A005568(n-k). These are the same
  definitions as in the merged statement of A168452 in this repository. Evaluated against the
  first 8 terms of its DATA: 1, 4, 24, 180, 1556, 14840, 152092, 1646652.
* The conjecture is asserted for every n >= 1, the full range of the row index; then n-1 >= 0 is
  a valid index of A168452 and the natural subtraction `n - 1` is exact.
* The equality is stated in ℚ, with the integer A168452(n-1) cast to ℚ.
-/

namespace OMA.S_oeis_a260039

/-- Mullin's numbers (Eq. (64) in the Maple program of the entry):
`b(k,u) = (k+1)*(2u+k)!*(2u+k+2)! / (u!*(u+k+2)!*(u+k+1)!*(u+1)!)`. -/
def b (k u : ℕ) : ℚ :=
  ((k + 1 : ℕ) : ℚ) * ((2 * u + k).factorial : ℚ) * ((2 * u + k + 2).factorial : ℚ) /
    ((u.factorial : ℚ) * ((u + k + 2).factorial : ℚ) * ((u + k + 1).factorial : ℚ) *
      ((u + 1).factorial : ℚ))

/-- A260039: `T(n,k) = n * Sum_{u=0..n-k-1} b(k,u)*b(k,n-k-1-u)` for `n ≥ 1`, `0 ≤ k < n`. -/
def T (n k : ℕ) : ℚ :=
  (n : ℚ) * ∑ u ∈ Finset.range (n - k), b k u * b k (n - k - 1 - u)

/-- A005568(n) = C(n)*C(n+1), the product of two successive Catalan numbers. -/
def c (n : ℕ) : ℤ := (catalan n : ℤ) * (catalan (n + 1) : ℤ)

/-- A168452 (offset 0): the self-convolution of A005568, `Sum_{k=0..n} c(k)*c(n-k)`. -/
def A168452 (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), c k * c (n - k)

/-- Mathar's conjecture: `T(n,0) = n*A168452(n-1)` for every `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → T n 0 = (n : ℚ) * (A168452 (n - 1) : ℚ) := by
  sorry

end OMA.S_oeis_a260039
