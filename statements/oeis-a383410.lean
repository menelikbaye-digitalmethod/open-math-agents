import Mathlib

/-!
# A383410: Array read by downward antidiagonals: A(n,k) = Sum_{i=0..n-1} Sum_{j=0..k+1} binomial(n-1,i)*binomial(k+1,j)*A(i,j) with A(0,k) = 1, n >= 0, k >= 0.

Source: https://oeis.org/A383410
Credit: @kristianstoyl

The conjecture stated here, from the FORMULA section of the entry (Mikhail Kurkov, the author of
the entry, Apr 26 2025):

  Conjecture: A(n,0) = A005649(n).

Conventions.
* `A` is the array A383410 with n, k >= 0, exactly as in the NAME: A(0,k) = 1 and, for n >= 1,
  A(n,k) = Sum_{i=0..n-1} Sum_{j=0..k+1} binomial(n-1,i)*binomial(k+1,j)*A(i,j). In the Lean
  definition the row index of the recursive case is written n+1, so the sum over i = 0..n is a sum
  over `Fin (n + 1)` and binomial(n-1,i) becomes `n.choose i`. The definition was evaluated
  against all 55 terms of the OEIS DATA (antidiagonals 0..9, read downward, i.e. antidiagonal d
  lists A(i, d-i) for i = 0..d): 1; 1, 2; 1, 4, 8; 1, 8, 22, 44; 1, 16, 62, 154, 308; ...
* `a` is A005649 (offset 0), defined as in its NAME, "Expansion of e.g.f. (2 - e^x)^(-2)":
  a(n) = n! * [x^n] 1/(2 - e^x)^2, where the power series is taken in ℚ[[x]] (`PowerSeries.exp ℚ`
  is the formal exponential series and the inverse is the inverse of a power series with nonzero
  constant term). This definition is not computable in Lean; column 0 of the array evaluates to
  1, 2, 8, 44, 308, 2612, 25988, 296564, 3816548, 54667412, which are the first 10 terms of the
  DATA of A005649.
* The conjecture has no stated range; it is asserted for every n >= 0, the full range of the row
  index of the array and of the offset-0 sequence A005649.
* The equality is stated in ℚ, with the natural number A(n,0) cast to ℚ.
-/

namespace OMA.S_oeis_a383410

/-- The array A383410: `A 0 k = 1` and
`A n k = ∑ i ∈ {0, ..., n-1}, ∑ j ∈ {0, ..., k+1}, C(n-1, i) * C(k+1, j) * A i j` for `n ≥ 1`. -/
def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => ∑ i : Fin (n + 1), ∑ j ∈ Finset.range (k + 2),
      n.choose i.val * (k + 1).choose j * A i.val j

/-- A005649: the coefficients of the exponential generating function `1 / (2 - e^x)^2`, that is,
`a n = n! * [x^n] (2 - exp x)⁻¹ ^ 2`, computed in the ring of formal power series over `ℚ`. -/
noncomputable def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (((2 : PowerSeries ℚ) - PowerSeries.exp ℚ)⁻¹ ^ 2)

/-- Kurkov's conjecture: `A(n,0) = A005649(n)` for every `n ≥ 0`. -/
theorem main : ∀ n : ℕ, (A n 0 : ℚ) = a n := by
  sorry

end OMA.S_oeis_a383410
