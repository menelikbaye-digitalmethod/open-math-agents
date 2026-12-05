import Mathlib

/-!
# A193659: Q-residue of the triangle A094727, where Q=Pascal's triangle. (See Comments.)

Source: https://oeis.org/A193659
Credit: @kristianstoyl

The conjecture stated here, from the FORMULA section of the entry (R. J. Mathar, Feb 19 2015):

  Conjecture: a(n) +(-n-5)*a(n-1) +2*(2*n+1)*a(n-2) +(-5*n+8)*a(n-3) +2*(n-3)*a(n-4)=0.

Conventions.
* The sequence has offset 0 (DATA: 1, 2, 8, 43, 265, 1832, 14160, 121771, ...). The NAME refers
  to the notion of Q-residue explained in A193649. The definition used here is the one of the
  Mathematica program of the entry (Clark Kimberling, the author of the entry), which generates
  the DATA:
    q[n, k] = n + k + 1                                   (the triangle A094727),
    r[0] = 1,  r[k] = Sum_{i=0..k-1} q[k-1, i] * r[k-1-i]  (this is A193668: 1, 1, 5, 24, ...),
    v[n] = Sum_{k=0..n} binomial(n, k) * r[n-k]            (this is A193659).
  NAME versus DATA: read literally with the definition in A193649, the NAME ("Q-residue of the
  triangle A094727, where Q = Pascal's triangle") would give 5 at n = 1 (row 1 of A094727 is the
  polynomial 2x+3, whose Q-residue is 2+3 = 5 for every Q with q(0,x) = 1), whereas the DATA has
  a(1) = 2. The program and the DATA are the Q-residues of the rows (x+1)^n of Pascal's triangle
  where Q is the triangle A094727 (e.g. x+1 -> 1+1 = 2 and x^2+2x+1 -> (2x+3)+2+1 = 2x+6 ->
  2+6 = 8). The DATA and the program are followed here.
  In the Lean definition of `r` the recursive case is written for the index k+1, so the sum over
  i = 0..k is a sum over `Fin (k + 1)` with q[k, i] = k + i + 1 and r[k - i].
  This definition was evaluated against all 19 terms of the OEIS DATA.
* The source gives no range for n. The recurrence is asserted for every n >= 4, which is exactly
  the range in which all the indices n, n-1, n-2, n-3, n-4 are at least the offset 0.
* The identity is stated in ℤ, with n and the terms cast to ℤ, so that the negative coefficients
  and the subtractions are exact.
-/

namespace OMA.S_oeis_a193659

/-- A193668: `r 0 = 1` and `r k = ∑ i ∈ {0, ..., k-1}, (k + i) * r (k - 1 - i)` for `k ≥ 1`,
where `k + i = q[k-1, i]` is the entry of the triangle A094727. -/
def r : ℕ → ℕ
  | 0 => 1
  | k + 1 => ∑ i : Fin (k + 1), (k + i.val + 1) * r (k - i.val)

/-- A193659 (offset 0): `a n = ∑ k ∈ {0, ..., n}, C(n, k) * r (n - k)`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k * r (n - k)

/-- Mathar's conjecture: for every `n ≥ 4`,
`a(n) + (-n-5)*a(n-1) + 2*(2*n+1)*a(n-2) + (-5*n+8)*a(n-3) + 2*(n-3)*a(n-4) = 0`. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    (a n : ℤ) + (-(n : ℤ) - 5) * (a (n - 1) : ℤ) + 2 * (2 * (n : ℤ) + 1) * (a (n - 2) : ℤ)
      + (-5 * (n : ℤ) + 8) * (a (n - 3) : ℤ) + 2 * ((n : ℤ) - 3) * (a (n - 4) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a193659
