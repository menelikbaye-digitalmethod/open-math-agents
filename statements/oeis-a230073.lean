import Mathlib

/-!
# OEIS A230073: minimal polynomials of sqLhat(2l) for the regular (2l)-gon

Source: https://oeis.org/A230073
Credit: Sudharsan Rajendiran

For a regular `n`-gon inscribed in a circle of radius 1, let `L(n)` be the sum of the lengths of
all `n(n-1)/2` chords (sides and diagonals) and `sqLhat(n) = (L(n)/n)^2`. Row `l` of A230073 lists
the coefficients (in increasing powers of `x`) of the minimal polynomial `psqLhat(l, x)` of
`sqLhat(2l)` over the rationals.

Seppo Mustonen's conjecture, as adapted by Wolfdieter Lang in the entry, says that for `l = 2^k`
with `k ≥ 1` the coefficients are `a(2^k, m) = (-1)^m * binomial(2 * 2^k, 2m)`, `m = 0, ..., 2^k`.
We state: for every `k ≥ 1`, the minimal polynomial over `ℚ` of the real number `sqLhat(2 * 2^k)`
is `∑_{m=0}^{2^k} (-1)^m binomial(2 * 2^k, 2m) X^m`.

Conventions: vertices are `exp(2πi j/n)`, `j = 0, ..., n-1`; the chord between vertices `i < j`
has length `2 sin(π (j - i)/n)`. The trivial case `k = 0` (where the sign differs) is excluded,
as in the entry. Mustonen's further remark on the other zeros is not stated.
-/

namespace OMA.S_oeis_a230073

/-- `L(n)`: the sum of the lengths of all chords of the regular `n`-gon inscribed in the unit
circle; the chord between vertices `i < j` has length `2 sin(π (j - i) / n)`. -/
noncomputable def chordSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    if i < j then 2 * Real.sin (Real.pi * ((j : ℝ) - i) / n) else 0

/-- `sqLhat(n) = (L(n) / n)^2`. -/
noncomputable def sqLhat (n : ℕ) : ℝ :=
  (chordSum n / n) ^ 2

open Polynomial in
theorem main : ∀ k : ℕ, 1 ≤ k →
    minpoly ℚ (sqLhat (2 * 2 ^ k)) =
      ∑ m ∈ Finset.range (2 ^ k + 1),
        C ((-1 : ℚ) ^ m * ((2 * 2 ^ k).choose (2 * m) : ℚ)) * X ^ m := by
  sorry

end OMA.S_oeis_a230073
