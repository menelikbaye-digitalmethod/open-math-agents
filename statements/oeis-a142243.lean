import Mathlib

/-!
# A142243: Triangle T(n,k) = binomial(2*n,k) *binomial(2*n-2*k,n-k), read by rows; 0<=k<=n.

Source: https://oeis.org/A142243
Credit: @Mapika (AI-assisted: Claude Code, model claude-opus-5-5).

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## The conjecture

OEIS A142243, offset 0 (rows `n = 0, 1, 2, ...`, entries `0 ≤ k ≤ n`), FORMULA line
(R. J. Mathar, Sep 13 2013):

> Conjecture for row sums: 2*(n+1)*(2*n+1)*s(n) +(-81*n^2+19*n-8)*s(n-1)
> +10*(51*n^2-77*n+30)*s(n-2) -500*(n-1)*(2*n-3)*s(n-3)=0.

and the COMMENTS line

> Row sums are s(n) = 1, 4, 20, 106, 580, 3244,,...

## Modelling choices

* `T n k = (2n).choose k * (2n-2k).choose (n-k)` exactly as in the NAME line, for `0 ≤ k ≤ n`.
  This reproduces the DATA line (`1, 2,2, 6,8,6, 20,36,30,20, 70,160,168,112,70, ...`).
* `s n = ∑_{k=0..n} T n k` is the sum of row `n` of the triangle (the triangle has offset 0,
  so row `n` is the row whose entries are `T(n,k)`); this gives `1, 4, 20, 106, 580, 3244`,
  the values listed in the COMMENTS line, with `s 0 = 1`.
* The recurrence involves `s(n-3)`, and the source gives no range, so it is stated for every
  `n ≥ 3` (the range on which all terms are defined). It is stated in `ℤ` because two of the
  coefficients are negative.
-/

namespace OMA.S_oeis_a142243

/-- The triangle A142243: `T(n,k) = binomial(2n,k) * binomial(2n-2k,n-k)`. -/
def T (n k : ℕ) : ℕ := (2 * n).choose k * (2 * n - 2 * k).choose (n - k)

/-- The row sums `s(n) = ∑_{k=0..n} T(n,k)`. -/
def s (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), T n k

/-- R. J. Mathar's conjectured recurrence for the row sums (Sep 13 2013). -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * (s n : ℤ)
      + (-81 * (n : ℤ) ^ 2 + 19 * (n : ℤ) - 8) * (s (n - 1) : ℤ)
      + 10 * (51 * (n : ℤ) ^ 2 - 77 * (n : ℤ) + 30) * (s (n - 2) : ℤ)
      - 500 * ((n : ℤ) - 1) * (2 * (n : ℤ) - 3) * (s (n - 3) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a142243
