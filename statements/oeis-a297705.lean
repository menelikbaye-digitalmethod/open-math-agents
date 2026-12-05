import Mathlib

/-!
# OEIS A297705: a(n) = Sum_{k=0..n} binomial(n, k)*hypergeom([k - n, n + 1], [k + 2], -4)

Source: https://oeis.org/A297705
Credit: Sudharsan Rajendiran

A297705(n) (offset 0) is `Sum_{k=0..n} binomial(n, k) * 2F1([k - n, n + 1], [k + 2], -4)`.
Robert Israel conjectured (Jan 08 2018) the g.f. `(1 - 3x - sqrt(1 - 18x + x^2))/(6x + 4x^2)` and the
recurrence `(-2n-4) a(n+1) + (33n+120) a(n+2) + (52n+179) a(n+3) + (-3n-15) a(n+4) = 0` for all `n ≥ 0`.

Conventions: the hypergeometric function `2F1([k - n, n + 1], [k + 2], z)` terminates because `k - n ≤ 0`;
it is written as the finite sum `Σ_{j=0}^{n} (k-n)_j (n+1)_j / ((k+2)_j j!) z^j` with rising factorials
`(x)_j = Π_{i<j} (x + i)` (all terms with `j > n - k` vanish). The g.f. claim is stated over `ℚ`
without square roots: with `A(x) = Σ a(n) x^n`, the series `B = 1 - 3x - (6x + 4x^2) A` satisfies
`B^2 = 1 - 18x + x^2`; since `B` has constant term `1`, this says exactly that `B` is the branch of
`sqrt(1 - 18x + x^2)` with constant term `1`, i.e. the stated g.f. identity.
-/

namespace OMA.S_oeis_a297705

/-- The rising factorial (Pochhammer symbol) `(x)_j = x (x + 1) ... (x + j - 1)`. -/
def rf (x : ℚ) (j : ℕ) : ℚ :=
  ∏ i ∈ Finset.range j, (x + i)

/-- The terminating hypergeometric value `2F1([k - n, n + 1], [k + 2], -4)` as a finite sum. -/
def hyp (n k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    rf ((k : ℚ) - n) j * rf ((n : ℚ) + 1) j /
      (rf ((k : ℚ) + 2) j * (j.factorial : ℚ)) * (-4 : ℚ) ^ j

/-- A297705(n) = Sum_{k=0..n} binomial(n, k) * hypergeom([k - n, n + 1], [k + 2], -4). -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * hyp n k

open PowerSeries in
theorem main :
    (1 - 3 * X - (6 * X + 4 * X ^ 2) * PowerSeries.mk a) ^ 2 = (1 - 18 * X + X ^ 2 : PowerSeries ℚ) ∧
    ∀ n : ℕ, (-2 * (n : ℚ) - 4) * a (n + 1) + (33 * (n : ℚ) + 120) * a (n + 2) +
      (52 * (n : ℚ) + 179) * a (n + 3) + (-3 * (n : ℚ) - 15) * a (n + 4) = 0 := by
  sorry

end OMA.S_oeis_a297705
