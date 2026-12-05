import Mathlib

/-!
# A379458: Array read by downward antidiagonals: A(n,k) = A(n-1,k+1) + 2*(k+1)!*Sum_{j=0..k} A(n-1,j)/j! with A(0,k) = 1, n >= 0, k >= 0.

Source: https://oeis.org/A379458 (OEIS Foundation, CC BY-SA 4.0)
Related entries: https://oeis.org/A217061 and https://oeis.org/A006351
Credit: @marcusbuffett

Entry A379458, offset 0.
Data: 1, 1, 3, 1, 9, 15, 1, 31, 79, 109, 1, 129, 459, 835, 1053, ...
Formula section:
  Conjecture: A(n,0) = A217061(n+1).

A217061 is the expansion of the e.g.f. exp(A006351(x)), and the e.g.f. of A006351 is the
series reversion of 2*log(1+x) - x.

Formalization notes:
* T n k is the array entry A(n,k), computed over the rationals as in the defining
  recurrence (all entries are integers).
* PowerSeries.log ℚ is the series of log(1+X). The hypotheses on E say that E has zero
  constant term and that substituting E into 2*log(1+X) - X gives X, so E is the series
  reversion of 2*log(1+x) - x, i.e. the e.g.f. of A006351 (these conditions determine E).
* (PowerSeries.exp ℚ).subst E is exp(E(x)), the e.g.f. of A217061, so A217061(m) is
  m! times its coefficient of x^m.
-/

namespace OMA.S_oeis_a379458

/-- The array A(n,k) of A379458. -/
def T : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, k => T n (k + 1) + 2 * ((k + 1).factorial : ℚ) *
      ∑ j ∈ Finset.range (k + 1), T n j / (j.factorial : ℚ)

theorem main :
    ∀ E : PowerSeries ℚ, PowerSeries.constantCoeff E = 0 →
      (2 • PowerSeries.log ℚ - PowerSeries.X).subst E = (PowerSeries.X : PowerSeries ℚ) →
      ∀ n : ℕ, T n 0 =
        ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) ((PowerSeries.exp ℚ).subst E) := by
  sorry

end OMA.S_oeis_a379458
