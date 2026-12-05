import Mathlib

/-!
# Kimberling's decreasing harmonic blocks

For initial endpoints 2 and 4, the next endpoint is the greatest integer
whose block sum is strictly less than the preceding block sum. The comments
and the terms 7, 11, 17 specify this rule, including the direction of the
inequality. The printed title reverses the sign after the first two steps.
The generating series starts at degree zero with the first published term.
Clark Kimberling proposed the recurrence, generating function and two limits.
https://oeis.org/A224868, https://oeis.org/A092526, https://oeis.org/A202537.
-/

namespace OMA.S_oeis_a224868

/-- Greatest endpoint compatible with a strictly smaller harmonic block. -/
noncomputable def cut (a b : ℕ) : ℕ :=
  sSup {k : ℕ | harmonic k - harmonic b < harmonic b - harmonic a}

noncomputable def endpoint : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | n+2 => cut (endpoint n) (endpoint (n+1))

/-- The OEIS term with one-based index n+1. -/
noncomputable def term (n : ℕ) : ℤ := endpoint (n+2)

theorem main :
    (∀ n : ℕ, term (n+4) = 2*term (n+3)-term (n+2)+term (n+1)-term n) ∧
    (PowerSeries.mk term * (1-2*PowerSeries.X+PowerSeries.X^2-PowerSeries.X^3+
      PowerSeries.X^4) =
      (7-3*PowerSeries.X+2*PowerSeries.X^2-4*PowerSeries.X^3 : PowerSeries ℤ)) ∧
    ∃ r : ℝ, 1 < r ∧ r^3 = r^2+1 ∧
      Real.exp (Real.log r) - Real.exp (-2*Real.log r) = 1 ∧
      Filter.Tendsto (fun n : ℕ => (endpoint (n+1):ℝ)/endpoint n) Filter.atTop (nhds r) ∧
      Filter.Tendsto (fun n : ℕ => (harmonic (endpoint (n+1)):ℝ)-harmonic (endpoint n))
        Filter.atTop (nhds (Real.log r)) := by
  sorry

end OMA.S_oeis_a224868
