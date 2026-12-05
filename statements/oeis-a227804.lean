import Mathlib

/-!
# Kimberling's decreasing harmonic blocks

For initial endpoints 4 and 8, the next endpoint is the greatest integer
whose block sum is strictly less than the preceding block sum. The comments
and the terms 15, 27, 48 specify this rule, including the direction of the
inequality. The printed title reverses the sign after the first two steps.
The generating series starts at degree zero with the first published term.
Source and conjectures: Clark Kimberling, https://oeis.org/A227804.
-/

namespace OMA.S_oeis_a227804

/-- Greatest endpoint compatible with a strictly smaller harmonic block. -/
noncomputable def cut (a b : ℕ) : ℕ :=
  sSup {k : ℕ | harmonic k - harmonic b < harmonic b - harmonic a}

noncomputable def endpoint : ℕ → ℕ
  | 0 => 4
  | 1 => 8
  | n+2 => cut (endpoint n) (endpoint (n+1))

/-- The OEIS term with one-based index n+1. -/
noncomputable def term (n : ℕ) : ℤ := endpoint (n+2)

theorem main :
    (∀ n : ℕ, term (n+4) = 3*term (n+3)-3*term (n+2)+2*term (n+1)-term n) ∧
    (PowerSeries.mk term * (1-3*PowerSeries.X+3*PowerSeries.X^2-2*PowerSeries.X^3+
      PowerSeries.X^4) =
      (15-18*PowerSeries.X+12*PowerSeries.X^2-8*PowerSeries.X^3 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a227804
