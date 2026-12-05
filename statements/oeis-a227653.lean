import Mathlib

/-!
# Kimberling's increasing harmonic blocks

Start with endpoints 1 and 3. The next endpoint is the least k for which the
new harmonic block strictly exceeds the old one. This is the rule in the
comments, example and code of A227653. Its title reverses the inequality
after the first two steps. The OEIS term a(1) = 8 has generating-series
degree zero and is term 2 of Sloane's zero-based A077849.

Sources: Clark Kimberling, https://oeis.org/A227653, and N. J. A. Sloane,
https://oeis.org/A077849.
-/
namespace OMA.S_oeis_a227653

noncomputable def cut (a b : ℕ) : ℕ :=
  sInf {k : ℕ | harmonic b - harmonic a < harmonic k - harmonic b}

noncomputable def endpoint : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n+2 => cut (endpoint n) (endpoint (n+1))

/-- The term at one-based OEIS index n+1. -/
noncomputable def term (n : ℕ) : ℤ := endpoint (n+2)

/-- Coefficient at index n of the defining reciprocal series of A077849.
The denominator has constant coefficient one. -/
noncomputable def companion (n : ℕ) : ℤ :=
  let x := (PowerSeries.X : PowerSeries ℤ)
  PowerSeries.coeff n (PowerSeries.invOfUnit ((1-x)*(1-2*x-x^2-x^3)) 1)

theorem main :
    (∀ n : ℕ, term n = companion (n+2)) ∧
    (∀ n : ℕ, term (n+4) = 3*term (n+3)-term (n+2)-term n) ∧
    (PowerSeries.mk term * (1-3*PowerSeries.X+PowerSeries.X^2+PowerSeries.X^4) =
      (8-3*PowerSeries.X-PowerSeries.X^2-3*PowerSeries.X^3 : PowerSeries ℤ)) ∧
    ∃ r : ℝ, 2 < r ∧ r^3 = 2*r^2+r+1 ∧
      Filter.Tendsto (fun n : ℕ => (endpoint (n+1):ℝ)/endpoint n) Filter.atTop (nhds r) ∧
      Filter.Tendsto (fun n : ℕ => (harmonic (endpoint (n+1)):ℝ)-harmonic (endpoint n))
        Filter.atTop (nhds (Real.log r)) := by
  sorry

end OMA.S_oeis_a227653
