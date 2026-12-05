import Mathlib

/-!
# A307977: The logarithmic derivative of the prime generating function

Sources: https://oeis.org/A307977 and https://oeis.org/A078756
Credit: @strickvl

A078756 records the positive magnitude of the negative real root. Here x denotes
the signed root, so it is also the conjectured limit of successive coefficient ratios.
-/

namespace OMA.S_oeis_a307977

noncomputable def primeSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, if n.Prime then x ^ n else 0

noncomputable def countingSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, (Nat.primeCounting n : ℝ) * x ^ n

/-- Dividing the prime series by t² gives a formal series with constant term 1. -/
noncomputable def shifted : PowerSeries ℤ :=
  PowerSeries.mk fun n => if (n + 2).Prime then 1 else 0

/-- For n ≥ 0 these are the coefficients of f'/f = 2/t + shifted'/shifted. -/
noncomputable def a (n : ℕ) : ℤ :=
  PowerSeries.coeff n (PowerSeries.derivative ℤ shifted * PowerSeries.invOfUnit shifted 1)

theorem main : ∃ x ∈ Set.Ioo (-1 : ℝ) 0, primeSeries x = 0 ∧
    (∀ y ∈ Set.Ioo (-1 : ℝ) 0, primeSeries y = 0 → y = x) ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n + 1) : ℝ)) Filter.atTop (nhds x) ∧
    countingSeries x = 0 := by
  sorry

end OMA.S_oeis_a307977
