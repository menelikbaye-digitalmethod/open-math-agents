import Mathlib

/-!
# OEIS A262597: Lüroth expansion of the fractional part of e

Source: https://oeis.org/A262597
Credit: Sudharsan Rajendiran

A262597 lists the digits of the Lüroth expansion of e - 2 = 0.71828... (offset 0: 2, 3, 2, 5, ...).
The entry states the conjecture that e is normal with respect to the Lüroth expansion.

Conventions: for x in (0, 1) the Lüroth digit is `d(x) = floor(1/x) + 1` (so 1/d < x ≤ 1/(d-1))
and the Lüroth map is `T(x) = d(d-1) x - (d-1)`; the n-th digit of x is `d(T^n x)`. Normality is
read in the standard sense for the Lüroth map, whose invariant measure is Lebesgue measure: every
finite block of digits w_1 ... w_k (each at least 2) occurs with asymptotic frequency equal to the
measure of its cylinder, `Prod_i 1/(w_i (w_i - 1))`.
-/

namespace OMA.S_oeis_a262597

/-- The Lüroth digit of x in (0, 1). -/
noncomputable def digitOf (x : ℝ) : ℕ := ⌊1 / x⌋₊ + 1

/-- The Lüroth map. -/
noncomputable def T (x : ℝ) : ℝ :=
  (digitOf x : ℝ) * ((digitOf x : ℝ) - 1) * x - ((digitOf x : ℝ) - 1)

/-- A262597(n): the n-th Lüroth digit of the fractional part of e (offset 0). -/
noncomputable def a (n : ℕ) : ℕ := digitOf (T^[n] (Int.fract (Real.exp 1)))

theorem main : ∀ w : List ℕ, (∀ d ∈ w, 2 ≤ d) →
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter
        (fun n => ∀ i : Fin w.length, a (n + i) = w.get i)).card : ℝ) / N)
      Filter.atTop
      (nhds (w.map (fun d : ℕ => 1 / ((d : ℝ) * ((d : ℝ) - 1)))).prod) := by
  sorry

end OMA.S_oeis_a262597
