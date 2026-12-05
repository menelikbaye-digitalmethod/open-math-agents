import Mathlib

/-!
# OEIS A354399: a(n)/n^2 tends to Pi^2/8

Source: https://oeis.org/A354399

Credit: @max-otc

Claim: a(n) lists the k with sign(A009273(k)) = sign(A009273(k+1)), and a(n)/n^2 tends to Pi^2/8.
Conventions: A009273(k) = (2k)! * [x^(2k)] exp(x*tanh x), offset 0, defined over ℚ.
Here exp(g) is the sum over m of g^m/m!, which is finite in each coefficient because g has order 2.
a has offset 1, so a(n) = Nat.nth P (n-1) for n ≥ 1, where P k says the two signs agree.
-/

namespace OMA.S_oeis_a354399

/-- Power series of sinh over ℚ. -/
noncomputable def sinhS : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if Odd n then (1 : ℚ) / (n.factorial : ℚ) else 0)

/-- Power series of cosh over ℚ. -/
noncomputable def coshS : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if Even n then (1 : ℚ) / (n.factorial : ℚ) else 0)

/-- The series x * tanh x. -/
noncomputable def g : PowerSeries ℚ := PowerSeries.X * (sinhS * coshS⁻¹)

/-- A009273(k) = (2k)! * [x^(2k)] exp(x tanh x). -/
noncomputable def A009273 (k : ℕ) : ℚ :=
  ((2 * k).factorial : ℚ) *
    ∑ m ∈ Finset.range (2 * k + 1),
      PowerSeries.coeff (R := ℚ) (2 * k) (g ^ m) / (m.factorial : ℚ)

/-- k such that sign(A009273 k) = sign(A009273 (k+1)). -/
def P (k : ℕ) : Prop := SignType.sign (A009273 k) = SignType.sign (A009273 (k + 1))

/-- A354399 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) Filter.atTop
      (nhds (Real.pi ^ 2 / 8)) := by
  sorry

end OMA.S_oeis_a354399
