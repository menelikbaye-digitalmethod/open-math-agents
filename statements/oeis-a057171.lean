import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Prime.Basic

/-!
# OEIS A057171 — conjectured limiting regression slope for base −5

Source: https://oeis.org/A057171 (Paul Bourdelais, 2019).
Original fit: https://listserv.nodak.edu/cgi-bin/wa.exe?A2=NMBRTHRY;417ab0d6.0906
Constant: https://oeis.org/A080130
Credit: @speech115

For the first N exponents in increasing order, regress the double base-five
logarithm of the repunit prime on its index, with a free intercept. This axis
order reproduces both Bourdelais's 2009 slope 0.65828 (11 terms) and the 2019
OEIS slope 0.55167 (15 terms). Index zero below denotes OEIS index one.
Translating the index preserves the slope of a fit with a free intercept.
-/

namespace OMA.S_oeis_a057171

def isExponent (k : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 5 ^ k + 1 = 6 * p

noncomputable def ordinate (k : ℕ) : ℝ :=
  Real.logb 5 (Real.logb 5 (((5 : ℝ) ^ k + 1) / 6))

/-- Ordinary least-squares slope on the first N points, with index as predictor. -/
noncomputable def slope (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  let indices := Finset.range N
  let sx := ∑ i ∈ indices, (i : ℝ)
  let sy := ∑ i ∈ indices, ordinate (a i)
  let sxy := ∑ i ∈ indices, (i : ℝ) * ordinate (a i)
  let sxx := ∑ i ∈ indices, (i : ℝ) ^ 2
  (N * sxy - sx * sy) / (N * sxx - sx ^ 2)

theorem main :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Set.range a = {k | isExponent k} ∧
      Filter.Tendsto (slope a) Filter.atTop
        (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  sorry

end OMA.S_oeis_a057171
