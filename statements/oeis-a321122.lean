import Mathlib

/-!
Franck Maminirina Ramaharo's spline quadrature denominators, OEIS A321122.
The endpoint weights are repeated at the opposite endpoint. The exponent
1−k in the original interior formula is an integer.
-/

namespace OMA.S_oeis_a321122

noncomputable def s : ℝ := -2 + Real.sqrt 3

noncomputable def edgeParameter (n : ℕ) : ℝ :=
  s*(2+s)*(s^n-1)/(2*(1-s)*(s^n-s))

noncomputable def interiorParameter (n k : ℕ) : ℝ :=
  6*s^((1:ℤ)-k)*(s^(2*k)+s^n)/((1-s)*(s^n-s))

noncomputable def weight (n k : ℕ) : ℝ :=
  if k=0 ∨ k=n then 1/4 + edgeParameter n/6
  else if k=1 ∨ k+1=n then 2-7*edgeParameter n/6
  else 1 + interiorParameter n k/4

def clears (n d : ℕ) : Prop :=
  ∀ k ≤ n, ∃ z : ℤ, (d:ℝ)*weight n k = z

noncomputable def denominator (n : ℕ) : ℕ :=
  if n=0 then 4 else if n=1 then 2 else if n=2 then 3
  else sInf {d : ℕ | 0 < d ∧ clears n d}

noncomputable def series : PowerSeries ℤ := PowerSeries.mk fun n => denominator n

noncomputable def numerator : PowerSeries ℤ :=
  let x := PowerSeries.X (R := ℤ)
  4+2*x+3*x^2+8*x^3+36*x^4+96*x^5-164*x^6+256*x^7+336*x^8+
    32*x^9-36*x^10+24*x^11+2*x^13-9*x^14

theorem main :
    (∀ n ≥ 3, IsLeast {d : ℕ | 0 < d ∧ clears n d} (denominator n)) ∧
    (∀ n ≥ 15, (denominator n:ℤ) = 52*(denominator (n-6):ℤ)-denominator (n-12)) ∧
    series*(1-52*PowerSeries.X^6+PowerSeries.X^12) = numerator := by
  sorry

end OMA.S_oeis_a321122
