import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Two formulas for OEIS A239230

R. J. Mathar's July 2022 seven-step recurrence, with its first valid index
and the residual at index seven. The final clause states Mikhail Kurkov's
February 2025 coefficient formula, previously proved by Timothy Budd.
Source: https://oeis.org/A239230 (CC BY-SA 4.0),
https://mathoverflow.net/questions/488147/closed-form-for-a239230 .
-/

namespace OMA.S_oeis_a239230

open PowerSeries
noncomputable section

def multiplier (j : ℕ) (n : ℚ) : ℚ :=
  match j with
  | 0 => 24*(365025561*n-1672569283)*(n-1)*(n-2)*(2*n-1)
  | 1 => -4*(n-2)*(27129169947*n^3-209577621466*n^2+463278020461*n-314084557758)
  | 2 => 2*(-28823853823*n^4+487259692534*n^3-3105214937957*n^2+8814274338098*n-9143920331436)
  | 3 => 4*(276083065830*n^4-4172118623320*n^3+24824880820695*n^2-69263721795041*n+75832154222148)
  | 4 => -587491214125*n^4+9941738070620*n^3-75070680472775*n^2+281912285021344*n-413197788157152
  | 5 => 2*(-1186924847911*n^4+26108844767699*n^3-211936472383904*n^2+757584729548632*n-1009721693733312)
  | 6 => 4*(2*n-11)*(328530544924*n^3-5280431217363*n^2+28334632524947*n-50473913356356)
  | 7 => -72*(4143100547*n-18456753180)*(n-6)*(2*n-11)*(2*n-13)
  | _ => 0

def residual (A : PowerSeries ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range 8, multiplier j n * coeff (n-j) A

def kurkov (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (n : ℚ) * (Nat.choose (n+2*i) i : ℚ) / (n+2*i : ℕ) *
    (-1 : ℚ)^(n+i-1) *
    (∑ j ∈ Finset.range (2*n-1), Polynomial.C ((-1 : ℚ)^j) *
      (1+Polynomial.X : Polynomial ℚ)^(2*n-2-j)).coeff (n+i-1)

theorem main : ∀ S T V A : PowerSeries ℚ,
    constantCoeff S = 1 → S^2 = 1-4*X →
    constantCoeff T = 2 → T^2 = 12*X+2*S+2 →
    4*V = 5+S-T → A*V = -X*derivative ℚ V →
    (∀ n : ℕ, 8 ≤ n → residual A n = 0) ∧ residual A 7 = 1138854670092 ∧
      ∀ n : ℕ, 0 < n → coeff n A = kurkov n := by
  sorry

end
end OMA.S_oeis_a239230
