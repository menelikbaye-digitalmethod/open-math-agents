import Mathlib

/-!
# Kimberling's harmonic blocks, initially ending at five

Starting with H(0) and H(5), choose the least endpoint making the next block sum
strictly larger than the preceding block sum. This is the rule in the defining
comment, the example and the Mathematica program of OEIS A228016. The name
reverses the comparison for n>2. The generating function printed in the entry
has constant term 54, so the first listed term occupies exponent zero.

Source: https://oeis.org/A228016. Credit: Clark Kimberling (sequence
and conjectures) and Peter J. C. Moses (sequence computation).
-/
namespace OMA.S_oeis_a228016

noncomputable def nextEnd (a b : ℕ) : ℕ :=
  sInf {k : ℕ | harmonic b - harmonic a < harmonic k - harmonic b}

noncomputable def endpoints : ℕ → ℕ
  | 0 => 0
  | 1 => 5
  | n+2 => nextEnd (endpoints n) (endpoints (n+1))

/-- The generating-function coefficient of degree n is OEIS a(n+1). -/
noncomputable def a (n : ℕ) : ℤ := endpoints (n+2)

theorem main : (∀ n : ℕ, a (n+3) = 11*a (n+2)-11*a (n+1)+a n) ∧
    (let x : PowerSeries ℤ := PowerSeries.X
     (-1+11*x-11*x^2+x^3)*PowerSeries.mk a = -54+55*x-5*x^2) := by sorry

end OMA.S_oeis_a228016
