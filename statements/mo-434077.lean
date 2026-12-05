import Mathlib

/-!
# Integral of the quotient of odd and even parabolic cylinder functions

Source: https://mathoverflow.net/questions/434077/integral-representation-of-a-quotient-of-odd-and-even-parabolic-cylinder-functio
Credit: @parton69

The question gives the same quotient in parabolic-cylinder and Kummer form.
We use its explicitly stated Kummer normalization, with real alpha>0 and s>0.
`kummer` is the standard entire 1F1(a;b;z) for the two positive half-integer
lower parameters used here. The other argument is complex, as in the source.

The formula integrates the inverse square of the even Kummer function times
an exponential phase. It includes a certificate that the denominator stays
nonzero on the whole path and that the integral exists. The quotient's
stereographic interpretation is discussed in arXiv:2203.07963.
-/

open Complex Set MeasureTheory

namespace OMA.S_mo_434077

/-- A term of the standard confluent hypergeometric function 1F1(a;b;z). -/
noncomputable def kummerTerm (a b z : ℂ) : ℕ → ℂ
  | 0 => 1
  | k+1 => kummerTerm a b z k * (((a+k)*z) / ((b+k)*((k:ℂ)+1)))

noncomputable def kummer (a b z : ℂ) : ℂ := ∑' k, kummerTerm a b z k

theorem main : ∀ (α s : ℝ) (hα : 0 < α) (hs : 0 < s),
    let a := I / (8*(α:ℂ))
    let A := fun x : ℝ => kummer a (1/2) (I*(α:ℂ)*(x:ℂ)^2/2)
    let B := fun x : ℝ => kummer (a+1/2) (3/2) (I*(α:ℂ)*(x:ℂ)^2/2)
    let g := fun x : ℝ => exp (I*(α:ℂ)*(x:ℂ)^2/2) / (A x)^2
    (∀ x ∈ Icc 0 s, A x ≠ 0) ∧ IntervalIntegrable g volume 0 s ∧
      (s:ℂ)*B s / (2*A s) = (1/2:ℂ) * ∫ x in (0:ℝ)..s, g x := by
  sorry

end OMA.S_mo_434077
