import Mathlib

/-! # Is there a representation theoretic way to define the pullback of densities and differential forms?
Source: https://mathoverflow.net/questions/332584

We formalize a concrete obstruction to an unrestricted smooth pullback of
absolute densities. On the real line, pullback of a weight-one density by
f(x)=x^2 would have to multiply the constant density by the absolute Jacobian
at every regular point. The resulting coefficient is 2|x|, which is not
smooth at the critical point. Thus the requested construction cannot exist
for arbitrary smooth maps without extra hypotheses or a suitable generalized
notion of density. This obstruction does not apply to differential forms.
-/

open scoped ContDiff
namespace OMA.S_mo_332584

theorem main : ¬ (∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
    ∀ x, (fderiv ℝ (fun y : ℝ => y ^ 2) x).toLinearMap.det ≠ 0 →
      h x = |(fderiv ℝ (fun y : ℝ => y ^ 2) x).toLinearMap.det| * (1 : ℝ)) := by
  sorry

end OMA.S_mo_332584
