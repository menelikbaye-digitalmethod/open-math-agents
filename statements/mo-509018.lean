import Mathlib

/-! # Thom's Isotopy Lemma for manifolds with corners
Source: https://mathoverflow.net/questions/509018

A general elementary isotopy statement for the singular nonnegative families
`x*y = g(t)`, where `g` is any continuous nonnegative function.  It includes
the example `g(t) = t^2` and exhibits a trivialization without a Whitney
stratification.
-/
namespace OMA.S_mo_509018

theorem main :
    ∀ g : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) →
      ∃ h : {p : ℝ × ℝ × ℝ // p.1 * p.2.1 = g p.2.2 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2.1} ≃ₜ ℝ × ℝ,
        ∀ p, h p = (p.1.1 - p.1.2.1, p.1.2.2) := by
  sorry

end OMA.S_mo_509018
