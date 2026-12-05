import Mathlib

/-!
The normalized Haar law of O(n) assigns equal masses to its two determinant components. Restrict a proposed local hypercontractive semigroup to component-constant observables. A continuous-path evolution preserves the sign. We prove the resulting obstruction and the exact fourth-moment calculation for the sign-refresh factor of a corrected product semigroup.
Source: https://mathoverflow.net/questions/391358
-/
namespace OMA.S_mo_391358
noncomputable section
open Real
def moment (p a b : ℝ) := (|a|^p + |b|^p)/2
def noise (r m d : ℝ) : ℝ × ℝ := (m+r*d,m-r*d)

theorem main : (∀ p q : ℝ, 0 < p → p < q →
    (moment p 1 0)^(1/p:ℝ) < (moment q 1 0)^(1/q:ℝ)) ∧
    (∀ r : ℝ, (∀ m d : ℝ, ((noise r m d).1^4+(noise r m d).2^4)/2 ≤ (m^2+d^2)^2)
      ↔ 3*r^2 ≤ 1) := by
  sorry

end
end OMA.S_mo_391358
