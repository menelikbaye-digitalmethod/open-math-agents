import Mathlib
/-! # Existence of ground state solutions for the critical exponent
https://mathoverflow.net/questions/417515 -/
namespace OMA.S_mo_417515
open MeasureTheory Set
def Ground (n : ℕ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ deriv u 0 = 0 ∧ (∀ r ≥ 0, 0 < u r) ∧ (∀ r > 0, deriv u r < 0) ∧
  (∀ r > 0, deriv (deriv u) r + ((n:ℝ)-1)/r * deriv u r - u r + u r ^ (((n:ℝ)+2)/((n:ℝ)-2)) = 0) ∧
  IntegrableOn (fun r => r^(n-1) * ((deriv u r)^2 + (u r)^2 + (u r)^((2*(n:ℝ))/((n:ℝ)-2)))) (Ioi 0)
theorem main : ∀ n : ℕ, 3 ≤ n → ∃! u : ℝ → ℝ, Ground n u ∧ Function.Even u := by sorry
end OMA.S_mo_417515
