import Mathlib

/-! # On the spectrum of Fokker–Planck with linear drift
Source: https://mathoverflow.net/questions/447898

Coefficient formulation in the scaled Hermite basis supplied in the question.
For every σ > 0 the supplied matrix is the same. The domain used here is the
maximal square-summable matrix domain, not the finite-span domain. The theorem
asserts the entire requested half-plane inclusion, not merely the integer
special cases. -/
namespace OMA.S_mo_447898

noncomputable def weight (n : ℕ) : ℂ := (Real.sqrt (((n : ℝ) + 2) * (n + 1)) : ℝ)
noncomputable def action (v : ℕ → ℂ) (n : ℕ) := -(n : ℂ) * v n + weight n * v (n+2)

def domain (v : ℕ → ℂ) : Prop := Summable (fun n => ‖v n‖ ^ 2) ∧ Summable (fun n => ‖action v n‖ ^ 2)

/-- On the spectrum of Fokker–Planck with linear drift:
https://mathoverflow.net/questions/447898 . Every complex number of real part
less than one half has a nonzero square-summable eigenvector for the stated
Hermite matrix on its maximal domain. -/
theorem main : ∀ z : ℂ, z.re < 1/2 → ∃ v : ℕ → ℂ, domain v ∧ v ≠ 0 ∧ ∀ n, action v n = z * v n := by sorry

end OMA.S_mo_447898
