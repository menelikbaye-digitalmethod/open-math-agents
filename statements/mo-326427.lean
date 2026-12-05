import Mathlib

/-! MathOverflow 326427 (Alexey Milovanov, 2019-03-26), Question 1:
https://mathoverflow.net/questions/326427 . For fixed dimension, degree bound and
coefficient height, maximize the least absolute value of a nonzero polynomial
at a complex tuple. We use integer height H ≥ 1; a real height ≥ 1 gives the
same admissible integer coefficients as its floor. Oleg Eroshkin observed in
the comments that the constant polynomial 1 supplies the upper bound. This
statement also asserts attainment, not an estimate for a single tuple as the
degree or height increases (the separate Question 2). -/
namespace OMA.S_mo_326427

open MvPolynomial

def Admissible {n : ℕ} (m H : ℕ) (p : MvPolynomial (Fin n) ℤ) : Prop :=
  p ≠ 0 ∧ p.totalDegree ≤ m ∧ ∀ d, (p.coeff d).natAbs ≤ H

def Values {n : ℕ} (m H : ℕ) (a : Fin n → ℂ) : Set ℝ :=
  {v | ∃ p : MvPolynomial (Fin n) ℤ, Admissible m H p ∧
    v = ‖p.eval₂ (Int.castRingHom ℂ) a‖}

theorem main : ∀ (n m H : ℕ), 1 ≤ H →
    IsGreatest {v : ℝ | ∃ a : Fin n → ℂ, IsLeast (Values m H a) v} 1 := by sorry

end OMA.S_mo_326427
