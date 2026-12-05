import Mathlib

/-!
# MathOverflow mo-217638: Is there a field that is C_{3/2} but not C_1?

Source: https://mathoverflow.net/questions/217638
-- Credit: @max-otc

Claim: there exists a field that is `C_{3/2}` but not `C_1` (quasi-algebraically closed).

Conventions: a field `K` is `C_r` if every nonzero-degree homogeneous polynomial of degree `d ≥ 1`
in `n` variables over `K` with `n > d ^ r` has a nontrivial zero in `K ^ n`. Here `d ^ r` is the real
power `Real.rpow`, so `C_{3/2}` means `n > d ^ (3/2)`, and `C_1` means `n > d`.
-/

namespace OMA.S_mo_217638

/-- `K` is `C_r`: every form of degree `d ≥ 1` in `n > d ^ r` variables has a nontrivial zero. -/
def IsC (r : ℝ) (K : Type) [Field K] : Prop :=
  ∀ d n : ℕ, 1 ≤ d → ((n : ℝ) > (d : ℝ) ^ r) →
    ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d →
      ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0

theorem main : ∃ (K : Type) (_ : Field K), IsC (3 / 2 : ℝ) K ∧ ¬ IsC (1 : ℝ) K := by
  sorry

end OMA.S_mo_217638
