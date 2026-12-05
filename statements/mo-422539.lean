import Mathlib

/-! A family of genuinely nonidentity triangular polynomial involutions in
infinitely many variables. Variable n has weight n+1, as for a sequence
indexed from one. The ordinary total degree is at most n+1.

Source: https://mathoverflow.net/questions/422539
-/

namespace OMA.S_mo_422539

open MvPolynomial

noncomputable def triangular (a : ℕ → ℂ) : ℕ → MvPolynomial ℕ ℂ
  | 0 => X 0
  | n + 1 => C (a n) * X 0 ^ (n + 2) - X (n + 1)

theorem main :
    ∀ a : ℕ → ℂ,
      (∀ n, bind₁ (triangular a) (triangular a n) = X n) ∧
      (∀ n, (triangular a n).totalDegree ≤ n+1 ∧
        (∀ j ∈ (triangular a n).vars, j ≤ n) ∧
        IsWeightedHomogeneous (fun j => j + 1) (triangular a n) (n + 1)) ∧
      (∀ n, triangular a (n+1) ≠ X (n+1)) ∧
      Function.Involutive (bind₁ (triangular a)) := by sorry

end OMA.S_mo_422539
