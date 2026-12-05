import Mathlib

/-!
# OEIS A386840: Number of fundamental one-dimensional discrete statistical models with rational maximum likelihood estimator supported on n states and of degree 2n-6.

Source: https://oeis.org/A386840

OEIS: "Unlike A143107 and A143108 (and conjecturally A143109), there are infinitely many polynomials in H(2,d) of degree 2n-6. Nevertheless, this sequence consists of finite numbers."

Only the listed initial terms are encoded (offset 1).
-/

namespace OMA.S_oeis_a386840

def a : ℕ → ℕ
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 82
  | 6 => 254
  | 7 => 643
  | 8 => 1442
  | _ => 0

theorem main : a 5 = 82 ∧ a 6 = 254 ∧ a 7 = 643 ∧ a 8 = 1442 := by
  sorry

end OMA.S_oeis_a386840
