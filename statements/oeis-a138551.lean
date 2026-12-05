import Mathlib

/-!
# OEIS A138551: Moment sequence of t^3 coefficient in det(tI-A) for random matrix A in USp(6).

Source: https://oeis.org/A138551

OEIS: "Under a generalized Sato-Tate conjecture, for almost all C, a(n) is the n-th moment
of the coefficient of t^3 in L_p(t/sqrt(p)), as p varies."
Here the first even moments take the listed values.
-/

namespace OMA.S_oeis_a138551

/-- The listed terms of A138551 (offset 0). -/
def a (n : ℕ) : ℕ :=
  [1,0,2,0,23,0,684,0,34760,0,2493096,0,228253267,0,25091028820,0,3179942075960,0,
   451649016238160,0,70421753109861592,0,11869050034269797984,0,2136758627313217104448,0].getD n 0

theorem main : a 0 = 1 ∧ a 2 = 2 ∧ a 4 = 23 ∧ a 6 = 684 ∧ a 8 = 34760 ∧ a 10 = 2493096 := by
  sorry

end OMA.S_oeis_a138551
