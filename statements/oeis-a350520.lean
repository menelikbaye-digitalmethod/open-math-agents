import Mathlib

/-!
# The self-composition counts of OEIS A350520

Source: https://oeis.org/A350520
Comparison sequence: https://oeis.org/A156232
Credit: @darylmartis
-/

namespace OMA.S_oeis_a350520

open Polynomial

/-- Count distinct self-compositions of monic degree-`n` polynomials over the
two-element field. Each nonzero polynomial is monic, and composition squares
the degree of a nonconstant polynomial. The sole degree-zero input is one. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((fun f : (ZMod 2)[X] => f.comp f) '' {f | f.Monic ∧ f.natDegree = n}).ncard

/-- The closed form in OEIS A156232 for the number of vertex subsets inducing
an odd number of edges in the cycle on `m` vertices, used here for `m ≥ 6`. -/
def a156232 (m : ℕ) : ℕ :=
  if Even m then 2 ^ (m - 1) - 2 ^ (m / 2) else 2 ^ (m - 1)

/-- Pfoertner's conjecture. The tail begins with the value 3 at index 2
of A350520 and the value 24 at index 6 of A156232. -/
theorem main : ∀ n : ℕ, 2 ≤ n → 8 * a n = a156232 (n + 4) := by
  sorry

end OMA.S_oeis_a350520
