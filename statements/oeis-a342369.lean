import Mathlib

/-!
# OEIS A342369

If `n ≡ 2 (mod 3)`, then `a(n) = (2*n - 1)/3`; otherwise, `a(n) = 2*n`.
The offset is 0.
-/

namespace OMA.S_oeis_a342369

def a (n : ℕ) : ℕ :=
  if n % 3 = 2 then (2 * n - 1) / 3 else 2 * n

theorem main : ∀ n : ℕ, a n =
    if n % 3 = 2 then (2 * n - 1) / 3 else 2 * n := by
  sorry

end OMA.S_oeis_a342369
