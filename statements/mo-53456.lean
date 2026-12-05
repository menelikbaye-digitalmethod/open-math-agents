import Mathlib

/-!
The question asks about the radius of convergence p^(−1/(p−1)) of the p-adic exponential, which is
usually proved by computing the p-adic absolute value of n!. This file states that computation,
Legendre's formula: (p − 1) · v_p(n!) = n − s_p(n), where s_p(n) is the sum of the base-p digits
of n.

Source: https://mathoverflow.net/questions/53456
-/

namespace OMA.S_mo_53456

/-- Legendre's formula for the p-adic valuation of n!. -/
theorem main : ∀ p n : ℕ, p.Prime → (p - 1) * padicValNat p n.factorial = n - (p.digits n).sum := by
  sorry

end OMA.S_mo_53456
