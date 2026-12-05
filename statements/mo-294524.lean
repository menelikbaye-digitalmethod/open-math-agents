import Mathlib

/-!
The question asks about the analytic continuation of an Euler product. This file states the
classical model case: for Re s > 1, the product over primes of (1 − p^(−s))⁻¹ equals ζ(s).

Source: https://mathoverflow.net/questions/294524
-/

namespace OMA.S_mo_294524

/-- The Euler product of the Riemann zeta function. -/
theorem main : ∀ s : ℂ, 1 < s.re →
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = riemannZeta s := by
  sorry

end OMA.S_mo_294524
