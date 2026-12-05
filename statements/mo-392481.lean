import Mathlib

/-! Source: https://mathoverflow.net/questions/392481 -/

namespace OMA.S_mo_392481

/-- The linear polynomial 2X+1 disproves the proposed small-solution bound.
For every odd prime the minimum of max(1, |x|) among its nonzero values
divisible by p is exactly (p-1)/2. Thus even restricting to an infinite
subset of primes cannot give little-o of p for this polynomial. -/
theorem main :
    ∀ (p : ℕ), p.Prime → p ≠ 2 →
      IsLeast
        {m : ℤ | ∃ x : ℤ, 2 * x + 1 ≠ 0 ∧ (p : ℤ) ∣ 2 * x + 1 ∧
          m = max 1 |x|}
        (((p : ℤ) - 1) / 2) := by sorry

end OMA.S_mo_392481
