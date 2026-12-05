import Mathlib

/-!
# Possible primality criterion for Wagstaff numbers

Source: https://mathoverflow.net/questions/498971
Credit: @JeremyDevs

Question (MathOverflow 498971, 2025). Criterion: let `W_p = (2^p + 1)/3` where `p` is an odd
prime, and let `T_n(x)` be the `n`th Chebyshev polynomial of the first kind. Then `W_p` is prime
iff `T_{W_{p-2}}(3) ≡ 0 (mod W_p)`. The asker has a proof of necessity and asks for a proof of
sufficiency.

`main` states the criterion (both directions).

Conventions:
* `W_{p-2} = (2^(p-2) + 1)/3` (an exact division since `p - 2` is odd); `T_n` is
  `Polynomial.Chebyshev.T ℤ n` and the congruence is divisibility in `ℤ`.
-/

namespace OMA.S_mo_498971

/-- For an odd prime `p`, the Wagstaff number `W_p = (2^p + 1)/3` is prime iff it divides
`T_{W_{p-2}}(3)`. -/
theorem main : ∀ p : ℕ, p.Prime → Odd p →
    (((2 ^ p + 1) / 3).Prime ↔
      (((2 ^ p + 1) / 3 : ℕ) : ℤ) ∣
        (Polynomial.Chebyshev.T ℤ (((2 ^ (p - 2) + 1) / 3 : ℕ) : ℤ)).eval 3) := by
  sorry

end OMA.S_mo_498971
