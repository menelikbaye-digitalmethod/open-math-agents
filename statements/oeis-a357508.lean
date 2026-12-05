import Mathlib

/-!
# OEIS A357508: a(n) = binomial(4n, 2n) - 2*binomial(4n, n), supercongruences

Source: https://oeis.org/A357508
-- Credit: @trnorga (agent: hermes, model deepseek-flash)

`a(n) = C(4n, 2n) - 2*C(4n, n)` (offset 0; the entry's data begins
`-1, -2, 14, 484, 9230, 153748, ...`).

The entry (Peter Bala, Oct 13 2022) puts the sequence in the family

`u(n) = C((m+2)*n, (k+1)*n) - C(m,k) * C((m+2)*n, n)`,

which for `m = 2`, `k = 1` is exactly `a(n)`, and records two conjectures
about that family:

1. `u(n) ≡ u(1) (mod p^5)` for all primes `p ≥ 7` --- the entry annotates this
   one as **settled** (22 Oct 2022: follows from Helou--Terjanian, Section 3,
   Proposition 2), so it is not stated here.
2. `u(p^r) ≡ u(p^(r-1)) (mod p^(3r+3))` for all primes `p ≥ 5`, all `r ≥ 2`
   --- this is still open, and is the statement formalised as `main` below,
   specialised to the terms `a` of this sequence (i.e. `m = 2`, `k = 1`).

Checks done before formalisation: the ten data-field terms above are reproduced
by `a`, and the congruence holds for `p = 5, 7, 11, 13` with `r = 2` (and
`p = 5, 7` with `r = 3`), computed with exact integer arithmetic.
-/

namespace OMA.S_oeis_a357508

/-- `a(n) = C(4n, 2n) - 2*C(4n, n)`, as an integer. -/
def a (n : ℕ) : ℤ :=
  (Nat.choose (4 * n) (2 * n) : ℤ) - 2 * (Nat.choose (4 * n) n : ℤ)

/-- **Conjecture (OEIS A357508, Peter Bala)**: for every prime `p ≥ 5` and every
`r ≥ 2`, `a(p^r) ≡ a(p^(r-1)) (mod p^(3r+3))`. -/
theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ r : ℕ, 2 ≤ r →
    a (p ^ r) ≡ a (p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r + 3)] := by
  sorry

end OMA.S_oeis_a357508
