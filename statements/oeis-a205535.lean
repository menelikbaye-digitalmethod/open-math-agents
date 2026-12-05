import Mathlib

/-!
# A205535: least y with Kronecker(y²-4, n) = -1 and the two quotient congruences, or -1

Source: https://oeis.org/A205535
Credit: @Ciphore

The entry defines `a(n)` as the least nonnegative integer `y` such that
`Kronecker(y^2 - 4, n) = -1` and
`(x+2)^(n+1) ≡ 5 + 2y (mod n, mod x^2 - yx + 1)` and
`(x+2)^(n+1) ≡ 5 - 2y (mod n, mod x^2 + yx + 1)`,
or `-1` if no such `y` exists. (The correlated signs follow the entry's PARI code:
both congruences are required, with the sign of `y` in the quadratic modulus opposite
to the sign of `2y` in the right-hand side; the search is over `0 ≤ y ≤ n`.)

The congruence `(mod n, mod f)` is the standard double modulus: equality in the ring
`(ℤ/nℤ)[x]/(f)`. Since `f` is monic, this is equality of `modByMonic` remainders in
`(ZMod n)[X]`; as the right-hand sides are constants of degree `< 2`, they equal their
own remainders.

Formalizes P. Underwood's "4.X Selfridge Conjecture" referenced in the entry.
The entry's comment says `a(n) = -1` iff `n > 5` is prime, but that reading is
contradicted by the entry's own data: `a(7) = a(11) = 0` with `7, 11` prime, and the
comment's remark that `n = 5` is the only prime with `a(n) ≥ 0` is likewise refuted by
`a(2) = 1, a(3) = 0`. The data instead satisfies, for every `2 ≤ n ≤ 20` (checked here),
the exactness of the primality test: `a(n) = -1` if and only if `n` is composite.
That is the standard reading of the Selfridge conjecture — the test admits no composite
pseudoprime — and it is the statement formalized below, for `n ≥ 2` (the search is
degenerate for `n < 2`, giving `a(0) = a(1) = -1`).
-/

namespace OMA.S_oeis_a205535

open Polynomial

/-- The test on `y` for the input `n`: the Kronecker condition and the two quotient
congruences, expressed as remainder equalities in `(ZMod n)[X]`. -/
def test (n y : ℕ) : Prop :=
  jacobiSym ((y : ℤ) ^ 2 - 4) n = -1 ∧
    ((X + 2 : (ZMod n)[X]) ^ (n + 1)) %ₘ (X ^ 2 - C (y : ZMod n) * X + 1) = C (5 + 2 * (y : ZMod n)) ∧
    ((X + 2 : (ZMod n)[X]) ^ (n + 1)) %ₘ (X ^ 2 + C (y : ZMod n) * X + 1) = C (5 - 2 * (y : ZMod n))

/-- `a(n)`: the least `y ≤ n` passing the test, or `-1` if there is none. -/
noncomputable def a (n : ℕ) : ℤ :=
  letI := Classical.propDecidable
  if h : ∃ y : ℕ, y ≤ n ∧ test n y then (Nat.find h : ℤ) else -1

/-- Underwood's Selfridge conjecture, in the reading consistent with the entry's data:
for `n ≥ 2`, `a(n) = -1` if and only if `n` is not prime — the primality test is exact,
i.e. no composite admits a passing `y`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (a n = -1 ↔ ¬n.Prime) := by
  sorry

end OMA.S_oeis_a205535
