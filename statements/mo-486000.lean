import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Nat.Prime.Defs

/-!
# Local points of Fermat curves

Source: https://mathoverflow.net/questions/486000.
Credit: @yhay81

The question lets `S` be the set of integers `n ≥ 3` such that Fermat's equation
`x^n + y^n = z^n` has a non-trivial solution (one with `x y z ≠ 0`) modulo every prime `p ≥ 3`,
and asks whether `S` is infinite, and whether `S` meets the irregular primes in an infinite
set.

A comment points out the extreme case `n = p - 1` for a prime `p`: then `a^n ≡ 1 (mod p)` for
every `a ≢ 0 (mod p)`, so `x^n + y^n ≡ z^n (mod p)` has no solution with `x y z ≢ 0`. In terms of
the question, `p - 1 ∉ S` for every prime `p ≥ 5`. That claim is stated here, with solutions
modulo `q` taken in `ZMod q`.

Not stated here: whether `S` is infinite, and the question about irregular primes, which remain
open in the source.
-/

namespace OMA.S_mo_486000

/-- For a prime `p ≥ 5`, the exponent `n = p - 1` does not belong to `S`: modulo the prime `p`
itself, `x^n + y^n = z^n` has no solution with `x y z ≠ 0`. -/
theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p →
    ¬ (∀ q : ℕ, q.Prime → 3 ≤ q →
      ∃ x y z : ZMod q, x * y * z ≠ 0 ∧ x ^ (p - 1) + y ^ (p - 1) = z ^ (p - 1)) := by
  sorry

end OMA.S_mo_486000
