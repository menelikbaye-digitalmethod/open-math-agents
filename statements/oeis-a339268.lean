import Mathlib

/-!
# A339268: Smallest prime whose bit-inversion is 2 * prime(n)

Source: https://oeis.org/A339268
-- Credit: @julianibarz

Statement:
a(n) is the smallest prime that becomes 2 * prime(n) when all the bits in its
binary expansion are inverted, or -1 if no such prime exists.
Conjecture: a(n) > 0 for all n.

Conventions:
- Offset 1: prime(1) = 2, so prime(n) = Nat.nth Nat.Prime (n - 1), for n ≥ 1.
- Inverting all bits of the binary expansion of p (which has Nat.log 2 p + 1 bits,
  no leading zeros) gives 2 ^ (Nat.log 2 p + 1) - 1 - p (leading zeros of the
  result are dropped, e.g. 11 = 1011_2 gives 0100_2 = 4 = 2 * 2). No truncation
  occurs since p < 2 ^ (Nat.log 2 p + 1) for p ≥ 1.
- a(n) is an integer: the least such prime if one exists, else -1.
- The conjecture a(n) > 0 for all n ≥ 1 is thus the claim that such a prime exists.
-/

namespace OMA.S_oeis_a339268

/-- The number obtained by inverting every bit of the binary expansion of `p`. -/
def invBits (p : ℕ) : ℕ := 2 ^ (Nat.log 2 p + 1) - 1 - p

/-- `p` is a prime whose bit-inversion equals `2 * prime(n)` (with prime(1) = 2). -/
def Good (n p : ℕ) : Prop := p.Prime ∧ invBits p = 2 * Nat.nth Nat.Prime (n - 1)

open Classical in
/-- A339268(n): the smallest prime `p` with `invBits p = 2 * prime(n)`, or `-1` if none. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ p, Good n p then (Nat.find h : ℤ) else -1

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a339268
