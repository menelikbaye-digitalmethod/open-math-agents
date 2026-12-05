import Mathlib

/-!
# OEIS A073761: primitive numbers n whose decimal expansion of 1/n is equidistributed

Source: https://oeis.org/A073761
Credit: Sudharsan Rajendiran

A073761 lists the primitive numbers `n` (multiples of earlier terms are excluded) such that the
repeating block of the decimal expansion of `1/n` contains each digit 0..9 equally often
(e.g. 1/61 has period 60 with 6 of each digit). Jianing Song (Jul 29 2022) stated Conjecture 1:
if `p` is a prime such that `ord(10, p)` is a multiple of 10, then `p` is a term if and only if 10 is a
primitive root modulo `p`. (His Conjecture 2, about composite terms, is not stated here.)

Conventions: we take primes `p` coprime to 10, so `1/p` is purely periodic with period
`L = ord(10, p) = orderOf (10 : ZMod p)`. The `k`-th decimal digit of `1/p` is `(10^k / p) % 10`
(natural-number division), and the repeating block is digits `k = 1..L`. For a prime `p` the
primitivity condition is automatic (its only divisor > 1 is `p` itself, and 1 is not a term), so
`p` is a term iff its block is equidistributed, i.e. each digit occurs exactly `L / 10` times.
10 is a primitive root modulo `p` iff `L = p - 1`.
-/

namespace OMA.S_oeis_a073761

/-- The period length of the decimal expansion of `1/p`: the multiplicative order of 10 mod `p`. -/
noncomputable def per (p : ℕ) : ℕ := orderOf (10 : ZMod p)

/-- The repeating block of `1/p` (digits `1..per p`) contains every digit `0..9` exactly
`per p / 10` times. -/
noncomputable def Equi (p : ℕ) : Prop :=
  ∀ d : ℕ, d < 10 →
    10 * ((Finset.Icc 1 (per p)).filter fun k => 10 ^ k / p % 10 = d).card = per p

theorem main : ∀ p : ℕ, p.Prime → Nat.Coprime p 10 → 10 ∣ per p →
    (Equi p ↔ per p = p - 1) := by
  sorry

end OMA.S_oeis_a073761
