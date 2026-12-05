import Mathlib

/-!
# A347225: lesser of twin primes that are both half-period primes

Source: https://oeis.org/A347225
Credit: @gaudinfrederic

Definition (OEIS): lesser of twin primes (A001359) being both
half-period primes (A097443) — equivalently the twin primes `p, p+2`
whose repetend periods differ by `1`, i.e. `p` is the lesser of a twin
prime pair and both `p` and `p+2` are half-period primes (the period
of `1/q` in base `10` equals `(q - 1)/2`).

Conjecture (verbatim in the comments of A347225): the twin primes
conjecture being true should imply that this sequence is infinite.

## Encoding

* `ordBase10 q` is the multiplicative order of `10` modulo `q`
  (`sInf ∅ = 0` when `gcd(10, q) ≠ 1`, which is harmless here).
* `halfPer q` is the A097443 predicate: order of `10` mod `q` equals
  `(q - 1)/2`.
-/

namespace OMA.S_oeis_a347225

/-- The multiplicative order of `10` modulo `q`: the least `e ≥ 1`
with `10^e ≡ 1 (mod q)` (`0` when `gcd(10, q) ≠ 1`). -/
noncomputable def ordBase10 (q : ℕ) : ℕ :=
  sInf {e : ℕ | 1 ≤ e ∧ 10 ^ e % q = 1 % q}

/-- The half-period primes predicate (A097443): the period of `1/q`
equals `(q - 1)/2`. -/
def halfPer (q : ℕ) : Prop := ordBase10 q = (q - 1) / 2

/-- The conjecture of A347225: if the twin primes are infinite (twin
prime conjecture), then so are the lesser twin primes `p` such that
both `p` and `p + 2` are half-period primes. -/
theorem main :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite →
      {p : ℕ | p.Prime ∧ (p + 2).Prime ∧
        halfPer p ∧ halfPer (p + 2)}.Infinite := by
  sorry

end OMA.S_oeis_a347225
