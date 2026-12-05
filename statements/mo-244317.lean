import Mathlib

/-!
# Chowla's construction of primes having least quadratic non-residue >> log p

Source: https://mathoverflow.net/questions/244317
Credit: @zarnab222-dev

The construction in the question takes a prime p with p = 1 (mod 8) and p = 1 (mod r) for the consecutive odd primes
r below y, and asserts: for this prime all numbers less than y are quadratic residues, since p = 1 (mod 8) gives
(a/p) = (p/a). This states that assertion for every prime p and every bound y: if p = 1 (mod 8) and p = 1 (mod r)
for every odd prime r < y, then every natural number a < y is a square modulo p (IsSquare in ZMod p).
-/

namespace OMA.S_mo_244317

theorem main : ∀ p y : ℕ, p.Prime → p % 8 = 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r < y → p % r = 1) →
    ∀ a : ℕ, a < y → IsSquare ((a : ℕ) : ZMod p) := by
  sorry

end OMA.S_mo_244317
