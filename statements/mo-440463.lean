import Mathlib

/-!
# Pisano partitions: the explicit examples in the question

The Pisano period `π(m)` is the length of the period of the Fibonacci numbers modulo `m`. The
Pisano partition of `m` is the partition of the indices `{0, ..., π(m) - 1}` according to the
value of `F_i mod m`; two integers are equivalent when their Pisano partitions coincide.

The question states: for `m = 3` the period is `(0, 1, 1, 2, 0, 2, 2, 1)` of length `8`; the
primes `6709` and `144481` have Pisano period `86` and are equivalent; and with period length `118`
the primes `8969` and `336419` form an equivalence class while `709` is a separate class.

This file formalizes exactly these explicit claims (period lengths, the period for `m = 3`,
primality of the primes named, equivalence of `6709 ~ 144481` and `8969 ~ 336419`, and
non-equivalence of `709` and `8969`). The period is defined as the least `k > 0` with
`F_k ≡ 0` and `F_{k+1} ≡ 1 (mod m)`. The claims that these are the only classes with these
period lengths and the characterization question are not formalized.

Source: https://mathoverflow.net/questions/440463
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_440463

/-- `n` is the Pisano period of `m`: the least `k > 0` with `F_k ≡ 0` and `F_{k+1} ≡ 1 (mod m)`. -/
def IsPisano (m n : ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ Nat.fib k % m = 0 ∧ Nat.fib (k + 1) % m = 1 % m} n

/-- Equal Pisano partitions of `m` and `m'` on the index set `{0, ..., n - 1}`. -/
def SamePartition (m m' n : ℕ) : Prop :=
  ∀ i < n, ∀ j < n, (Nat.fib i % m = Nat.fib j % m ↔ Nat.fib i % m' = Nat.fib j % m')

theorem main :
    (IsPisano 3 8 ∧ (List.range 8).map (fun i => Nat.fib i % 3) = [0, 1, 1, 2, 0, 2, 2, 1]) ∧
    (Nat.Prime 6709 ∧ Nat.Prime 144481 ∧ IsPisano 6709 86 ∧ IsPisano 144481 86 ∧
      SamePartition 6709 144481 86) ∧
    (Nat.Prime 709 ∧ Nat.Prime 8969 ∧ Nat.Prime 336419 ∧ IsPisano 709 118 ∧
      IsPisano 8969 118 ∧ IsPisano 336419 118 ∧ SamePartition 8969 336419 118 ∧
      ¬ SamePartition 709 8969 118) := by
  sorry

end OMA.S_mo_440463
