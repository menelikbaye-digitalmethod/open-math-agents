import Mathlib

/-!
# OEIS A292348: "pri-most" numbers

Source: https://oeis.org/A292348
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

"Pri-most" numbers: the majority of bits in the binary representation of these numbers satisfy
the following: complementing this bit produces a prime number (offset 1:
`6, 7, 15, 19, 21, 23, 27, 43, …`). Example from the entry: `23 = 10111₂` and
`23 XOR {1, 2, 4, 8, 16} = {22, 21, 19, 31, 7}`, three primes versus two composites, so `23` is a
term. The entry states the conjecture: the sequence is infinite.

Conventions:
* The bits of `n ≥ 1` are its `L = Nat.log 2 n + 1` binary digits, at positions `i < L`;
  complementing bit `i` gives `n XOR 2^i` (Mathlib's `Nat.xor`, written `^^^`).
* The majority of bits means more than half: twice the number of positions `i < L` with
  `n XOR 2^i` prime exceeds `L`.
-/

namespace OMA.S_oeis_a292348

/-- The number of binary digits of `n` (for `n ≥ 1`). -/
def bitLength (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

/-- `n` is pri-most: complementing a majority of its bits gives a prime. -/
def IsPriMost (n : ℕ) : Prop :=
  1 ≤ n ∧
    bitLength n < 2 * ((Finset.range (bitLength n)).filter fun i => (n ^^^ 2 ^ i).Prime).card

/-- The conjecture stated in the entry: there are infinitely many pri-most numbers. -/
theorem main : {n : ℕ | IsPriMost n}.Infinite := by
  sorry

end OMA.S_oeis_a292348
