import Mathlib

/-!
# A355039: Carmichael numbers whose number of prime factors is prime

Source: https://oeis.org/A355039
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A355039 lists the Carmichael numbers whose number of prime factors is prime:
561, 1105, 1729, 2465, 2821, 6601, 8911, 10585, 15841, 29341, 46657, 52633, ...

Open question behind the entry: is this sequence infinite? The entry records that Wright
shows it is infinite on the assumption of Heath-Brown's conjecture on the first prime in an
arithmetic progression; the statement below is the unconditional claim.

Formalization notes:
* `n` is a Carmichael number when it is composite and `a^(n-1) ≡ 1 (mod n)` for every `a`
  coprime to `n`.
* Carmichael numbers are squarefree, so their prime factors can be counted with or without
  multiplicity; `n.primeFactors.card` is used. With these definitions the terms below 420000
  are exactly the first twenty terms of the entry.
-/

namespace OMA.S_oeis_a355039

/-- `n` is a Carmichael number. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ a : ℕ, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n]

/-- Infinitely many Carmichael numbers have a prime number of prime factors. -/
theorem main : {n : ℕ | IsCarmichael n ∧ (n.primeFactors.card).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a355039
