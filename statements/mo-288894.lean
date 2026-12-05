import Mathlib

/-!
# Output-size obstruction to generating a positive fraction of distinct primes
Source: Turbo, MathOverflow 288894 (2017), https://mathoverflow.net/q/288894,
CC BY-SA 4.0; formalization: @AndrewG179.
In the standard bit-cost model each output integer is written explicitly in binary.
`digits` is the numeral length, even for zero. Every outcome of a randomized
algorithm is an output list. If the number of outputs is Ω(n^c) and running
time O(n^c), its output bits are at most a constant C times the number of outputs.
A positive fraction of distinct primes is exactly a bound of the form below by B.
We give a uniform finite cap on the list length, independent of the allowed range,
so both requested intervals are covered. This is not a word-RAM lower bound or
an obstruction to emitting a compressed description of a set of integers.
-/
namespace OMA.S_mo_288894

def digits (a : ℕ) : ℕ := Nat.log 2 a + 1

def bits (out : List ℕ) : ℕ := (out.map digits).sum

def primes (out : List ℕ) : Finset ℕ := out.toFinset.filter Nat.Prime

-- `rate` is an unbounded integer scale, e.g. the ceiling of n^c for c>0.
-- For n beyond a threshold, a successful random outcome would witness the existential.
theorem main : ∀ (rate : ℕ → ℕ), (∀ K N : ℕ, ∃ n ≥ N, K < rate n) →
    ¬ ∃ (C D B N : ℕ), ∀ n ≥ N, ∃ out : List ℕ,
      bits out ≤ C * rate n ∧ rate n ≤ D * out.length ∧ out.length ≤ B * (primes out).card := by
  sorry
end OMA.S_mo_288894
