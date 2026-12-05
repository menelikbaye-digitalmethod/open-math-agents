import Mathlib

/-!
# OEIS A397340: consecutive terms are never coprime

Source: https://oeis.org/A397340
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

A397340 is the lexicographically earliest sequence of distinct squarefree composite numbers
such that, for any prime `p`, any run of consecutive multiples of `p` has length exactly `2`
(`6, 30, 35, 14, 10, 15, 21, 70, 110, 33, …`). Conjecture: `a(n+1)` is never coprime to
`a(n)` (checked for `n ≤ 2^20` in the entry).

Conventions:
* The sequence is indexed from `0` here: `a 0, a 1, …` are the OEIS terms `a(1), a(2), …`.
* "Squarefree composite": `Squarefree m`, `1 < m` and `¬ m.Prime`.
* A run of consecutive multiples of `p` is a maximal block of consecutive indices whose terms
  are divisible by `p`. All such runs have length exactly `2` iff every term divisible by `p`
  has exactly one neighbour (the previous term, if any, or the next term) divisible by `p`;
  this is how `RunsOfTwo` states it.
* `Valid a`: distinct terms, all squarefree composite, and `RunsOfTwo` for every prime.
  "Lexicographically earliest" means: `a` is valid, and for every valid `b` and every `n`, if
  `b` agrees with `a` before `n` then `a n ≤ b n`. Such an `a` is unique.
-/

namespace OMA.S_oeis_a397340

/-- Every term divisible by `p` has exactly one neighbour divisible by `p`, i.e. all runs of
consecutive multiples of `p` have length exactly `2`. -/
def RunsOfTwo (a : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ n : ℕ, p ∣ a n → ((n ≠ 0 ∧ p ∣ a (n - 1)) ↔ ¬ p ∣ a (n + 1))

/-- Distinct squarefree composite terms, with all runs of multiples of every prime of
length `2`. -/
def Valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ (∀ n, Squarefree (a n) ∧ 1 < a n ∧ ¬ (a n).Prime) ∧
    ∀ p : ℕ, p.Prime → RunsOfTwo a p

/-- `a` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b : ℕ → ℕ, Valid b → ∀ n, (∀ i < n, b i = a i) → a n ≤ b n

/-- In A397340 no two consecutive terms are coprime. -/
theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ n : ℕ, ¬ Nat.Coprime (a n) (a (n + 1)) := by
  sorry

end OMA.S_oeis_a397340
