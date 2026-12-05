import Mathlib

/-!
# The self-describing sequence A263563 is a permutation of the positive integers

Source: https://oeis.org/A263563
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Read the sequence as a string of decimal digits; `a(n)` can be read starting at position `n`
(ignoring leading zeros). A263563 is the lexicographically earliest sequence of distinct terms
with this property. Conjecture: it is a permutation of the positive integers.

Conventions:
* Terms are positive and distinct. `b k = a(k+1)`; `start k = 1 + Σ_{i<k} len(b i)` is the
  position (1-based) of the first digit of `b k` in the digit string `D`, and `D` is the
  concatenation of the big-endian decimal expansions.
* "`a(n)` can be read from position `n` ignoring leading zeros": for some `j ≥ 0` the digits at
  positions `n, …, n+j-1` are `0` and those from `n+j` spell `a(n)`.
* Lexicographically earliest: no sequence with the property is lexicographically smaller.
  `main` states that every sequence that is lexicographically earliest is onto the positive
  integers (the property is uniquely satisfied by A263563 if a minimum exists).
-/

namespace OMA.S_oeis_a263563

/-- Big-endian decimal digits. -/
def digs (m : ℕ) : List ℕ := (Nat.digits 10 m).reverse

/-- Position of the first digit of `b k`. -/
def start (b : ℕ → ℕ) (k : ℕ) : ℕ := 1 + ∑ i ∈ Finset.range k, (digs (b i)).length

/-- The self-describing property, for `b k = a(k+1)`. -/
def SelfDescribing (b : ℕ → ℕ) : Prop :=
  (∀ k, 0 < b k) ∧ Function.Injective b ∧
  ∃ D : ℕ → ℕ,
    (∀ k i, i < (digs (b k)).length → D (start b k + i) = (digs (b k)).getD i 0) ∧
    ∀ k, ∃ j, (∀ t < j, D (k + 1 + t) = 0) ∧
      ∀ i < (digs (b k)).length, D (k + 1 + j + i) = (digs (b k)).getD i 0

/-- Strict lexicographic order on sequences. -/
def LexLt (c b : ℕ → ℕ) : Prop := ∃ k, (∀ i < k, c i = b i) ∧ c k < b k

theorem main :
    ∀ b : ℕ → ℕ, SelfDescribing b → (∀ c, SelfDescribing c → ¬ LexLt c b) →
      ∀ m : ℕ, 0 < m → ∃ k, b k = m := by
  sorry

end OMA.S_oeis_a263563
