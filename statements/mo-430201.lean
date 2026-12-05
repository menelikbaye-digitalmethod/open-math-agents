import Mathlib

/-!
# Optimal prefix-free code design

Source: https://mathoverflow.net/questions/430201

Given the occurrence counts of the distinct symbols in a nonempty message, find a binary
prefix-free code minimizing the product of the total zero and one counts divided by their sum.

`main` gives a finite search for an optimal code. With `n` distinct symbols, it suffices to
compare prefix-free assignments of nonempty words of length at most `max 1 (n - 1)`. A disproof would
give a message whose optimization cannot be solved by this search.

## Formalization notes

* The symbols are indexed by `Fin n`. Each symbol occurs a positive number of times.
  The order of occurrences has no effect on either bit count.
* A word is a list of Booleans. The counts weight each word by its symbol's occurrence
  count. Prefix-freeness compares distinct symbols and excludes duplicate words.
* Words are nonempty. An empty word would prevent any other symbol from having a word.
  For a single symbol, an empty word would make the source objective undefined.
* The objective is rational, so candidates can be compared exactly.
-/

namespace OMA.S_mo_430201

def IsCode {n : ℕ} (code : Fin n → List Bool) : Prop :=
  (∀ i, code i ≠ []) ∧ ∀ i j, code i <+: code j → i = j

def bitTotal {n : ℕ} (p : Fin n → ℕ) (code : Fin n → List Bool) (bit : Bool) : ℕ :=
  ∑ i, p i * (code i).count bit

def cost {n : ℕ} (p : Fin n → ℕ) (code : Fin n → List Bool) : ℚ :=
  let zero : ℚ := bitTotal p code false
  let one : ℚ := bitTotal p code true
  zero * one / (zero + one)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (p : Fin n → ℕ), (∀ i, 0 < p i) →
    ∃ code : Fin n → List Bool, IsCode code ∧ (∀ i, (code i).length ≤ max 1 (n - 1)) ∧
      ∀ other : Fin n → List Bool, IsCode other → cost p code ≤ cost p other := by
  sorry

end OMA.S_mo_430201
