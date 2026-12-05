import Mathlib

/-!
# Writing integers as sequences of products by 2 and integer divisions by 3

Source: https://mathoverflow.net/questions/383675
Credit: @JeremyDevs

Question (MathOverflow 383675, 2021). For any integer, we consider its decompositions into
sequences of products by `2` and integer divisions by `3`, the operations being done from left
to right; e.g. `100 = ((((((2^11)/3)/3)/3)/3) · 2^2)`, written `22222222222333322`, where `x/3`
means `⌊x/3⌋`. First question: do all numbers have such a decomposition? (Empirically all
numbers from `0` to more than `4535` have one. The further questions, on the minimal length and
the number of minimal decompositions, are open-ended and not formalized.)

The answer is yes, and `main` states it: every natural number is the value of a nonempty
sequence of operations. (Reason: `n` is obtained as `⌊2^a / 3^k⌋` as soon as
`n · 3^k ≤ 2^a < (n+1) · 3^k`, and such `a, k` exist because `log 3 / log 2` is irrational.)

Conventions:
* A decomposition is a list of booleans: `true` is the symbol `2` (multiply by `2`) and `false`
  is the symbol `3` (integer division by `3`). As in the example of the source, where the
  leading `2`s produce `2^11`, the operations are applied from left to right starting from `1`
  (`run`).
* The decomposition is required to be nonempty.
-/

namespace OMA.S_mo_383675

/-- One operation: `true` is the product by `2`, `false` is the integer division by `3`. -/
def step (x : ℕ) (b : Bool) : ℕ := if b then 2 * x else x / 3

/-- The value of a sequence of operations, carried out from left to right starting from `1`. -/
def run (l : List Bool) : ℕ := l.foldl step 1

/-- Every natural number has a decomposition into products by `2` and integer divisions
by `3`. -/
theorem main : ∀ n : ℕ, ∃ l : List Bool, l ≠ [] ∧ run l = n := by
  sorry

end OMA.S_mo_383675
