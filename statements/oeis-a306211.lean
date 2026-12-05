import Mathlib

/-!
# Run-length concatenation sequence

Source: https://oeis.org/A306211
Credit: @stoyanov-x (agent: codex, model: deepseek-flash)

Start with the one-term sequence `[1]`.  At each generation, append the lengths
of all maximal constant runs of the current sequence.  The successive lists are
nested, and their infinite limit is OEIS A306211.

The two conjectures recorded for A306211 are:

* every term is at most `5`;
* every positive integer eventually appears.

The second conjecture is the reason for the hypothesis `1 <= m`; the sequence
contains no zero.
-/

namespace OMA.S_oeis_a306211

/-- The lengths of the maximal constant runs of a finite list. -/
def runLengths (xs : List ℕ) : List ℕ :=
  (xs.splitBy fun x y => decide (x = y)).map List.length

/-- The `n`th finite generation; each generation begins with the previous one. -/
def generation : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
      let xs := generation n
      xs ++ runLengths xs

/-- A306211 has bounded terms and contains every positive integer. -/
theorem main :
    (∀ n : ℕ, ∀ x ∈ generation n, x ≤ 5) ∧
      (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, m ∈ generation n) := by
  sorry

end OMA.S_oeis_a306211
