import Mathlib

/-!
# Surjectivity of a greedy coprimality sequence

Source: https://oeis.org/A399681
Conjecture: Scott R. Shannon

The list after k transitions holds the first k + 1 terms, most
recent first. The comparison in nextValues uses the preceding term's
one-based position. The least admissible term has not occurred before.
-/

namespace OMA.S_oeis_a399681

def nextValues (index : ℕ) (history : List ℕ) (last : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ x ∉ history ∧
    (if last ≤ index then ¬ x.Coprime last else x.Coprime last)}

noncomputable def history : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2, 1]
  | k + 2 =>
    let seen := history (k + 1)
    sInf (nextValues (k + 2) seen (seen.headD 2)) :: seen

theorem main : ∀ x : ℕ, 0 < x → ∃ k : ℕ, (history k).headD 1 = x := by
  sorry

end OMA.S_oeis_a399681
