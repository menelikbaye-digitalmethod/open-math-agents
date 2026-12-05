import Mathlib

namespace OMA.S_mo_250290

/-- Letters are numbered from zero. Entry `i` gives the word replacing letter `i`. -/
def substitute (rules : List (List ℕ)) (word : List ℕ) : List ℕ :=
  word.flatMap fun i => rules[i]?.getD []

/-- Given a valid substitution, look for a nonempty word that is both a
prefix of an iterate of the first letter and a suffix of an iterate of the second. -/
def HasOverlap (rules : List (List ℕ)) : Prop :=
  2 ≤ rules.length ∧
  (∀ rhs ∈ rules, ∀ i ∈ rhs, i < rules.length) ∧
  ∃ (m k : ℕ) (w : List ℕ), w ≠ [] ∧
    List.IsPrefix w ((substitute rules)^[m] [0]) ∧
    List.IsSuffix w ((substitute rules)^[k] [1])

/-- MathOverflow 250290. Is the nonempty prefix–suffix overlap problem for
two independently iterated letters decidable by a uniform algorithm? -/
theorem main : ComputablePred HasOverlap := by
  sorry

end OMA.S_mo_250290
