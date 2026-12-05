import Mathlib

/-!
# Entangled permutations of a multiset: the question's examples

Source: https://mathoverflow.net/questions/71022
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

A word `w` (a list of numbers) is entangled if it cannot be written as `w = u ++ v` with `u`, `v`
nonempty and with disjoint sets of letters. For the multiset `M = {1^2, 2^3, 3^4}` the question
gives four words of length 9: `122123333` and `112323332` are not entangled, while `123213332`
and `311322233` are entangled. Formalized: each of the four words is an `M`-word (letter counts
`2, 3, 4`) and has the stated status.
NOT formalized: the asked-for counting formula for the number of entangled `M`-words.
-/

namespace OMA.S_mo_71022

/-- `w` is entangled: no split `w = u ++ v` into nonempty parts with disjoint letter sets. -/
def Entangled (w : List ℕ) : Prop :=
  ∀ u v : List ℕ, u ≠ [] → v ≠ [] → w = u ++ v → ¬ List.Disjoint u v

/-- `w` is a permutation of the multiset `{1^a, 2^b, 3^c}`. -/
def IsWord (a b c : ℕ) (w : List ℕ) : Prop :=
  w.count 1 = a ∧ w.count 2 = b ∧ w.count 3 = c ∧ ∀ x ∈ w, x = 1 ∨ x = 2 ∨ x = 3

theorem main :
    (IsWord 2 3 4 [1, 2, 2, 1, 2, 3, 3, 3, 3] ∧ ¬ Entangled [1, 2, 2, 1, 2, 3, 3, 3, 3]) ∧
    (IsWord 2 3 4 [1, 1, 2, 3, 2, 3, 3, 3, 2] ∧ ¬ Entangled [1, 1, 2, 3, 2, 3, 3, 3, 2]) ∧
    (IsWord 2 3 4 [1, 2, 3, 2, 1, 3, 3, 3, 2] ∧ Entangled [1, 2, 3, 2, 1, 3, 3, 3, 2]) ∧
    (IsWord 2 3 4 [3, 1, 1, 3, 2, 2, 2, 3, 3] ∧ Entangled [3, 1, 1, 3, 2, 2, 2, 3, 3]) := by
  sorry

end OMA.S_mo_71022
