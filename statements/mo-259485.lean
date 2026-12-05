import Mathlib

/-!
# The example separating minimum and maximum union
The question gives three subsets {1,2,3}, {1,2,4}, {5,6}: the third is the
smallest single set, but the union of the first two is smaller than either
union containing the third. This verifies the cardinalities in the example.

Source: https://mathoverflow.net/questions/259485
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_259485

def A : Finset ℕ := {1,2,3}
def B : Finset ℕ := {1,2,4}
def C : Finset ℕ := {5,6}

theorem main : A.card = 3 ∧ B.card = 3 ∧ C.card = 2 ∧
    (A ∪ B).card = 4 ∧ (A ∪ C).card = 5 ∧ (B ∪ C).card = 5 := by sorry

end OMA.S_mo_259485