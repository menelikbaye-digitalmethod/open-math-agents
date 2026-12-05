import Mathlib

/-!
# Subgroup membership for finitely presented Noetherian groups

Source: https://mathoverflow.net/questions/315225/subgroup-membership-problem-for-noetherian-groups
Credit: @romechenko

The finite presentation is fixed. The inputs to the decision procedure
are a word and a finite list of subgroup generators, as specified in the
question. Words use Mathlib's signed letters for the free group.
-/

namespace OMA.S_mo_315225

abbrev Word (n : ℕ) := List (Fin n × Bool)

abbrev PresentationGroup {n : ℕ} (R : List (Word n)) :=
  PresentedGroup (FreeGroup.mk '' {w | w ∈ R})

def evaluate {n : ℕ} (R : List (Word n)) (w : Word n) : PresentationGroup R :=
  PresentedGroup.mk _ (FreeGroup.mk w)

def SubgroupMembership {n : ℕ} (R : List (Word n))
    (input : Word n × List (Word n)) : Prop :=
  evaluate R input.1 ∈ Subgroup.closure (evaluate R '' {w | w ∈ input.2})

theorem main :
    ∀ (n : ℕ) (R : List (Word n)),
      (∀ H : Subgroup (PresentationGroup R), H.FG) →
      ComputablePred (SubgroupMembership R) := by
  sorry

end OMA.S_mo_315225
