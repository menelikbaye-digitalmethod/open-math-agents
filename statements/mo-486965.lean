import Mathlib

/-!
# Countable connected Hausdorff semitopological groups

Source: https://mathoverflow.net/questions/486965
Credit: @Aryan-Poonacha

The question says that `countable` means countably infinite. The ask stated here, quoted:
`Does there exist a countable connected Hausdorff semitopological group?`
Answer stated here: yes.
Ask left out: `Is there such a group which is also locally connected?`

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC. The answer
and the proof in this submission are its own; they are not taken from the source.

Reading choice, standard: a semitopological group is a group with a topology for which
multiplication is separately continuous, that is, every left translation and every right
translation is continuous. Continuity of inversion is not required.
-/

namespace OMA.S_mo_486965

theorem main : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    Countable G ∧ Infinite G ∧ ConnectedSpace G ∧ T2Space G ∧
      (∀ a : G, Continuous fun x : G => a * x) ∧ ∀ a : G, Continuous fun x : G => x * a := by
  sorry

end OMA.S_mo_486965
