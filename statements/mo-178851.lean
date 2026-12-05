import Mathlib

/-!
# Homology groups of Noetherian groups

Source: https://mathoverflow.net/questions/178851 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `G` be a Noetherian group. Is `H_n(G, Z)` finitely generated? (The asker adds:
do we know this even for the special cases `n = 2, 3`?) The question has no answer on the source
page.

`main` states the affirmative answer for every `n`; a disproof would answer no.

Formalization notes.
* A Noetherian group is a group satisfying the maximal condition on subgroups, equivalently a
  group all of whose subgroups are finitely generated; the latter form is used (`Subgroup.FG`).
* `H_n(G, Z)` is group homology with coefficients in the trivial module `ℤ`, Mathlib's
  `groupHomology (Rep.trivial ℤ G ℤ) n`; finitely generated means finitely generated as an abelian
  group, that is `Module.Finite ℤ`.
* The statement is for all `n`, including the trivially true cases `n = 0` (the group `ℤ`) and
  `n = 1` (the abelianization of a finitely generated group).
-/

namespace OMA.S_mo_178851

/-- Every integral homology group of a Noetherian group is finitely generated. -/
theorem main : ∀ (G : Type) [Group G], (∀ H : Subgroup G, H.FG) →
    ∀ n : ℕ, Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) n) := by
  sorry

end OMA.S_mo_178851
