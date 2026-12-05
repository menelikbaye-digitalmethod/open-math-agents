import Mathlib

/-!
# Outer automorphisms of direct product of residually finite groups

Source: https://mathoverflow.net/questions/185866 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `A, B` be finitely generated residually finite groups such that `Out(A)` and
`Out(B)` are residually finite. Is `Out(A × B)` residually finite? (The asker observes that this
holds when `A` and `B` are conjugacy separable with Grossman's property A, and asks about the
general case.) The question has no answer on the source page.

`main` states the affirmative answer; a disproof would answer no.

Formalization notes.
* A group is residually finite when every non-identity element lies outside some normal subgroup
  of finite index.
* `Out(G) = Aut(G) / Inn(G)`, where `Inn(G)` is the range of `MulAut.conj`. Residual finiteness of
  this quotient is stated without forming the quotient: every automorphism that is not inner lies
  outside some normal finite-index subgroup of `Aut(G)` containing `Inn(G)`. Normal finite-index
  subgroups of the quotient correspond exactly to such subgroups, so this is the same condition.
* The follow-up part of the question (which conditions are necessary if the answer is no) is not
  formalized.
-/

namespace OMA.S_mo_185866

/-- `G` is residually finite. -/
def ResiduallyFinite (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N

/-- `Out(G) = Aut(G) / Inn(G)` is residually finite. -/
def OutResiduallyFinite (G : Type) [Group G] : Prop :=
  ∀ φ : MulAut G, φ ∉ (MulAut.conj : G →* MulAut G).range →
    ∃ M : Subgroup (MulAut G), M.Normal ∧ M.FiniteIndex ∧
      (MulAut.conj : G →* MulAut G).range ≤ M ∧ φ ∉ M

/-- If `A`, `B` are finitely generated residually finite groups with residually finite outer
automorphism groups, then `Out(A × B)` is residually finite. -/
theorem main : ∀ (A B : Type) [Group A] [Group B], Group.FG A → Group.FG B →
    ResiduallyFinite A → ResiduallyFinite B → OutResiduallyFinite A → OutResiduallyFinite B →
    OutResiduallyFinite (A × B) := by
  sorry

end OMA.S_mo_185866
