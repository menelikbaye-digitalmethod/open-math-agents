import OMAStatements.S_mo_52552
import Mathlib

/-!
# Reduction of mo-52552 (finite groups with vanishing low-degree integral homology)

`H₁(G; ℤ) ≅ Gᵃᵇ`, so a finite group with `H₁(G; ℤ) = 0` is perfect. A solvable perfect group is
trivial (its derived series is constant at `G` and reaches `⊥`). `H1` is this solvable case, which
already needs only `i = 1`.

`H2` is the remaining case: a uniform bound `N` that rules out every non-solvable finite group with
`H_i(G; ℤ) = 0` for `1 ≤ i ≤ N`. Such a group is perfect and non-solvable, so this is the source
question for perfect groups (superperfect groups such as `SL(2,5)` show that `N = 2` is not
enough); it carries the whole content of the question.
-/

namespace OMA.R_mo_52552_R1

/-- Solvable finite groups with `H₁(G; ℤ) = 0` are trivial. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) 1) → Subsingleton G

/-- The open case: a uniform `N` for non-solvable finite groups. -/
def H2 : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G →
    (∀ i : ℕ, 1 ≤ i → i ≤ N → Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) i)) →
      Subsingleton G

theorem main : H1 → H2 → type_of% @OMA.S_mo_52552.main := by
  intro h1 h2
  obtain ⟨N, hN, h⟩ := h2
  refine ⟨N, hN, fun G _ _ hG => ?_⟩
  by_cases hs : Group.IsSolvable G
  · exact h1 G hs (hG 1 le_rfl hN)
  · exact h G hs hG

end OMA.R_mo_52552_R1
