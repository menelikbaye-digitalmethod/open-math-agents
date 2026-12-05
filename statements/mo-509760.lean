import Mathlib

/-!
# Do finitely generated perfect-by-nilpotent groups almost split?

Source: https://mathoverflow.net/questions/509760

We express the Hirsch length bound by a subnormal series with cyclic factors
in a finite-index nilpotent subgroup. Hirsch length counts the infinite factors.
The semidirect product in the conclusion is expressed internally by a perfect
normal subgroup and a complement in a quotient of a finite-index subgroup.
-/

namespace OMA.S_mo_509760

/-- A polycyclic series with at most `h` infinite cyclic factors. -/
def HirschLengthAtMost (G : Type*) [Group G] (h : ℕ) : Prop :=
  ∃ (length : ℕ) (S : ℕ → Subgroup G), S 0 = ⊥ ∧ S length = ⊤ ∧
    (∀ i < length, S i ≤ S (i + 1) ∧ ((S i).subgroupOf (S (i + 1))).Normal ∧
      ∃ g ∈ S (i + 1), S (i + 1) = S i ⊔ Subgroup.zpowers g) ∧
    (Finset.range length |>.filter (fun i => (S i).relIndex (S (i + 1)) = 0)).card ≤ h

def VirtuallyNilpotentWithHirschBound (G : Type*) [Group G] (h : ℕ) : Prop :=
  ∃ F : Subgroup G, F.FiniteIndex ∧ Group.IsNilpotent F ∧ HirschLengthAtMost F h

/-- A group with an infinite perfect normal subgroup that has a complement. -/
def HasSplitInfinitePerfectSubgroup (G : Type*) [Group G] : Prop :=
  ∃ K L : Subgroup G, K.Normal ∧ Infinite K ∧ Group.IsPerfect K ∧ K.IsComplement' L

theorem main : ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G] (h : ℕ),
    (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      VirtuallyNilpotentWithHirschBound (G ⧸ N) h) →
    (∃ K : Subgroup G, K.Normal ∧ Infinite K ∧ Group.IsPerfect K) →
    ∃ F : Subgroup G, F.FiniteIndex ∧
      ∃ (N : Subgroup F) (normal : N.Normal),
        letI := normal
        HasSplitInfinitePerfectSubgroup (F ⧸ N) := by
  sorry

end OMA.S_mo_509760
