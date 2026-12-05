import Mathlib

/-! # Normal covering number and maximal cyclic subgroups

Source: https://mathoverflow.net/questions/266368
-/
namespace OMA.S_mo_266368
variable {G : Type*} [Group G]

def conjClass (H : Subgroup G) : Set (Subgroup G) :=
  Set.range fun g : G => H.map (MulAut.conj g).toMonoidHom

noncomputable def classCount (C : Set (Subgroup G)) : ℕ := (conjClass '' C).ncard

def CyclicNormalCover (C : Set (Subgroup G)) : Prop :=
  (∀ H ∈ C, H ≠ ⊤ ∧ IsCyclic H) ∧ (∀ x : G, ∃ H ∈ C, x ∈ H) ∧
    ∀ H ∈ C, conjClass H ⊆ C

def maxCyclic (G : Type*) [Group G] : Set (Subgroup G) :=
  {H | Maximal (fun K : Subgroup G => IsCyclic K) H}

theorem main : ∀ (G : Type*) [Group G] [Finite G], ¬ IsCyclic G →
    IsLeast (classCount '' {C : Set (Subgroup G) | CyclicNormalCover C})
      (classCount (maxCyclic G)) := by sorry
end OMA.S_mo_266368
