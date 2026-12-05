import Mathlib

/-!
# Want a minimal subgroup, whose orbits cover a submanifold, that is contained in a maximal subgroup which leaves the submanifold invariant

Source: https://mathoverflow.net/questions/402775
Credit: @marcusbuffett
-/

namespace OMA.S_mo_402775

open scoped BigOperators

def preserves {G M : Type*} [Group G] [MulAction G M] (S : Set M) (H : Subgroup G) : Prop :=
  ∀ g ∈ H, ∀ x ∈ S, g • x ∈ S

def covers {G M : Type*} [Group G] [MulAction G M] (S : Set M) (H : Subgroup G) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ g ∈ H, g • x = y

/-- The largest subgroup preserving S. -/
def setStabilizer {G M : Type*} [Group G] [MulAction G M] (S : Set M) : Subgroup G where
  carrier := {g | ∀ x, g • x ∈ S ↔ x ∈ S}
  one_mem' := fun x => by simp
  mul_mem' := fun ha hb x => by rw [mul_smul, ha, hb]
  inv_mem' := fun {a} ha x => by simpa [smul_smul] using (ha (a⁻¹ • x)).symm

theorem main :
    (∀ {G M : Type*} [Group G] [MulAction G M] (S : Set M),
      preserves S (setStabilizer S : Subgroup G) ∧
      (∀ H : Subgroup G, preserves S H → H ≤ setStabilizer S) ∧
      ((∃ H : Subgroup G, preserves S H ∧ covers S H) ↔
        covers S (setStabilizer S : Subgroup G))) ∧
    (∀ {G M N : Type*} [Group G] [MulAction G M] [MulAction G N]
      (h : ∀ x y : M, ∃ g : G, g • x = y)
      (f : M → N) (hf : ∀ (g : G) (x : M), f (g • x) = g • f x) (b : N),
      ∃ H : Subgroup G, preserves (f ⁻¹' {b}) H ∧ covers (f ⁻¹' {b}) H) ∧
    (¬ ∃ H : AddSubgroup ℝ,
      (∀ g ∈ H, ∀ x ∈ Set.Ioo (0 : ℝ) 1, g + x ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∃ g ∈ H, g + x = y) := by
  sorry

end OMA.S_mo_402775
