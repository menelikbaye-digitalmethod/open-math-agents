import Mathlib

/-! Source: https://mathoverflow.net/questions/268857 -/

namespace OMA.S_mo_268857

open Set

def CoreCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (U : Set X), IsOpen U → ∀ x ∈ U,
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ (ι : Type) (W : ι → Set X), Directed (· ⊆ ·) W → (∀ n, IsOpen (W n)) →
        U ⊆ ⋃ n, W n → ∃ n, V ⊆ W n

abbrev cocountable (X : Type*) : TopologicalSpace X where
  IsOpen s := s = ∅ ∨ sᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter := by
    rintro s t (rfl | hs) (rfl | ht)
    · simp
    · simp
    · simp
    · exact Or.inr (by simpa only [compl_inter] using hs.union ht)
  isOpen_sUnion := by
    intro S h
    by_cases hS : ∃ t ∈ S, t ≠ ∅
    · obtain ⟨t, ht, hne⟩ := hS
      exact Or.inr (((h t ht).resolve_left hne).mono (compl_subset_compl.mpr (subset_sUnion_of_mem ht)))
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hx
      exact hS ⟨t, ht, Set.nonempty_iff_ne_empty.mp ⟨x, hxt⟩⟩

def HausdorffExponentials (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type*) [TopologicalSpace Y] [T2Space Y],
    ∃ ev : C(Y × X, Y), ∀ (Z : Type*) [TopologicalSpace Z],
      ∀ f : C(Z × X, Y), ∃! g : C(Z, Y), ∀ z x, ev (g z, x) = f (z, x)

/-- Every Hausdorff space admits an exponential by an irreducible space, given by the Hausdorff space itself. The cocountable real line shows this can hold without core compactness. -/
theorem main : (∀ (X : Type*) [TopologicalSpace X] [IrreducibleSpace X], HausdorffExponentials X) ∧
  (@HausdorffExponentials ℝ (cocountable ℝ) ∧ ¬ @CoreCompact ℝ (cocountable ℝ)) := by sorry

end OMA.S_mo_268857
