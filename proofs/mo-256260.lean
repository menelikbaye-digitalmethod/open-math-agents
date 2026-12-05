import OMAStatements.S_mo_256260
import Mathlib

namespace OMA.P_mo_256260

lemma exists_smaller {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [Nontrivial Γ₀ˣ] (r : Γ₀ˣ) : ∃ r' : Γ₀ˣ, (r' : Γ₀) < (r : Γ₀) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ₀ˣ)
  rcases lt_or_gt_of_ne hg with h | h
  · refine ⟨r * g, ?_⟩
    have : r * g < r := mul_lt_of_lt_one_right' r h
    exact Units.val_lt_val.2 this
  · refine ⟨r * g⁻¹, ?_⟩
    have h' : g⁻¹ < 1 := inv_lt_one'.2 h
    have : r * g⁻¹ < r := mul_lt_of_lt_one_right' r h'
    exact Units.val_lt_val.2 this

lemma tri {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (x a b : K) : v (x - a) ≤ max (v (x - b)) (v (b - a)) := by
  have h : x - a = (x - b) + (b - a) := by ring
  rw [h]
  exact v.map_add _ _

lemma open_of {X : Type*} (g : Set (Set X)) (s : Set X)
    (h : ∀ x ∈ s, ∃ t ∈ g, x ∈ t ∧ t ⊆ s) :
    @IsOpen X (TopologicalSpace.generateFrom g) s := by
  let _ : TopologicalSpace X := TopologicalSpace.generateFrom g
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨t, ht, hxt, hts⟩ := h x hx
  exact ⟨t, hts, TopologicalSpace.isOpen_generateFrom_of_mem ht, hxt⟩

end OMA.P_mo_256260

theorem OMA.solution : type_of% @OMA.S_mo_256260.main := by
  intro K Γ₀ _ _ _ v
  apply le_antisymm
  · apply le_generateFrom
    rintro U ⟨a, r, rfl⟩
    refine OMA.P_mo_256260.open_of _ _ ?_
    intro b hb
    refine ⟨{x : K | v (x - b) < (r : Γ₀)}, ⟨b, r, rfl⟩, ?_, ?_⟩
    · simp
    · intro x hx
      exact (OMA.P_mo_256260.tri v x a b).trans (max_le hx.le hb)
  · apply le_generateFrom
    rintro U ⟨a, r, rfl⟩
    refine OMA.P_mo_256260.open_of _ _ ?_
    intro b hb
    obtain ⟨r', hr'⟩ := OMA.P_mo_256260.exists_smaller r
    refine ⟨{x : K | v (x - b) ≤ (r' : Γ₀)}, ⟨b, r', rfl⟩, ?_, ?_⟩
    · simp
    · intro x hx
      exact lt_of_le_of_lt (OMA.P_mo_256260.tri v x a b) (max_lt (lt_of_le_of_lt hx hr') hb)
