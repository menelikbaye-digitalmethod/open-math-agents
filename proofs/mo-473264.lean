import OMAStatements.S_mo_473264
import Mathlib

open OMA.S_mo_473264

theorem OMA.solution : type_of% @OMA.S_mo_473264.main := by
  intro μ n t j A B hA hB hcard σ hσ
  have hsymm_col : ∀ k x, x ∈ column t k → σ.symm x ∈ column t k := by
    intro k x hx
    rw [← hσ k, Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    simpa using hy
  have hcol_act : ∀ k x, x ∈ column t k → colOf (actOn σ t) x = k := by
    intro k x hx
    have hmem : σ.symm x ∈ column t k := hsymm_col k x hx
    simp only [column, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simpa [colOf, cellOf, actOn] using hmem
  have hmaps : ∀ x ∈ A ∪ B, rowOf (actOn σ t) x ∈ (column t j).image (rowOf t) := by
    intro x hx
    have hpair : (rowOf (actOn σ t) x, colOf (actOn σ t) x) ∈ μ :=
      ((actOn σ t).symm x).2
    have hmem_j : (rowOf (actOn σ t) x, j) ∈ μ := by
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rwa [hcol_act j x (hA hxA)] at hpair
      · rw [hcol_act (j + 1) x (hB hxB)] at hpair
        exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_succ j⟩) hpair
    refine Finset.mem_image.mpr ⟨t ⟨(rowOf (actOn σ t) x, j), hmem_j⟩, ?_, ?_⟩
    · rw [column, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [colOf, cellOf]⟩
    · simp only [rowOf, cellOf, Equiv.symm_apply_apply]
  have hlt : ((column t j).image (rowOf t)).card < (A ∪ B).card :=
    lt_of_le_of_lt Finset.card_image_le hcard
  exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
