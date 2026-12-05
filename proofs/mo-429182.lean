import OMAStatements.S_mo_429182
import Mathlib

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_429182.main := by
  intro n Ω Γ₀ u H₀ ho hg hc ⟨M, hM⟩
  have hcΩ : ContinuousOn u Ω := hc.mono subset_union_left
  have hopen : IsOpen (Ω ∩ u ⁻¹' Ioi M) :=
    hcΩ.isOpen_inter_preimage ho isOpen_Ioi
  have hempty : Ω ∩ u ⁻¹' Ioi M = ∅ := hopen.eq_empty_of_measure_zero hM
  have hbΩ : MapsTo u Ω (Iic M) := by
    intro x hx
    change u x ≤ M
    by_contra! hn
    have hmem : x ∈ Ω ∩ u ⁻¹' Ioi M := ⟨hx, hn⟩
    rw [hempty] at hmem
    exact hmem
  have hbdd : BddAbove (u '' (Ω ∪ Γ₀)) := by
    refine ⟨M, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    rcases hx with hx | hx
    · exact hbΩ hx
    · have hxcl : x ∈ closure Ω := frontier_subset_closure (hg hx)
      have h := (hc x (Or.inr hx)).mono subset_union_left
      simpa only [isClosed_Iic.closure_eq, mem_Iic] using h.mem_closure hxcl hbΩ
  have hzero : (fun x : Ω => max (u x.1 - sSup (u '' (Ω ∪ Γ₀))) 0) = 0 := by
    funext x
    have hle : u x.1 ≤ sSup (u '' (Ω ∪ Γ₀)) :=
      le_csSup hbdd ⟨x.1, Or.inl x.2, rfl⟩
    simp [max_eq_right (sub_nonpos.mpr hle)]
  rw [hzero]
  exact H₀.zero_mem
