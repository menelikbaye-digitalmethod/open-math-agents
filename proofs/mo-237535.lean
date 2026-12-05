import OMAStatements.S_mo_237535
import Mathlib

open OMA.S_mo_237535

theorem OMA.solution : type_of% @OMA.S_mo_237535.main := by
  classical
  intro p n _ a
  let _ : Fintype (Spaces p n) := Fintype.ofFinite _
  let _ : LocallyFiniteOrder (Spaces p n) := Fintype.toLocallyFiniteOrder
  let K := ZMod p
  let sp (s : Finset (V p n)) := Submodule.span (ZMod p) (s : Set (V p n))
  let w (s : Finset (V p n)) := ∏ x ∈ s, a x
  let fiber (k : ℕ) (W : Spaces p n) : ℂ :=
    ∑ s : Finset (V p n), if sp s = W then (if s.card = k then w s else 0) else 0
  have hsum (k : ℕ) (W : Spaces p n) : elementary a k W = ∑ U ∈ Finset.Iic W, fiber k U := by
    unfold elementary
    simp only [fiber]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.sum_ite_eq, Finset.mem_Iic]
    by_cases hs : (s : Set (V p n)) ⊆ W
    · have hl : sp s ≤ W := Submodule.span_le.mpr hs
      simp [hs,hl,w]
    · have hl : ¬sp s ≤ W := fun h => hs (Submodule.span_le.mp h)
      simp [hs,hl]
  have inv (k : ℕ) (W : Spaces p n) : invert a k W = fiber k W :=
    (IncidenceAlgebra.moebius_inversion_bot (fiber k) (elementary a k) (hsum k) W).symm
  have ind (s : Finset (V p n)) : independent s ↔ s.card = Module.finrank K (sp s) := by
    unfold independent
    rw [linearIndependent_iff_card_eq_finrank_span]
    simp [K, sp]
    rfl
  have dimV : Module.finrank K (V p n) = n := by simp [V,K]
  constructor
  · simp_rw [inv]
    change _ = ∑ W : Spaces p n, ∑ s : Finset (V p n), if sp s = W then
      (if s.card = Module.finrank K W then w s else 0) else 0
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp [ind,w]
  · rw [inv]
    apply Finset.sum_congr rfl
    intro s _
    have htop : independent s ∧ s.card = n ↔ sp s = ⊤ ∧ s.card = n := by
      constructor
      · rintro ⟨hs, hc⟩
        exact ⟨Submodule.eq_top_of_finrank_eq ((ind s).mp hs |>.symm.trans (hc.trans dimV.symm)), hc⟩
      · rintro ⟨ht, hc⟩
        refine ⟨(ind s).mpr ?_, hc⟩
        rw [ht, finrank_top, dimV, hc]
    change (if independent s ∧ s.card = n then w s else 0) =
      (if sp s = ⊤ then (if s.card = n then w s else 0) else 0)
    by_cases h : independent s ∧ s.card = n
    · obtain ⟨h1,h2⟩ := htop.mp h
      simp [h,h1]
    · have hn := mt htop.mpr h
      by_cases ht : sp s = ⊤ <;> simp_all
