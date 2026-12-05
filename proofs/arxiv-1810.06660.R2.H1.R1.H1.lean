import OMAReductions.R_arxiv_1810_06660_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_1810_06660_R2_H1_R1.H1 := by
  intro n k d G inst hk hreg f S hem
  classical
  let o := f.symm 0
  have hz : f o = 0 := f.apply_symm_apply _
  have hN (v : Fin n) : v ∈ G.neighborFinset o ↔ f v ∈ S := by
    rw [G.mem_neighborFinset,hem,hz,zero_add]
  let eqv : ↥(G.neighborFinset o) ≃ ↥S :=
    { toFun := fun v => ⟨f v, (hN v).mp v.property⟩
      invFun := fun s => ⟨f.symm s, (hN _).mpr (by simpa using s.property)⟩
      left_inv := fun v => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun s => Subtype.ext (f.apply_symm_apply _) }
  have hcard : Fintype.card ↥S = k := by
    rw [← Fintype.card_congr eqv,Fintype.card_coe,G.card_neighborFinset_eq_degree,hreg.degree_eq]
  let col := Fintype.equivFinOfCardEq hcard
  let idc (s : Fin d → ZMod 2) : Fin k := if h : s ∈ S then col ⟨s,h⟩ else ⟨0,hk⟩
  apply OMA.R_arxiv_1810_06660_R2.lineGraph_colorable_of_symm_fn G k (fun u v => idc (f u + f v))
  · intro u v; rw [add_comm]
  · intro u v w huv huw hvw hc
    have hv := (hem u v).mp huv
    have hw := (hem u w).mp huw
    simp only [idc, dif_pos hv, dif_pos hw] at hc
    exact hvw (f.injective (add_left_cancel (congrArg Subtype.val (col.injective hc))))
