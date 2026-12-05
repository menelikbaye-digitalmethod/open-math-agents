import OMAStatements.S_mo_431664

open OMA.S_mo_431664
open scoped ContDiff Manifold Topology

theorem OMA.solution : type_of% @OMA.S_mo_431664.main := by
  intro n M _ _ _ _ _ H a ha _ hda
  obtain ⟨b, u, v, _, _, hu, htype, _, _, _, hdu⟩ :=
    H.2 1 0 1 rfl a ha hda
  refine ⟨u, 0, hu, htype, ⟨fun _ => contDiffOn_const, ?_⟩, ?_, ?_⟩
  · intro x y t hx hy w
    rfl
  · intro x t ht z w
    simp
  · rw [add_zero]
    intro x t ht
    have hd := hdu x ht
    change extDeriv (u x) t = -extDeriv (a x) t at hd
    change extDeriv (a x + u x) t = 0
    have hn := (chartAt (Model n) x).open_target.mem_nhds ht
    rw [extDeriv_add (((ha.1 x).differentiableOn (by simp) t ht).differentiableAt hn)
      (((hu.1 x).differentiableOn (by simp) t ht).differentiableAt hn), hd, add_neg_cancel]
