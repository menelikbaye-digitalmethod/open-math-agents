import OMAStatements.S_mo_512095
import Mathlib
open OMA.S_mo_512095

theorem OMA.solution : type_of% @OMA.S_mo_512095.main := by
  let f : I → I × ℝ := fun t => (t, t.val)
  refine ⟨fun x => (x,x), f, by fun_prop, fun _ => rfl, ?_, fun _ => ⟨Iff.rfl,Iff.rfl⟩, ?_, ?_⟩
  · exact (show Function.LeftInverse Prod.fst f from fun _ => rfl).isEmbedding continuous_fst (by dsimp [f]; fun_prop)
  · intro a _
    simp
  · rintro ⟨U,W,hU,h0,h⟩
    have hpair : f 0 ∈ U ×ˢ W := h ▸ (show f 0 ∈ Set.range f ∩ (U ×ˢ Set.univ) from ⟨⟨0,rfl⟩,h0,Set.mem_univ _⟩)
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
    let r := min (ε/2) (1/2 : ℝ)
    have hr : 0 < r := lt_min (by linarith) (by norm_num)
    have hr1 : r ≤ 1 := (min_le_right ..).trans (by norm_num)
    have hre : r < ε := (min_le_left ..).trans_lt (by linarith)
    let t : I := ⟨r,hr.le,hr1⟩
    have ht : t ∈ U := hball (by change dist r (0 : ℝ) < ε; simpa [Real.dist_eq,abs_of_pos hr] using hre)
    have hp : (t,(f 0).2) ∈ U ×ˢ W := ⟨ht,hpair.2⟩
    rw [← h] at hp
    obtain ⟨s,hs⟩ := hp.1
    have hst : s = t := congrArg Prod.fst hs
    subst s
    have hz : r = 0 := congrArg Prod.snd hs
    exact hr.ne' hz
