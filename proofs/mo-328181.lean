import OMAStatements.S_mo_328181
import Mathlib

open Set Topology OMA.S_mo_328181

theorem OMA.solution : type_of% @OMA.S_mo_328181.main := by
  intro α ha n X _ q hq hf U hU he V ⟨e⟩
  let π := QuotientAddGroup.mk' (periods α)
  have hπ : IsQuotientMap π := QuotientAddGroup.isQuotientMap_mk _
  have hd : Dense (periods α : Set ℝ) := dense_addSubgroupClosure_pair_iff.2 (by simpa using ha)
  have hall {W : Set (Torus α)} (hW : IsOpen W) (hne : W.Nonempty) : W = univ := by
    obtain ⟨a, haW⟩ := hne; obtain ⟨t, rfl⟩ := hπ.surjective a
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := hπ.surjective y
    obtain ⟨z, hz, hxz⟩ := hd.exists_mem_open ((hπ.continuous.isOpen_preimage _ hW).preimage (continuous_const.sub continuous_id))
      ⟨x - t, by change π (x - (x - t)) ∈ W; simpa using haW⟩
    change π (x - z) ∈ W at hxz
    rwa [map_sub, show π z = 0 from (QuotientAddGroup.eq_zero_iff z).2 hz, sub_zero] at hxz
  have : T1Space X := ⟨fun x => hq.isClosed_preimage.1 (hf x).isClosed⟩
  have : T1Space U := e.isEmbedding.t1Space
  let f : ℤ × ℤ →+ ℝ :=
    { toFun := fun p => p.1 + p.2 * α
      map_zero' := by simp
      map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring }
  have hc : (periods α : Set ℝ).Countable := (countable_range f).mono <| (AddSubgroup.closure_le f.range).2 <| by
    rintro _ (rfl | rfl) <;> [exact ⟨(0, 1), by simp [f]⟩; exact ⟨(1, 0), by simp [f]⟩]
  have ⟨t, ht⟩ : ∃ t, t ∉ periods α := by_contra fun h => not_countable_univ (eq_univ_of_forall (not_exists_not.1 h) ▸ hc)
  have hU1 := hall hU he
  let x' : U := ⟨0, by simp [hU1]⟩
  let y' : U := ⟨t, by simp [hU1]⟩
  have hne' : y' ≠ x' := fun h => ht ((QuotientAddGroup.eq_zero_iff t).1 (congrArg Subtype.val h))
  have hW1 := hall (hU.isOpenMap_subtype_val _ (isClosed_singleton (x := x')).isOpen_compl) ⟨t, y', hne', rfl⟩
  obtain ⟨z, hz, hzv⟩ := show (0 : Torus α) ∈ Subtype.val '' ({x'}ᶜ : Set U) by simp [hW1]
  exact hz (Subtype.ext hzv)
