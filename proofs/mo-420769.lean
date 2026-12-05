import OMAStatements.S_mo_420769
import Mathlib

open OMA.S_mo_420769

theorem OMA.solution : type_of% @OMA.S_mo_420769.main := by
  intro T _ U D M S _ _ _ _ _ _ _ _ _ _ _ _ hn i p j q hi hip hp hj hjq hq
  have hqi : q.comp i ≠ 0 := by
    intro hz
    have hle : i.range ≤ j.range := by
      rw [hjq]
      rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun hz x
    let f := (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp (i.codRestrict j.range (fun x => hle ⟨x,rfl⟩))
    have hfi : Function.Injective f := by
      intro x y h
      apply hi
      exact congrArg Subtype.val ((LinearEquiv.ofInjective j hj).symm.injective h)
    have hfs : Function.Surjective f := by
      rcases eq_bot_or_eq_top f.range with h|h
      · have hf := LinearMap.range_eq_bot.mp h
        obtain ⟨x,hx⟩ := exists_ne (0 : U)
        exact False.elim (hx (hfi (by simp [hf])))
      · exact LinearMap.range_eq_top.mp h
    exact hn ⟨LinearEquiv.ofBijective f ⟨hfi,hfs⟩⟩
  have hk : (q.comp i).ker = ⊥ := (eq_bot_or_eq_top (q.comp i).ker).resolve_right (fun h => hqi (LinearMap.ker_eq_top.mp h))
  have hr : (q.comp i).range = ⊤ := (eq_bot_or_eq_top (q.comp i).range).resolve_left (fun h => hqi (LinearMap.range_eq_bot.mp h))
  refine ⟨(LinearEquiv.ofBijective (p.comp j) ⟨?_,?_⟩).symm⟩
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have hm : j x ∈ i.range := by rw [hip]; exact hx
    obtain ⟨u,hu⟩ := hm
    have hju : j x ∈ q.ker := hjq ▸ j.mem_range_self x
    have hqu : u ∈ (q.comp i).ker := by change q (i u) = 0; rw [hu]; exact hju
    rw [hk, Submodule.mem_bot] at hqu
    rw [Submodule.mem_bot]
    apply hj
    rw [← hu,hqu,map_zero,map_zero]
  · intro s
    obtain ⟨m,rfl⟩ := hp s
    obtain ⟨u,hu⟩ := LinearMap.range_eq_top.mp hr (q m)
    have hm : m - i u ∈ j.range := by rw [hjq]; change q (m - i u) = 0; rw [map_sub]; exact sub_eq_zero.mpr hu.symm
    obtain ⟨x,hx⟩ := hm
    have hpu : i u ∈ p.ker := hip ▸ i.mem_range_self u
    exact ⟨x, by change p (j x) = p m; rw [hx,map_sub,show p (i u) = 0 from hpu,sub_zero]⟩
