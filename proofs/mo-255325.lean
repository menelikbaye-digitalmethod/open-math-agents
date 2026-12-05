import OMAStatements.S_mo_255325
import Mathlib

open OMA.S_mo_255325

theorem OMA.solution : type_of% @OMA.S_mo_255325.main := by
  constructor
  · intro A E B _ _ _ p q s t u ps qt qu us h
    have hqu (a : A) : q (u a) = p a := DFunLike.congr_fun qu a
    have hus (b : B) : u (s b) = t b := DFunLike.congr_fun us b
    have hqt (b : B) : q (t b) = b := DFunLike.congr_fun qt b
    constructor
    · apply (MonoidHom.ker_eq_bot_iff u).mp
      apply le_antisymm _ bot_le
      intro a ha
      have hua : u a = 1 := ha
      have hpa : a ∈ p.ker := by change p a = 1; rw [← hqu, hua, map_one]
      have hh : (⟨a,hpa⟩ : p.ker) = 1 := h.1 (by apply Subtype.ext; simpa using hua)
      exact congrArg Subtype.val hh
    · intro e
      have he : e * (t (q e))⁻¹ ∈ q.ker := by change q _ = 1; simp [hqt]
      obtain ⟨k,hk⟩ := h.2 ⟨_,he⟩
      have hk' : u k = e * (t (q e))⁻¹ := congrArg Subtype.val hk
      exact ⟨k * s (q e), by simp [map_mul, hk', hus]⟩
  · let G := Equiv.Perm (Fin 3)
    let H : Subgroup G := MulAction.stabilizer G (2 : Fin 3)
    let f := H.subtype
    refine ⟨H, G, inferInstance, inferInstance, f, ?_⟩
    intro h
    let x : G := Equiv.swap 0 1
    let y : G := Equiv.swap 1 2
    have hx : x ∈ H := by change Equiv.swap (0 : Fin 3) 1 2 = 2; decide
    have hr : x ∈ f.range := ⟨⟨x,hx⟩,rfl⟩
    have hn := Subgroup.le_normalClosure hr
    have hc := (Subgroup.normalClosure_normal (s := (f.range : Set G))).conj_mem x hn y
    obtain ⟨z,hz⟩ := h.2 ⟨_,hc⟩
    have hv : ((QuotientGroup.quotientKerEquivRange f) z : G) = y * x * y⁻¹ := congrArg Subtype.val hz
    have hm : y * x * y⁻¹ ∈ f.range := hv ▸ ((QuotientGroup.quotientKerEquivRange f) z).property
    obtain ⟨w,hw⟩ := hm
    have hh : y * x * y⁻¹ ∈ H := hw ▸ w.property
    have hn' : y * x * y⁻¹ ∉ H := by
      change ¬ ((Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) 2 = 2)
      decide
    exact hn' hh
