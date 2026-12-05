import OMAStatements.S_mo_30027
import Mathlib
open OMA.S_mo_30027
theorem OMA.solution : type_of% @OMA.S_mo_30027.main := by
  classical
  intro V _ E hA hR reg a b
  obtain ⟨y, ha, h⟩ := hA a
  obtain ⟨p, hp, hpow⟩ := h a ha
  have hap : E a p := (hpow a).2 (fun _ h₁ => h₁)
  have two : ∃ d u v, E u d ∧ E v d ∧ u ≠ v := by
    by_cases he : a = p
    · subst p
      obtain ⟨t, ht, hdis⟩ := reg a ⟨a, hap⟩
      exact ⟨a, t, a, ht, hap, fun eq => hdis ⟨t, ht, eq ▸ hap⟩⟩
    · exact ⟨y, a, p, ha, hp, he⟩
  obtain ⟨d, u, v, hu, hv, huv⟩ := two
  obtain ⟨c, hc⟩ := hR d u a b
  refine ⟨c, fun t => (hc t).trans ⟨?_, ?_⟩⟩
  · rintro ⟨s, _, h | h⟩
    · exact Or.inl h.2
    · exact Or.inr h.2
  · rintro (rfl | rfl)
    · exact ⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, Or.inr ⟨huv.symm, rfl⟩⟩
