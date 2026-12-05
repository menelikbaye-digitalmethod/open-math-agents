import OMAStatements.S_mo_443065
import Mathlib
open OMA.S_mo_443065 OMA.S_mo_443065.Modal
private theorem accessWF (T : SetLang.Theory) :
    WellFounded (fun t s : World T => Access s t) :=
  InvImage.wf Subtype.val ZFSet.mem_wf
private theorem accessTrans {T : SetLang.Theory} {s t r : World T}
    (hst : Access s t) (htr : Access t r) : Access s r :=
  s.property.1 htr hst
theorem OMA.solution : type_of% @OMA.S_mo_443065.main := by
  classical
  intro T ν
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    induction ha with
    | impK a b => intro s ha _; exact ha
    | impS a b c => intro s h₁ h₂ ha; exact h₁ ha (h₂ ha)
    | classical a b =>
      intro s h hb
      by_contra hn
      exact h hn hb
    | normal a b => intro s hab ha t ht; exact hab t ht (ha t ht)
    | loeb a =>
      intro s h
      change ∀ t, Access s t → Holds ν a t
      intro t
      induction t using (accessWF T).induction with
      | h t ih =>
        intro ht
        apply h t ht
        intro r hr
        exact ih r hr (accessTrans ht hr)
    | mp _ _ ih₁ ih₂ => intro s; exact ih₁ s (ih₂ s)
    | nec _ ih => intro s t _; exact ih t
  · intro s
    change (∀ t, Access s t → False) ↔ ¬ ∃ t : World T, Access s t
    exact not_exists.symm
  · rintro ⟨s⟩
    have hex : ∃ t : World T, Holds ν (box bot) t := by
      induction s using (accessWF T).induction with
      | h s ih =>
        by_cases h : ∃ t, Access s t
        · obtain ⟨t, ht⟩ := h
          exact ih t ht
        · exact ⟨s, fun t ht => h ⟨t, ht⟩⟩
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, ht, {x // x ∈ s.val}, membershipStructure s.val, s.property.2.1, s.property.2.2⟩
