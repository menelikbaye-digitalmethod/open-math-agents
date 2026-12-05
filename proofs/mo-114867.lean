import OMAStatements.S_mo_114867


theorem OMA.solution : type_of% @OMA.S_mo_114867.main := by
  intro X _ A
  constructor
  · intro H U V hU hV hAU hAV
    by_contra h
    have hsub : A ⊆ Uᶜ ∪ Vᶜ := by
      intro x hx
      by_contra hxnot
      have hxU : x ∈ U := by
        by_contra hxU
        exact hxnot (Or.inl hxU)
      have hxV : x ∈ V := by
        by_contra hxV
        exact hxnot (Or.inr hxV)
      exact h ⟨x, ⟨⟨hx, hxU⟩, hxV⟩⟩
    have hdisj := H Uᶜ Vᶜ hU.isClosed_compl hV.isClosed_compl hsub
    cases hdisj with
    | inl hAUc =>
        rcases hAU with ⟨x, hx⟩
        exact (hAUc hx.1) hx.2
    | inr hAVc =>
        rcases hAV with ⟨x, hx⟩
        exact (hAVc hx.1) hx.2
  · intro H F1 F2 hF1 hF2 hsub
    by_contra h
    have h1 : ¬ (A ⊆ F1) := fun h1 => h (Or.inl h1)
    have h2 : ¬ (A ⊆ F2) := fun h2 => h (Or.inr h2)
    have hAU : (A ∩ F1ᶜ).Nonempty := by
      by_contra hne
      apply h1
      intro x hx
      by_contra hxF1
      exact hne ⟨x, ⟨hx, hxF1⟩⟩
    have hAV : (A ∩ F2ᶜ).Nonempty := by
      by_contra hne
      apply h2
      intro x hx
      by_contra hxF2
      exact hne ⟨x, ⟨hx, hxF2⟩⟩
    have hUV := H F1ᶜ F2ᶜ hF1.isOpen_compl hF2.isOpen_compl hAU hAV
    rcases hUV with ⟨x, hx⟩
    have hxUnion : x ∈ F1 ∪ F2 := hsub hx.1.1
    cases hxUnion with
    | inl hxF1 => exact hx.1.2 hxF1
    | inr hxF2 => exact hx.2 hxF2
