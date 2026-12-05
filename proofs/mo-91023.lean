import OMAStatements.S_mo_91023
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_91023.main := by
  intro E A B C _ _ _ _ S T U _ _ i δ r j surface mv₁ mv₂ mv₃ R R₀ eqv bd u
  obtain ⟨e, he⟩ := surface
  have hd : ∀ x, δ x = 0 := by
    rintro ⟨m,n⟩
    simpa [map_zsmul, he] using mv₁ (m • e) n
  have hr : ∀ a, r a = 0 → a = 0 := by
    intro a ha
    obtain ⟨x,rfl⟩ := (mv₂ a).mp ha
    exact hd x
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨a,ha⟩ := (mv₃ _).mp (bd u s)
  have hs : R (a +ᵥ s) = R₀ u := by rw [eqv, ha, vsub_vadd]
  refine ⟨a +ᵥ s, hs, ?_⟩
  intro t ht
  let q := a +ᵥ s
  have h : r (t -ᵥ q) +ᵥ R q = (0 : B) +ᵥ R q := by
    rw [← eqv, vsub_vadd, zero_vadd, ht]; exact hs.symm
  have hz : t -ᵥ q = (0 : A) := hr _ ((vadd_right_cancel_iff (R q)).mp h)
  simpa [hz] using (vsub_vadd t q).symm
