import OMAStatements.S_mo_408116

-- Problem: factoring a function from a finite set to itself (MathOverflow 408116)
-- Credit: @yhay81
-- Injection: send (g, h) with g ∘ h = f₁ to (g', h), where g' agrees with g off the range of h
-- and is forced by f₂ on the range of h.

namespace OMA.P408116

open Classical in
theorem mono {S : Type} [Finite S] (f₁ f₂ : S → S) (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y) :
    Nat.card {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₁} ≤
      Nat.card {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₂} := by
  let G : ((S → S) × (S → S)) → (S → S) := fun p y =>
    if hy : ∃ x, p.2 x = y then f₂ hy.choose else p.1 y
  have hG : ∀ p : {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₁}, G p.1 ∘ p.1.2 = f₂ := by
    rintro ⟨⟨g, h⟩, hp⟩
    funext x
    have hy : ∃ x', h x' = h x := ⟨x, rfl⟩
    simp only [Function.comp, G]
    rw [dif_pos hy]
    apply hf
    have h1 := congrFun hp hy.choose
    have h2 := congrFun hp x
    simp only [Function.comp] at h1 h2
    rw [← h1, ← h2, hy.choose_spec]
  let φ : {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₁} →
      {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₂} := fun p => ⟨(G p.1, p.1.2), hG p⟩
  apply Nat.card_le_card_of_injective φ
  rintro ⟨⟨g₁, h₁⟩, hp₁⟩ ⟨⟨g₂, h₂⟩, hp₂⟩ heq
  simp only [φ, Subtype.mk.injEq, Prod.mk.injEq] at heq
  obtain ⟨hg, rfl⟩ := heq
  congr 2
  funext y
  by_cases hy : ∃ x, h₁ x = y
  · obtain ⟨x, rfl⟩ := hy
    have a := congrFun hp₁ x
    have b := congrFun hp₂ x
    simp only [Function.comp] at a b
    rw [a, b]
  · have := congrFun hg y
    simp only [G] at this
    rwa [dif_neg hy, dif_neg hy] at this

end OMA.P408116

open OMA.P408116 in
theorem OMA.solution : type_of% @OMA.S_mo_408116.main := by
  refine ⟨fun S _ f₁ f₂ h => mono f₁ f₂ h, fun S _ f c => mono f (fun _ : S => c) ?_⟩
  intro x y _
  rfl
