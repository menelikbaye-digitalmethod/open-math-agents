import OMAStatements.S_mo_176179

namespace OMA.P176179

theorem card_hom_cyclic (K : Type) [Group K] (p k : ℕ) [Fact p.Prime]
    [Finite (K →* Multiplicative (ZMod (p ^ k)))] :
    ∃ l : ℕ, Nat.card (K →* Multiplicative (ZMod (p ^ k))) = p ^ l := by
  have hC : Nat.card (Multiplicative (ZMod (p ^ k))) = p ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hP : IsPGroup p (K →* Multiplicative (ZMod (p ^ k))) := by
    intro φ
    refine ⟨k, ?_⟩
    refine MonoidHom.ext fun x => ?_
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    have := pow_card_eq_one' (G := Multiplicative (ZMod (p ^ k))) (x := φ x)
    rwa [hC] at this
  exact IsPGroup.iff_card.1 hP

theorem card_hom_prod (K G H : Type) [Group K] [Group G] [Group H] [Finite (K →* G)]
    [Finite (K →* H)] :
    Nat.card (K →* G × H) = Nat.card (K →* G) * Nat.card (K →* H) := by
  let e : (K →* G × H) ≃ (K →* G) × (K →* H) :=
    { toFun := fun φ => ((MonoidHom.fst G H).comp φ, (MonoidHom.snd G H).comp φ)
      invFun := fun q => q.1.prod q.2
      left_inv := fun φ => by ext x <;> rfl
      right_inv := fun q => by ext x <;> rfl }
  rw [Nat.card_congr e, Nat.card_prod]

theorem card_hom_pos (K G : Type) [Group K] [Group G] [Finite (K →* G)] :
    0 < Nat.card (K →* G) := Nat.card_pos

theorem rep_mul (f : ∀ (G : Type) [Group G] [Finite G], ℕ)
    (hf : ∃ (K : Type) (_ : Group K), ∀ (G : Type) [Group G] [Finite G],
      Finite (K →* G) ∧ f G = Nat.card (K →* G))
    (G H : Type) [Group G] [Finite G] [Group H] [Finite H] :
    f (G × H) = f G * f H ∧ 0 < f (G × H) := by
  obtain ⟨K, _, hK⟩ := hf
  obtain ⟨i1, e1⟩ := hK G
  obtain ⟨i2, e2⟩ := hK H
  obtain ⟨_, e3⟩ := hK (G × H)
  rw [e1, e2, e3]
  exact ⟨card_hom_prod K G H, card_hom_pos K (G × H)⟩

end OMA.P176179

open OMA.P176179 in
theorem OMA.solution : type_of% @OMA.S_mo_176179.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf p k _ _
    obtain ⟨f₁, f₂, ⟨K₁, _, h₁⟩, ⟨K₂, _, h₂⟩, h⟩ := hf
    obtain ⟨i1, e1⟩ := h₁ (Multiplicative (ZMod (p ^ k)))
    obtain ⟨a, ha⟩ := card_hom_cyclic K₁ p k
    have hd : f (Multiplicative (ZMod (p ^ k))) ∣ p ^ a := by
      rw [← ha, ← e1, ← h]
      exact dvd_mul_right _ _
    obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hd
    exact ⟨l, hl⟩
  · intro f hf G H _ _ _ _ i hi
    obtain ⟨K, _, hK⟩ := hf
    obtain ⟨_, e1⟩ := hK G
    obtain ⟨_, e2⟩ := hK H
    rw [e1, e2]
    apply Nat.card_le_card_of_injective (fun φ : K →* G => i.comp φ)
    intro φ ψ hφψ
    ext x
    apply hi
    exact DFunLike.congr_fun hφψ x
  · intro f hf G H _ _ _ _
    obtain ⟨f₁, f₂, r₁, r₂, h⟩ := hf
    obtain ⟨m1, _⟩ := rep_mul f₁ r₁ G H
    obtain ⟨m2, p2⟩ := rep_mul f₂ r₂ G H
    have e := h (G × H)
    rw [m1, ← h G, ← h H, m2] at e
    apply Nat.eq_of_mul_eq_mul_right (m2 ▸ p2)
    rw [e]
    ring
