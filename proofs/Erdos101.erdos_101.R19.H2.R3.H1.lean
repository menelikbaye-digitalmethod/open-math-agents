import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3

open EuclideanGeometry Finset
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R3.H1 := fun S H hH => by
  let good (f : S → Fin 3) (T : Finset ℝ²) := Function.Injective fun x : {x : S // x.1 ∈ T} => f x.1
  have hsubT (T : Finset ℝ²) (hs : T ⊆ S) : Fintype.card {x : S // x.1 ∈ T} = T.card := by
    rw [← Fintype.card_coe T]
    exact Fintype.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hs x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hcnt : ∀ T ∈ H, 2 * 3 ^ S.card ≤ 9 * (univ.filter (good · T)).card := fun T hT => by
    obtain ⟨hs, h3⟩ := mem_powersetCard.1 (hH hT)
    have h3S : 3 ≤ S.card := h3 ▸ card_le_card hs
    have hcp : Fintype.card {x : S // x.1 ∈ T} = 3 := (hsubT T hs).trans h3
    have hcnp : Fintype.card {x : S // ¬ x.1 ∈ T} = S.card - 3 := by
      rw [Fintype.card_subtype_compl, hcp, Fintype.card_coe]
    have e0 : {f : S → Fin 3 // good f T} ≃
        {gh : ({x : S // x.1 ∈ T} → Fin 3) × ({x : S // ¬ x.1 ∈ T} → Fin 3) // Function.Injective gh.1} :=
      (Equiv.piEquivPiSubtypeProd (fun x : S => x.1 ∈ T) fun _ => Fin 3).subtypeEquiv fun _ => Iff.rfl
    have hc : (univ.filter (good · T)).card = 6 * 3 ^ (S.card - 3) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e0,
        Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Nat.card_prod,
        Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Nat.card_eq_fintype_card,
        Fintype.card_embedding_eq, Nat.card_eq_fintype_card, Fintype.card_fun, hcp, hcnp, Fintype.card_fin]
      rfl
    rw [hc, show 3 ^ S.card = 27 * 3 ^ (S.card - 3) by
      rw [show (27 : ℕ) = 3 ^ 3 by decide, ← pow_add]; congr 1; omega]; omega
  have hcmp : ∑ _ : S → Fin 3, 2 * H.card ≤ ∑ f : S → Fin 3, 9 * (H.filter (good f)).card := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, smul_eq_mul, ← mul_sum,
      show ∑ f : S → Fin 3, (H.filter (good f)).card = ∑ T ∈ H, (univ.filter (good · T)).card by
        simp only [card_filter]; exact sum_comm,
      mul_sum, show 3 ^ S.card * (2 * H.card) = H.card * (2 * 3 ^ S.card) by ring, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hcnt
  obtain ⟨f, -, hf⟩ := exists_le_of_sum_le univ_nonempty hcmp
  let g (p : ℝ²) : Fin 3 := if h : p ∈ S then f ⟨p, h⟩ else 0
  let Sc (i : Fin 3) := S.filter (g · = i)
  have hdisj (i j) (hij : i ≠ j) : Disjoint (Sc i) (Sc j) :=
    disjoint_left.2 fun _ h1 h2 => hij ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have hunion : Sc 0 ∪ Sc 1 ∪ Sc 2 = S := by
    ext p; simp only [Sc, mem_union, mem_filter]
    exact ⟨by rintro ((h | h) | h) <;> exact h.1, fun hp => by
      rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) (g p) with h | h | h <;> simp [hp, h]⟩
  have hinj : (H.filter (good f)).card ≤
      ((Sc 0 ×ˢ Sc 1 ×ˢ Sc 2).filter fun t => ({t.1, t.2.1, t.2.2} : Finset ℝ²) ∈ H).card := by
    have hpick : ∀ T ∈ H.filter (good f), ∃ t ∈ (Sc 0 ×ˢ Sc 1 ×ˢ Sc 2).filter
        (fun t => ({t.1, t.2.1, t.2.2} : Finset ℝ²) ∈ H), ({t.1, t.2.1, t.2.2} : Finset ℝ²) = T :=
      fun T hT => by
      obtain ⟨hTH, hg⟩ := mem_filter.1 hT
      obtain ⟨hTS, hT3⟩ := mem_powersetCard.1 (hH hTH)
      have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hg, by rw [hsubT T hTS, hT3, Fintype.card_fin]⟩
      obtain ⟨x0, hx0⟩ := hbij.2 0; obtain ⟨x1, hx1⟩ := hbij.2 1; obtain ⟨x2, hx2⟩ := hbij.2 2
      have heq : ({x0.1.1, x1.1.1, x2.1.1} : Finset ℝ²) = T := by
        ext y; simp only [mem_insert, mem_singleton]
        refine ⟨by rintro (rfl | rfl | rfl); exacts [x0.2, x1.2, x2.2], fun hy => ?_⟩
        rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) (f ⟨y, hTS hy⟩) with h | h | h
        · exact .inl (congrArg (·.1.1) (@hg ⟨⟨y, hTS hy⟩, hy⟩ x0 (h.trans hx0.symm)))
        · exact .inr (.inl (congrArg (·.1.1) (@hg ⟨⟨y, hTS hy⟩, hy⟩ x1 (h.trans hx1.symm))))
        · exact .inr (.inr (congrArg (·.1.1) (@hg ⟨⟨y, hTS hy⟩, hy⟩ x2 (h.trans hx2.symm))))
      exact ⟨(x0.1.1, x1.1.1, x2.1.1), mem_filter.2 ⟨mem_product.2
        ⟨mem_filter.2 ⟨x0.1.2, by simpa [g, x0.1.2] using hx0⟩, mem_product.2
          ⟨mem_filter.2 ⟨x1.1.2, by simpa [g, x1.1.2] using hx1⟩,
            mem_filter.2 ⟨x2.1.2, by simpa [g, x2.1.2] using hx2⟩⟩⟩, heq.symm ▸ hTH⟩, heq⟩
    choose φ hφ using hpick
    refine card_le_card_of_injOn (fun T => if h : T ∈ H.filter (good f) then φ T h else 0)
      (fun T hT => by simp only [mem_coe] at hT ⊢; rw [dif_pos hT]; exact (hφ T hT).1)
      fun T1 h1 T2 h2 he => ?_
    simp only [mem_coe] at h1 h2; dsimp only at he
    rw [dif_pos h1, dif_pos h2] at he
    rw [← (hφ T1 h1).2, ← (hφ T2 h2).2, he]
  exact ⟨Sc 0, Sc 1, Sc 2, filter_subset _ _, filter_subset _ _, filter_subset _ _,
    hunion, hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide),
    hf.trans (Nat.mul_le_mul_left 9 hinj)⟩
