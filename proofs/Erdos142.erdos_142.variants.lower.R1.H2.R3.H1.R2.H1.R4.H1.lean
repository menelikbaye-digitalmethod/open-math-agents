import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4
open Finset

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R4.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R4
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4.H1 := by
  classical
  intro N q hN hq f hf
  have hIcard : (Icc 1 N).card = N := by simp
  have key : N * N ≤ q * (N + 2 * ((Icc 1 N ×ˢ Icc 1 N).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card) := by
    have h1 : (Icc 1 N).card =
        ∑ c ∈ range q, ((Icc 1 N).filter (fun x => f x = c)).card :=
      card_eq_sum_card_fiberwise (fun x hx => mem_range.2 (hf x hx))
    have h2 : ((Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => f p.1 = f p.2)).card =
        ∑ c ∈ range q, (((Icc 1 N ×ˢ Icc 1 N).filter
          (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => f p.1 = c)).card :=
      card_eq_sum_card_fiberwise (fun p hp => mem_range.2
        (hf p.1 (mem_product.1 (mem_filter.1 hp).1).1))
    have h3 : ∀ c, (((Icc 1 N ×ˢ Icc 1 N).filter
          (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => f p.1 = c)).card =
        ((Icc 1 N).filter (fun x => f x = c)).card ^ 2 := by
      intro c
      have : ((Icc 1 N ×ˢ Icc 1 N).filter
          (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => f p.1 = c) =
          ((Icc 1 N).filter (fun x => f x = c)) ×ˢ
            ((Icc 1 N).filter (fun x => f x = c)) := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_product]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hc⟩
          exact ⟨⟨hx, hc⟩, ⟨hy, by rw [← hxy]; exact hc⟩⟩
        · rintro ⟨⟨hx, hcx⟩, ⟨hy, hcy⟩⟩
          exact ⟨⟨⟨hx, hy⟩, by rw [hcx, hcy]⟩, hcx⟩
      rw [this, card_product, sq]
    have hCS : (∑ c ∈ range q, ((Icc 1 N).filter (fun x => f x = c)).card) ^ 2 ≤
        (range q).card *
          ∑ c ∈ range q, (((Icc 1 N).filter (fun x => f x = c)).card) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hD : (((Icc 1 N ×ˢ Icc 1 N).filter
        (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => p.1 = p.2)).card ≤
        (Icc 1 N).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
      · intro p hp
        exact (mem_product.1 (mem_filter.1 (mem_filter.1 hp).1).1).1
      · intro p hp p' hp' h
        have e1 := (mem_filter.1 (mem_coe.1 hp)).2
        have e2 := (mem_filter.1 (mem_coe.1 hp')).2
        simp only at h
        ext
        · exact h
        · rw [← e1, ← e2]; exact h
    have hU : (((Icc 1 N ×ˢ Icc 1 N).filter
        (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => p.1 < p.2)).card ≤
        ((Icc 1 N ×ˢ Icc 1 N).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1, p.2 - p.1))
      · intro p hp
        obtain ⟨hpM, hlt⟩ := mem_filter.1 hp
        obtain ⟨hpI, hfe⟩ := mem_filter.1 hpM
        obtain ⟨h1, h2⟩ := mem_product.1 hpI
        rw [mem_Icc] at h1 h2
        have e : p.1 + (p.2 - p.1) = p.2 := by omega
        simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc]
        refine ⟨⟨⟨h1.1, h1.2⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩
        rw [e]; exact hfe.symm
      · intro p hp p' hp' h
        have l1 := (mem_filter.1 (mem_coe.1 hp)).2
        have l2 := (mem_filter.1 (mem_coe.1 hp')).2
        simp only [Prod.mk.injEq] at h
        ext
        · exact h.1
        · have := h.1; have := h.2; omega
    have hL : (((Icc 1 N ×ˢ Icc 1 N).filter
        (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => p.2 < p.1)).card ≤
        ((Icc 1 N ×ˢ Icc 1 N).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2, p.1 - p.2))
      · intro p hp
        obtain ⟨hpM, hlt⟩ := mem_filter.1 hp
        obtain ⟨hpI, hfe⟩ := mem_filter.1 hpM
        obtain ⟨h1, h2⟩ := mem_product.1 hpI
        rw [mem_Icc] at h1 h2
        have e : p.2 + (p.1 - p.2) = p.1 := by omega
        simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc]
        refine ⟨⟨⟨h2.1, h2.2⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩
        rw [e]; exact hfe
      · intro p hp p' hp' h
        have l1 := (mem_filter.1 (mem_coe.1 hp)).2
        have l2 := (mem_filter.1 (mem_coe.1 hp')).2
        simp only [Prod.mk.injEq] at h
        ext
        · have := h.1; have := h.2; omega
        · exact h.1
    have hsplit : (Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => f p.1 = f p.2) =
        (((Icc 1 N ×ˢ Icc 1 N).filter
          (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => p.1 = p.2)) ∪
        ((((Icc 1 N ×ˢ Icc 1 N).filter
          (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => p.1 < p.2)) ∪
        (((Icc 1 N ×ˢ Icc 1 N).filter
          (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => p.2 < p.1))) := by
      ext p
      simp only [mem_union, mem_filter]
      constructor
      · intro h
        rcases lt_trichotomy p.1 p.2 with h' | h' | h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr (Or.inr ⟨h, h'⟩)
      · rintro (h | h | h) <;> exact h.1
    have hMle : ((Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => f p.1 = f p.2)).card ≤
        N + 2 * ((Icc 1 N ×ˢ Icc 1 N).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card := by
      have c1 := congrArg card hsplit
      have c2 := card_union_le
        (((Icc 1 N ×ˢ Icc 1 N).filter
          (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => p.1 = p.2))
        ((((Icc 1 N ×ˢ Icc 1 N).filter
          (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => p.1 < p.2)) ∪
        (((Icc 1 N ×ˢ Icc 1 N).filter
          (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => p.2 < p.1)))
      have c3 := card_union_le
        (((Icc 1 N ×ˢ Icc 1 N).filter
          (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => p.1 < p.2))
        (((Icc 1 N ×ˢ Icc 1 N).filter
          (fun p : ℕ × ℕ => f p.1 = f p.2)).filter (fun p : ℕ × ℕ => p.2 < p.1))
      rw [hIcard] at hD
      omega
    calc N * N = (∑ c ∈ range q, ((Icc 1 N).filter (fun x => f x = c)).card) ^ 2 := by
          rw [← h1, hIcard, sq]
      _ ≤ (range q).card *
          ∑ c ∈ range q, (((Icc 1 N).filter (fun x => f x = c)).card) ^ 2 := hCS
      _ = q * ((Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => f p.1 = f p.2)).card := by
          rw [card_range, h2]
          congr 1
          exact sum_congr rfl (fun c _ => (h3 c).symm)
      _ ≤ _ := Nat.mul_le_mul_left _ hMle
  have part1 : N * (N - q) ≤ 2 * q * ((Icc 1 N ×ˢ Icc 1 N).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card := by
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
    nlinarith [key]
  refine ⟨part1, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hsum : ((Icc 1 N ×ˢ Icc 1 N).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card =
      ∑ d ∈ Icc 1 N, ((Icc 1 N).filter (fun x => x + d ≤ N ∧ f (x + d) = f x)).card := by
    rw [card_filter, sum_product_right]
    refine sum_congr rfl (fun d _ => ?_)
    rw [card_filter]
  have hlt : ∑ d ∈ Icc 1 N,
      2 * q * ((Icc 1 N).filter (fun x => x + d ≤ N ∧ f (x + d) = f x)).card <
      ∑ _d ∈ Icc 1 N, (N - q) :=
    sum_lt_sum_of_nonempty ⟨1, mem_Icc.2 ⟨le_rfl, hN⟩⟩ (fun d hd => hcon d hd)
  rw [sum_const, smul_eq_mul, ← mul_sum, ← hsum, hIcard] at hlt
  exact absurd part1 (not_le.2 hlt)
