import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R2

-- Step Erdos101.erdos_101.R2.H1.R5.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R5.H2.R1.H1.R2
-- Credit: @josusanmartin
-- Repeatedly delete a whole fibre of size below delta V / 6 in one of the three coordinates; each of the at most 3 V coordinate values is deleted at most once, so at most delta V^2 / 2 triples are lost and every survivor has large fibres.

lemma oma_prune {X V : Type*} [Fintype V] (P : Finset (X → V)) (c : ℝ) (hc : 0 ≤ c)
    (E : Finset X) : ∀ m : ℕ, ∀ T : Finset X, ∀ D : Finset ((X → V) × V), T ⊆ E →
    D ⊆ P ×ˢ (Finset.univ : Finset V) → (P ×ˢ (Finset.univ : Finset V)).card ≤ D.card + m →
    (E.card : ℝ) ≤ T.card + D.card * c → (∀ f ∈ T, ∀ p ∈ P, (p, p f) ∉ D) →
    ∃ T' ⊆ E, (E.card : ℝ) ≤ T'.card + (P.card * Fintype.card V : ℕ) * c ∧
      ∀ p ∈ P, ∀ e ∈ T', ∀ G : Finset X, (∀ f, f ∈ G ↔ f ∈ T' ∧ p f = p e) → c ≤ (G.card : ℝ) := by
  classical
  intro m
  induction m with
  | zero =>
    intro T D hTE hD hm hE hinv
    by_cases hgood : ∀ p ∈ P, ∀ e ∈ T, c ≤ ((T.filter fun f => p f = p e).card : ℝ)
    · refine ⟨T, hTE, ?_, ?_⟩
      · have h1 := Finset.card_le_card hD
        rw [Finset.card_product, Finset.card_univ] at h1
        have h2 : (D.card : ℝ) ≤ (P.card * Fintype.card V : ℕ) := by exact_mod_cast h1
        nlinarith
      · intro p hp e he G hG
        have : G = T.filter fun f => p f = p e := by
          ext f; rw [hG, Finset.mem_filter]
        rw [this]; exact hgood p hp e he
    · exfalso
      push_neg at hgood
      obtain ⟨p, hp, e, he, _⟩ := hgood
      have hnot := hinv e he p hp
      have hsub : insert (p, p e) D ⊆ P ×ˢ (Finset.univ : Finset V) := by
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩
        · exact hD hx
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at this
      omega
  | succ m ih =>
    intro T D hTE hD hm hE hinv
    by_cases hgood : ∀ p ∈ P, ∀ e ∈ T, c ≤ ((T.filter fun f => p f = p e).card : ℝ)
    · refine ⟨T, hTE, ?_, ?_⟩
      · have h1 := Finset.card_le_card hD
        rw [Finset.card_product, Finset.card_univ] at h1
        have h2 : (D.card : ℝ) ≤ (P.card * Fintype.card V : ℕ) := by exact_mod_cast h1
        nlinarith
      · intro p hp e he G hG
        have : G = T.filter fun f => p f = p e := by
          ext f; rw [hG, Finset.mem_filter]
        rw [this]; exact hgood p hp e he
    · push_neg at hgood
      obtain ⟨p, hp, e, he, hsmall⟩ := hgood
      have hnot := hinv e he p hp
      have hsub : insert (p, p e) D ⊆ P ×ˢ (Finset.univ : Finset V) := by
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩
        · exact hD hx
      have hcD : (insert (p, p e) D).card = D.card + 1 := Finset.card_insert_of_notMem hnot
      have hFT : T.filter (fun f => p f = p e) ⊆ T := Finset.filter_subset _ _
      have hcT := Finset.card_sdiff_add_card_eq_card hFT
      apply ih (T \ T.filter (fun f => p f = p e)) (insert (p, p e) D)
        ((Finset.sdiff_subset).trans hTE) hsub (by omega)
      · rw [hcD]
        have : (T.card : ℝ) = ((T \ T.filter (fun f => p f = p e)).card : ℝ) +
            ((T.filter (fun f => p f = p e)).card : ℝ) := by exact_mod_cast hcT.symm
        push_cast
        nlinarith
      · intro f hf p' hp' hmem
        rw [Finset.mem_sdiff, Finset.mem_filter] at hf
        rw [Finset.mem_insert] at hmem
        rcases hmem with h | h
        · have h1 : p' = p := (Prod.mk.inj h).1
          subst h1
          exact hf.2 ⟨hf.1, (Prod.mk.inj h).2⟩
        · exact hinv f hf.1 p' hp' h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R2.H1 := by
  intro V _ _ E δ hδ hE
  classical
  set P : Finset ((V × V × V) → V) := {Prod.fst, fun e => e.2.1, fun e => e.2.2} with hPdef
  have hP3 : P.card ≤ 3 := Finset.card_le_three
  obtain ⟨T, hT, hcard, hfib⟩ := oma_prune P (δ / 6 * Fintype.card V) (by positivity) E
    (P ×ˢ (Finset.univ : Finset V)).card E ∅ (subset_refl _) (Finset.empty_subset _) (by simp)
    (by simp) (by simp)
  refine ⟨T, hT, ?_, fun p hp e he => hfib p (by first | exact hp | (simp only [hPdef, Finset.mem_insert, Finset.mem_singleton] at hp ⊢; exact hp)) e he _ (fun f => Finset.mem_filter)⟩
  have h3 : ((P.card * Fintype.card V : ℕ) : ℝ) ≤ 3 * Fintype.card V := by
    push_cast
    have : (P.card : ℝ) ≤ 3 := by exact_mod_cast hP3
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hV : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have h4 : ((P.card * Fintype.card V : ℕ) : ℝ) * (δ / 6 * Fintype.card V) ≤
      3 * Fintype.card V * (δ / 6 * Fintype.card V) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  nlinarith
