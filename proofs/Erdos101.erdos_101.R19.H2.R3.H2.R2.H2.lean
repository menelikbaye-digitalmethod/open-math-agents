import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3_H2_R2

/-! A count of triples by successive removal of pair fibers. -/
open scoped Classical Finset
open EuclideanGeometry

private lemma countPeeling {α β : Type*} (uses : α → β → Prop) (d : ℕ)
    (keys : Finset β) (F : Finset α)
    (peel : ∀ G ⊆ F, G.Nonempty → ∃ k ∈ keys,
      (G.filter (fun u => uses u k)).Nonempty ∧
      (G.filter (fun u => uses u k)).card ≤ d) :
    F.card ≤ d * keys.card := by
  classical
  induction keys using Finset.strongInductionOn generalizing F with
  | _ keys ih =>
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp
    obtain ⟨k, hk, hnon, hsmall⟩ := peel F (by rfl) hF
    let rest := F.filter (fun u => ¬ uses u k)
    have hrest : rest ⊆ F := Finset.filter_subset _ _
    have bound := ih (keys.erase k) (Finset.erase_ssubset hk) rest (by
      intro G hG hne
      obtain ⟨j, hj, ⟨u, hu⟩, hsize⟩ := peel G (hG.trans hrest) hne
      obtain ⟨huG, huj⟩ := Finset.mem_filter.mp hu
      have huk := (Finset.mem_filter.mp (hG huG)).2
      exact ⟨j, Finset.mem_erase.mpr ⟨fun e => huk (e ▸ huj), hj⟩, ⟨u, hu⟩, hsize⟩)
    have partition := Finset.card_filter_add_card_filter_not (s := F) (fun u => uses u k)
    change (F.filter (fun u => uses u k)).card + rest.card = F.card at partition
    have hcard := Finset.card_erase_add_one hk
    calc
      F.card = (F.filter (fun u => uses u k)).card + rest.card := partition.symm
      _ ≤ d + d * (keys.erase k).card := Nat.add_le_add hsmall bound
      _ = d * keys.card := by rw [← hcard, Nat.mul_add]; omega

private def pairUsed (u : ℝ² × ℝ² × ℝ²) (k : (ℝ² × ℝ²) ⊕ ((ℝ² × ℝ²) ⊕ (ℝ² × ℝ²))) : Prop :=
    match k with
    | .inl p => u.1 = p.1 ∧ u.2.1 = p.2
    | .inr (.inl p) => u.2.1 = p.1 ∧ u.2.2 = p.2
    | .inr (.inr p) => u.2.2 = p.1 ∧ u.1 = p.2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2.H2 := by
  classical
  intro A B C T d hT peel
  let keys := (A ×ˢ B).disjSum ((B ×ˢ C).disjSum (C ×ˢ A))
  apply le_trans (countPeeling (β := _) (α := _) pairUsed d keys T ?_)
  · apply Nat.mul_le_mul_left
    simp [keys]
    nlinarith only [Nat.zero_le (A.card * B.card), Nat.zero_le (B.card * C.card),
      Nat.zero_le (C.card * A.card), Nat.zero_le (A.card ^ 2),
      Nat.zero_le (B.card ^ 2), Nat.zero_le (C.card ^ 2)]
  · intro G hG hne
    obtain ⟨t, ht, hs⟩ := peel G hG hne
    have mem := hT (hG ht)
    simp only [Finset.mem_product] at mem
    rcases mem with ⟨ha, hb, hc⟩
    rcases hs with hs | hs | hs
    · refine ⟨.inl (t.1, t.2.1), by simp [keys, ha, hb],
        ⟨t, Finset.mem_filter.mpr ⟨ht, rfl, rfl⟩⟩, ?_⟩
      apply le_trans _ hs
      apply Finset.card_le_card
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact hu
    · refine ⟨.inr (.inl (t.2.1, t.2.2)), by simp [keys, hb, hc],
        ⟨t, Finset.mem_filter.mpr ⟨ht, rfl, rfl⟩⟩, ?_⟩
      apply le_trans _ hs
      apply Finset.card_le_card
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact hu
    · refine ⟨.inr (.inr (t.2.2, t.1)), by simp [keys, hc, ha],
        ⟨t, Finset.mem_filter.mpr ⟨ht, rfl, rfl⟩⟩, ?_⟩
      apply le_trans _ hs
      apply Finset.card_le_card
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact hu
