import OMAReductions.R_Erdos757_erdos_757_variants_lowerBound_R1_H1_R1

-- Credit: @LordMike. Shortened from the proof by @ishaanzee.

open scoped Pointwise

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_Erdos757_erdos_757_variants_lowerBound_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos757_erdos_757_variants_lowerBound_R1_H1_R1.H1
  have V : ∀ a b c p q z : ℝ, a < b → b < c → a + c = 2 * b → p ≠ q → (p = a ∨ p = b ∨ p = c) →
      (q = a ∨ q = b ∨ q = c) → ¬(z = a ∨ z = b ∨ z = c) → (z + p = 2 * q ∨ z + q = 2 * p ∨ p + q = 2 * z) →
      (z = 4 * b - 3 * a ∨ z = 3 * b - 2 * a ∨ z = 2 * a - b ∨ z = 3 * a - 2 * b ∨ 2 * z = a + b ∨
        2 * z = 3 * b - a) := by grind
  have W : ∀ a b c d g h y y' : ℝ, (y = a ∨ y = b ∨ y = c) ∧ (y = d ∨ y = g ∨ y = h) →
      (y' = a ∨ y' = b ∨ y' = c) ∧ (y' = d ∨ y' = g ∨ y' = h) → y ≠ y' → ¬(g = a ∨ g = b ∨ g = c) →
      ¬(h = a ∨ h = b ∨ h = c) → False := by grind
  classical
  intro A hA E
  have K : ∀ (L : List ℝ) (w x y z : ℝ) (hw : w ∈ A) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
      (hL : L.length ≤ 10 := by simp) (hn : [w, x, y, z].Nodup := by simp; grind)
      (hm : ∀ u ∈ [w, x, y, z], ∀ v ∈ [w, x, y, z], u - v ∈ L := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        constructorm* _ ∧ _ <;> repeat first | trivial | ring1 | (left; first | trivial | ring1) | right), False := by
    intro L w x y z hw hx hy hz hL hn hm
    let S : Set ℝ := ↑[w, x, y, z].toFinset
    have h1 := hA S (by intro p hp; simp [S] at hp; grind)
      (by rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hn]; rfl)
    have h2 := Set.ncard_le_ncard (t := (L.toFinset : Set ℝ)) (s := S - S)
      (by rintro _ ⟨u, hu, v, hv, rfl⟩; simpa [S] using hm u (by simpa [S] using hu) v (by simpa [S] using hv))
      (Finset.finite_toSet _)
    have := List.toFinset_card_le L
    rw [Set.ncard_coe_finset] at h2
    omega
  have T : ∀ a b c z : ℝ, a ≠ b → a + c = 2 * b → a ∈ A → b ∈ A → c ∈ A → z ∈ A →
      (z = 4 * b - 3 * a ∨ z = 3 * b - 2 * a ∨ z = 2 * a - b ∨ z = 3 * a - 2 * b) → False := by
    intro a b c z hab hac ha hb hc hz h
    obtain rfl : c = 2 * b - a := by linarith
    rcases h with rfl | rfl | rfl | rfl <;>
      exact K [0, b - a, a - b, 2 * (b - a), 2 * (a - b), 3 * (b - a), 3 * (a - b), 4 * (b - a), 4 * (a - b)]
        a b _ _ ha hb hc hz
  have U : ∀ a b c z : ℝ, a < b → a + c = 2 * b → a ∈ A → b ∈ A → c ∈ A → z ∈ A →
      (z = 4 * b - 3 * a ∨ z = 3 * b - 2 * a ∨ z = 2 * a - b ∨ z = 3 * a - 2 * b ∨ 2 * z = a + b ∨
        2 * z = 3 * b - a) → False := by
    intro a b c z hab hac ha hb hc hz h
    rcases h with h | h | h | h | h | h
    · exact T a b c z hab.ne hac ha hb hc hz (Or.inl h)
    · exact T a b c z hab.ne hac ha hb hc hz (Or.inr (Or.inl h))
    · exact T a b c z hab.ne hac ha hb hc hz (Or.inr (Or.inr (Or.inl h)))
    · exact T a b c z hab.ne hac ha hb hc hz (Or.inr (Or.inr (Or.inr h)))
    · exact T a z b c (by intro e; linarith) (by linarith) ha hz hb hc (Or.inl (by linarith))
    · exact T b z c a (by intro e; linarith) (by linarith) hb hz hc ha (Or.inr (Or.inr (Or.inr (by linarith))))
  have M : ∀ e ∈ E, e ⊆ A ∧ ∃ a b c : ℝ, a < b ∧ b < c ∧ a + c = 2 * b ∧ e = {a, b, c} := fun e he =>
    ⟨Finset.mem_powerset.1 (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩
  refine ⟨fun e he f hf hne => ?_, fun a b c d t hab hbc hdb hbt habc hdbt hE1 hE2 => ?_⟩
  · obtain ⟨heA, a, b, c, hab, hbc, habc, rfl⟩ := M e he
    obtain ⟨hfA, d, g, h, hdg, hgh, hdgh, rfl⟩ := M f hf
    by_contra hcard
    obtain ⟨y, hy, y', hy', hyy⟩ := Finset.one_lt_card.1 (not_le.1 hcard)
    simp [Finset.subset_iff] at heA hfA hy hy'
    obtain ⟨ha, hb, hc⟩ := heA
    obtain ⟨hd, hg, hh⟩ := hfA
    clear K T M hA he hf hcard
    by_cases p1 : d = a ∨ d = b ∨ d = c <;> by_cases p2 : g = a ∨ g = b ∨ g = c <;>
      by_cases p3 : h = a ∨ h = b ∨ h = c
    · obtain ⟨rfl, rfl, rfl⟩ : d = a ∧ g = b ∧ h = c := by
        rcases p1 with p | p | p <;> rcases p2 with q | q | q <;> rcases p3 with r | r | r <;>
          refine ⟨?_, ?_, ?_⟩ <;> linarith
      exact hne rfl
    · exact U a b c h hab habc ha hb hc hh (V a b c d g h hab hbc habc hdg.ne p1 p2 p3 (Or.inl (by linarith)))
    · exact U a b c g hab habc ha hb hc hg (V a b c d h g hab hbc habc (hdg.trans hgh).ne p1 p3 p2 (Or.inr (Or.inr (by linarith))))
    · exact W a b c d g h y y' hy hy' hyy p2 p3
    · exact U a b c d hab habc ha hb hc hd (V a b c g h d hab hbc habc hgh.ne p2 p3 p1 (Or.inr (Or.inl (by linarith))))
    · exact W a b c g d h y y' ⟨hy.1, or_left_comm.1 hy.2⟩ ⟨hy'.1, or_left_comm.1 hy'.2⟩ hyy p1 p3
    · exact W a b c h d g y y' ⟨hy.1, by rcases hy.2 with h | h | h <;> simp [h]⟩ ⟨hy'.1, by rcases hy'.2 with h | h | h <;> simp [h]⟩ hyy p1 p2
    · exact W a b c d g h y y' hy hy' hyy p2 p3
  · obtain ⟨hA1, -⟩ := M _ hE1
    obtain ⟨hA2, -⟩ := M _ hE2
    by_contra had
    clear T U V W
    simp [Finset.subset_iff] at hA1 hA2
    obtain rfl : c = 2 * b - a := by linarith
    obtain rfl : t = 2 * b - d := by linarith
    exact K [0, 2 * (b - a), 2 * (a - b), 2 * (b - d), 2 * (d - b), d - a, a - d, 2 * b - a - d, a + d - 2 * b]
      a _ d _ hA1.1 hA1.2.2 hA2.1 hA2.2.2
