import OMAReductions.R_arxiv_2402_01471_R1

/-!
# Proof of `arxiv-2402.01471.R1.H1`

Small-diameter regime (`l + 5 ≤ 2 * A.card`) of the Freiman–Lev conjecture on restricted sumsets.
-/

def flPosRange (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).erase 0

lemma mem_flPosRange {m x : ℕ} : x ∈ flPosRange m ↔ 1 ≤ x ∧ x ≤ m := by
  simp only [flPosRange, Finset.mem_erase, Finset.mem_range, ne_eq]
  omega

lemma card_flPosRange (m : ℕ) : (flPosRange m).card = m := by
  rw [flPosRange, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  omega

theorem OMA.solution : OMA.R_arxiv_2402_01471_R1.H1 := by
  classical
  intro A l hcard7 hcard_le h0 hl hle _hgcd hdiam
  have hl8 : 8 ≤ l := by omega
  have hA_sub : A ⊆ Finset.range (l + 1) :=
    fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (hle a ha))
  let H : Finset ℕ := Finset.range (l + 1) \ A
  have hH_card : H.card + A.card = l + 1 := by
    have hdisj_HA : Disjoint H A :=
      Finset.disjoint_left.mpr fun _ hxH hxA => (Finset.mem_sdiff.mp hxH).2 hxA
    rw [← Finset.card_union_of_disjoint hdisj_HA,
      Finset.sdiff_union_of_subset hA_sub, Finset.card_range]
  have hm_bound : 2 * H.card + 3 ≤ l := by omega
  let S : Finset ℕ := OMA.S_arxiv_2402_01471.restrictedSumset A
  have add_mem_S : ∀ {x y : ℕ}, x ∈ A → y ∈ A → x ≠ y → x + y ∈ S :=
    fun hx hy hne => OMA.R_arxiv_2402_01471_R1.add_mem_restrictedSumset hx hy hne
  have heither : ∀ h ∈ flPosRange (l - 1), h ∈ S ∨ l + h ∈ S := by
    intro h hh
    obtain ⟨hh1, hhl1⟩ := mem_flPosRange.mp hh
    by_cases hhA : h ∈ A
    · left
      simpa only [zero_add] using add_mem_S h0 hhA (by omega)
    · by_contra hneither
      have hh_not : h ∉ S := fun hs => hneither (Or.inl hs)
      have hlh_not : l + h ∉ S := fun hs => hneither (Or.inr hs)
      have hhH : h ∈ H :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hhA⟩
      let m₁ : ℕ := (h - 1) / 2
      let m₂ : ℕ := (l - 1 - h) / 2
      let g₁ : ℕ → ℕ := fun i => if i ∈ H then i else h - i
      let g₂ : ℕ → ℕ := fun d => if h + d ∈ H then h + d else l - d
      let H₁ : Finset ℕ := (flPosRange m₁).image g₁
      let H₂ : Finset ℕ := (flPosRange m₂).image g₂
      have hH₁_prop : ∀ x ∈ H₁, x ∈ H ∧ x < h := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hi1, him₁⟩ := mem_flPosRange.mp hi
        have hi_lt : 2 * i ≤ h - 1 := by dsimp [m₁] at him₁; omega
        dsimp only [g₁]
        by_cases hiH : i ∈ H
        · rw [if_pos hiH]
          exact ⟨hiH, by omega⟩
        · rw [if_neg hiH]
          have hiA : i ∈ A := by
            by_contra hiA
            exact hiH (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hiA⟩)
          have hhi_notA : h - i ∉ A := by
            intro hhiA
            have hsum := add_mem_S hiA hhiA (by omega)
            rw [Nat.add_sub_of_le (by omega : i ≤ h)] at hsum
            exact hh_not hsum
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hhi_notA⟩, by omega⟩
      have hH₁_card : H₁.card = m₁ := by
        rw [Finset.card_image_of_injOn, card_flPosRange]
        intro i hi j hj hij
        obtain ⟨hi1, him₁⟩ := mem_flPosRange.mp hi
        obtain ⟨hj1, hjm₁⟩ := mem_flPosRange.mp hj
        have hi_lt : 2 * i ≤ h - 1 := by dsimp [m₁] at him₁; omega
        have hj_lt : 2 * j ≤ h - 1 := by dsimp [m₁] at hjm₁; omega
        dsimp only [g₁] at hij
        split_ifs at hij <;> omega
      have hH₂_prop : ∀ x ∈ H₂, x ∈ H ∧ h < x := by
        intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hdm₂⟩ := mem_flPosRange.mp hd
        have hd_lt : 2 * d ≤ l - 1 - h := by dsimp [m₂] at hdm₂; omega
        dsimp only [g₂]
        by_cases hdH : h + d ∈ H
        · rw [if_pos hdH]
          exact ⟨hdH, by omega⟩
        · rw [if_neg hdH]
          have hdA : h + d ∈ A := by
            by_contra hdA
            exact hdH (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hdA⟩)
          have hld_notA : l - d ∉ A := by
            intro hldA
            have hsum := add_mem_S hdA hldA (by omega)
            rw [show (h + d) + (l - d) = l + h by omega] at hsum
            exact hlh_not hsum
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hld_notA⟩, by omega⟩
      have hH₂_card : H₂.card = m₂ := by
        rw [Finset.card_image_of_injOn, card_flPosRange]
        intro d₁ hd₁ d₂ hd₂ hdd
        obtain ⟨hd₁1, hd₁m₂⟩ := mem_flPosRange.mp hd₁
        obtain ⟨hd₂1, hd₂m₂⟩ := mem_flPosRange.mp hd₂
        have hd₁_lt : 2 * d₁ ≤ l - 1 - h := by dsimp [m₂] at hd₁m₂; omega
        have hd₂_lt : 2 * d₂ ≤ l - 1 - h := by dsimp [m₂] at hd₂m₂; omega
        dsimp only [g₂] at hdd
        split_ifs at hdd <;> omega
      have hdisj_1h : Disjoint H₁ {h} := by
        refine Finset.disjoint_left.mpr fun x hx1 hxh => ?_
        have hlt := (hH₁_prop x hx1).2
        have heq : x = h := Finset.mem_singleton.mp hxh
        omega
      have hdisj_12 : Disjoint (H₁ ∪ {h}) H₂ := by
        refine Finset.disjoint_left.mpr fun x hx1h hx2 => ?_
        have hgt := (hH₂_prop x hx2).2
        rcases Finset.mem_union.mp hx1h with hx1 | hxh
        · have hlt := (hH₁_prop x hx1).2
          omega
        · have heq : x = h := Finset.mem_singleton.mp hxh
          omega
      have hsub_H : (H₁ ∪ {h}) ∪ H₂ ⊆ H := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1h | hx2
        · rcases Finset.mem_union.mp hx1h with hx1 | hxh
          · exact (hH₁_prop x hx1).1
          · exact (Finset.mem_singleton.mp hxh) ▸ hhH
        · exact (hH₂_prop x hx2).1
      have hle_H := Finset.card_le_card hsub_H
      rw [Finset.card_union_of_disjoint hdisj_12, Finset.card_union_of_disjoint hdisj_1h,
        Finset.card_singleton, hH₁_card, hH₂_card] at hle_H
      dsimp only [m₁, m₂] at hle_H
      omega
  let f₁ : ℕ → ℕ := fun h => if h ∈ S then h else l + h
  let T₀ : Finset ℕ := {l}
  let T₁ : Finset ℕ := (flPosRange (l - 1)).image f₁
  let A_mid : Finset ℕ := (A.erase 0).erase l
  let T₂ : Finset ℕ := A_mid.image (fun a => l + a)
  have hT₀_sub : T₀ ⊆ S := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    simpa only [zero_add] using add_mem_S h0 hl (by omega)
  have hT₁_sub : T₁ ⊆ S := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
    dsimp only [f₁]
    by_cases hhS : h ∈ S
    · rw [if_pos hhS]
      exact hhS
    · rw [if_neg hhS]
      rcases heither h hh with h1 | h2
      · exact absurd h1 hhS
      · exact h2
  have hT₁_card : T₁.card = l - 1 := by
    rw [Finset.card_image_of_injOn, card_flPosRange]
    intro h₁ hh₁ h₂ hh₂ hfeq
    obtain ⟨_, _⟩ := mem_flPosRange.mp hh₁
    obtain ⟨_, _⟩ := mem_flPosRange.mp hh₂
    dsimp only [f₁] at hfeq
    split_ifs at hfeq <;> omega
  have hT₂_sub : T₂ ⊆ S := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hal, ha0_mem⟩ := Finset.mem_erase.mp ha
    obtain ⟨_, haA⟩ := Finset.mem_erase.mp ha0_mem
    rw [Nat.add_comm l a]
    exact add_mem_S haA hl hal
  have hT₂_card : T₂.card = A.card - 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ (hxy : l + _ = l + _) => by omega)]
    have hl_mem : l ∈ A.erase 0 := Finset.mem_erase.mpr ⟨by omega, hl⟩
    rw [Finset.card_erase_of_mem hl_mem, Finset.card_erase_of_mem h0]
    omega
  have hdisj_01 : Disjoint T₀ T₁ := by
    refine Finset.disjoint_left.mpr fun x hx0 hx1 => ?_
    have hxl : x = l := Finset.mem_singleton.mp hx0
    obtain ⟨h, hh, hfh⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _⟩ := mem_flPosRange.mp hh
    dsimp only [f₁] at hfh
    split_ifs at hfh <;> omega
  have hdisj_012 : Disjoint (T₀ ∪ T₁) T₂ := by
    refine Finset.disjoint_left.mpr fun x hx01 hx2 => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx2
    obtain ⟨hal, ha0_mem⟩ := Finset.mem_erase.mp ha
    obtain ⟨ha0, haA⟩ := Finset.mem_erase.mp ha0_mem
    have ha_le : a ≤ l := hle a haA
    have haS : a ∈ S := by simpa only [zero_add] using add_mem_S h0 haA (by omega)
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    · have hxl : l + a = l := Finset.mem_singleton.mp hx0
      omega
    · obtain ⟨h, hh, hfh⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _⟩ := mem_flPosRange.mp hh
      dsimp only [f₁] at hfh
      by_cases hhS : h ∈ S
      · rw [if_pos hhS] at hfh
        omega
      · rw [if_neg hhS] at hfh
        have hha : h = a := by omega
        exact hhS (hha ▸ haS)
  have hsub_S : (T₀ ∪ T₁) ∪ T₂ ⊆ S :=
    Finset.union_subset (Finset.union_subset hT₀_sub hT₁_sub) hT₂_sub
  have hcard_S := Finset.card_le_card hsub_S
  rw [Finset.card_union_of_disjoint hdisj_012, Finset.card_union_of_disjoint hdisj_01,
    Finset.card_singleton, hT₁_card, hT₂_card] at hcard_S
  dsimp only [S] at hcard_S
  omega
