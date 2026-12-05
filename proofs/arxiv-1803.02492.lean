import OMAStatements.S_arxiv_1803_02492
import Mathlib

open OMA.S_arxiv_1803_02492

private lemma zmod_val_sub_of_le {m : ℕ} [NeZero m] {a b : ZMod m} (h : a.val ≤ b.val) :
    (b - a).val = b.val - a.val := by
  have hlt : b.val - a.val < m := lt_of_le_of_lt (Nat.sub_le _ _) b.val_lt
  have heq : b - a = ((b.val - a.val : ℕ) : ZMod m) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast_of_lt hlt]

private lemma zmod_val_add_neg {m : ℕ} [NeZero m] {x : ZMod m} (hx : x ≠ 0) :
    x.val + (-x).val = m := by
  have hx0 : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).mp h)
  have hlt : x.val < m := x.val_lt
  have hneg : (-x).val = m - x.val := by
    have heq : -x = ((m - x.val : ℕ) : ZMod m) := by
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
  omega

private lemma card_halfDisk_erase (n : ℕ) (i : ZMod (2 * n + 2)) :
    ((halfDisk n i).erase i).card = n + 1 := by
  have hi : i ∈ halfDisk n i := by
    simp [halfDisk]
  rw [Finset.card_erase_of_mem hi]
  have hcard : (halfDisk n i).card = n + 2 := by
    have hbij : (halfDisk n i).card = (Finset.range (n + 2)).card := by
      refine Finset.card_bij (fun x _ => (x - i).val) ?_ ?_ ?_
      · intro x hx
        simp only [halfDisk, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ _ x₂ _ h
        have : x₁ - i = x₂ - i := ZMod.val_injective _ h
        exact sub_left_inj.mp this
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨i + (k : ZMod (2 * n + 2)), ?_, ?_⟩
        · simp only [halfDisk, Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_left]
          rw [ZMod.val_natCast_of_lt (by omega)]
          omega
        · simp only [add_sub_cancel_left]
          exact ZMod.val_natCast_of_lt (by omega)
    rw [hbij, Finset.card_range]
  omega

private lemma card_Q₁ (n : ℕ) :
    (Q₁ n).card = (2 * n + 2) * (n + 1).choose 3 := by
  let F : ZMod (2 * n + 2) → Finset (Finset (ZMod (2 * n + 2))) :=
    fun i => (((halfDisk n i).erase i).powersetCard 3).image (insert i)
  have hQeq : Q₁ n = Finset.univ.biUnion F := by
    ext S
    simp only [Q₁, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
               Finset.mem_biUnion, Finset.mem_univ, F, Finset.mem_image]
    constructor
    · rintro ⟨hScard, k, hSk⟩
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hiS, himin⟩ := Finset.exists_min_image S (fun x => (x - k).val) hSne
      refine ⟨i, S.erase i, ⟨?_, ?_⟩, Finset.insert_erase hiS⟩
      · intro x hx
        rw [Finset.mem_erase] at hx ⊢
        refine ⟨hx.1, ?_⟩
        have hxk : (x - k).val ≤ n + 1 := (Finset.mem_filter.mp (hSk hx.2)).2
        have hle : (i - k).val ≤ (x - k).val := himin x hx.2
        have hxi : x - i = (x - k) - (i - k) := by ring
        simp only [halfDisk, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hxi, zmod_val_sub_of_le hle]
        omega
      · rw [Finset.card_erase_of_mem hiS, hScard]
    · rintro ⟨i, T, ⟨hTsub, hTcard⟩, rfl⟩
      have hiT : i ∉ T := fun hi => (Finset.mem_erase.mp (hTsub hi)).1 rfl
      refine ⟨?_, i, ?_⟩
      · rw [Finset.card_insert_of_notMem hiT, hTcard]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · simp [halfDisk]
        · exact (Finset.mem_erase.mp (hTsub hxT)).2
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod (2 * n + 2))) F := by
    intro i _ j _ hij
    change Disjoint (F i) (F j)
    rw [Finset.disjoint_left]
    intro S hSi hSj
    simp only [F, Finset.mem_image, Finset.mem_powersetCard] at hSi hSj
    obtain ⟨T₁, ⟨hT₁sub, hT₁card⟩, rfl⟩ := hSi
    obtain ⟨T₂, ⟨hT₂sub, hT₂card⟩, hSeq⟩ := hSj
    have hiT₁ : i ∉ T₁ := fun h => (Finset.mem_erase.mp (hT₁sub h)).1 rfl
    have hScard : (insert i T₁).card = 4 := by rw [Finset.card_insert_of_notMem hiT₁, hT₁card]
    have hSi_sub : insert i T₁ ⊆ halfDisk n i := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · simp [halfDisk]
      · exact (Finset.mem_erase.mp (hT₁sub hxT)).2
    have hSj_sub : insert i T₁ ⊆ halfDisk n j := by
      rw [← hSeq]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · simp [halfDisk]
      · exact (Finset.mem_erase.mp (hT₂sub hxT)).2
    have hjS : j ∈ insert i T₁ := by rw [← hSeq]; exact Finset.mem_insert_self j T₂
    have hiS : i ∈ insert i T₁ := Finset.mem_insert_self i T₁
    have hji_le : (j - i).val ≤ n + 1 := (Finset.mem_filter.mp (hSi_sub hjS)).2
    have hij_le : (i - j).val ≤ n + 1 := (Finset.mem_filter.mp (hSj_sub hiS)).2
    have hji_ne : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    have hsum_val : (j - i).val + (i - j).val = 2 * n + 2 := by
      have := zmod_val_add_neg hji_ne
      rwa [neg_sub] at this
    have hji_eq : (j - i).val = n + 1 := by omega
    have hsub2 : insert i T₁ ⊆ ({i, j} : Finset (ZMod (2 * n + 2))) := by
      intro x hx
      have hxi_le : (x - i).val ≤ n + 1 := (Finset.mem_filter.mp (hSi_sub hx)).2
      have hxj_le : (x - j).val ≤ n + 1 := (Finset.mem_filter.mp (hSj_sub hx)).2
      by_cases h0 : (x - i).val = 0
      · have : x - i = 0 := (ZMod.val_eq_zero _).mp h0
        simp [sub_eq_zero.mp this]
      · by_cases hn1 : (x - i).val = n + 1
        · have : x - i = j - i := ZMod.val_injective _ (by omega)
          simp [sub_left_inj.mp this]
        · exfalso
          have hxj_eq : x - j = (((x - i).val + (n + 1) : ℕ) : ZMod (2 * n + 2)) := by
            have h1 : x - j = (x - i) + (i - j) := by ring
            have hij_eq : (i - j).val = n + 1 := by omega
            rw [h1, Nat.cast_add, ZMod.natCast_zmod_val, ← hij_eq, ZMod.natCast_zmod_val]
          have hval : (x - j).val = (x - i).val + (n + 1) := by
            rw [hxj_eq, ZMod.val_natCast_of_lt (by omega)]
          omega
    have hle2 : (insert i T₁).card ≤ ({i, j} : Finset (ZMod (2 * n + 2))).card :=
      Finset.card_le_card hsub2
    have h2 : ({i, j} : Finset (ZMod (2 * n + 2))).card ≤ 2 := Finset.card_le_two
    omega
  rw [hQeq, Finset.card_biUnion hdisj]
  have hFcard : ∀ i : ZMod (2 * n + 2), (F i).card = (n + 1).choose 3 := by
    intro i
    dsimp only [F]
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, card_halfDisk_erase]
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
      have hi1 : i ∉ T₁ := fun h => (Finset.mem_erase.mp (hT₁.1 h)).1 rfl
      have hi2 : i ∉ T₂ := fun h => (Finset.mem_erase.mp (hT₂.1 h)).1 rfl
      have := congrArg (fun s => s.erase i) heq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
  simp [hFcard, ZMod.card]

private lemma choose_poly_id (n : ℕ) :
    2 * ((2 * n + 2) * (n + 1).choose 3) + (n + 1).choose 2 = (2 * n + 2).choose 4 := by
  have hdesc (m k : ℕ) : (m.descFactorial k : ℚ) = (k.factorial : ℚ) * (m.choose k : ℚ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m k
  suffices hq : (2 : ℚ) * ((2 * (n : ℚ) + 2) * ((n + 1).choose 3 : ℚ)) + ((n + 1).choose 2 : ℚ) =
      ((2 * n + 2).choose 4 : ℚ) by
    exact_mod_cast hq
  have h2 := hdesc (n + 1) 2
  have h3 := hdesc (n + 1) 3
  have h4 := hdesc (2 * n + 2) 4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h2 h3 h4
  have hc2 : ((n + 1).choose 2 : ℚ) = ((n : ℚ) + 1) * (n : ℚ) / 2 := by
    push_cast at h2; linarith
  have hc3 : ((n + 1).choose 3 : ℚ) = ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6 := by
    cases n with
    | zero => simp [Nat.choose]
    | succ m =>
      have hsub1 : (m + 1 + 1 - 1 : ℕ) = m + 1 := by omega
      have hsub2 : (m + 1 + 1 - 2 : ℕ) = m := by omega
      rw [hsub1, hsub2] at h3
      push_cast at h3 ⊢
      linarith
  have hc4 : ((2 * n + 2).choose 4 : ℚ) =
      (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * (2 * (n : ℚ)) * (2 * (n : ℚ) - 1) / 24 := by
    cases n with
    | zero => simp [Nat.choose]
    | succ m =>
      have hsub1 : (2 * (m + 1) + 2 - 1 : ℕ) = 2 * m + 3 := by omega
      have hsub2 : (2 * (m + 1) + 2 - 2 : ℕ) = 2 * m + 2 := by omega
      have hsub3 : (2 * (m + 1) + 2 - 3 : ℕ) = 2 * m + 1 := by omega
      rw [hsub1, hsub2, hsub3] at h4
      push_cast at h4 ⊢
      linarith
  rw [hc2, hc3, hc4]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_02492.main := by
  intro n _
  rw [card_Q₁ n]
  have hid : (2 : ℚ) * (((2 * n + 2) * (n + 1).choose 3 : ℕ) : ℚ) +
      (((n + 1).choose 2 : ℕ) : ℚ) = (((2 * n + 2).choose 4 : ℕ) : ℚ) := by
    exact_mod_cast choose_poly_id n
  linarith
