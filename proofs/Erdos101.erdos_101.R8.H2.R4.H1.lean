import OMAReductions.R_Erdos101_erdos_101_R8_H2_R4

open EuclideanGeometry Finset
open scoped Classical

private lemma prune2 {α β : Type*} (I : β → α → Prop) (P : Finset α) (V : Finset β) (t : ℝ) :
    ∀ m : ℕ, ∀ P' ⊆ P, P'.card = m → ∀ V' ⊆ V, (∀ u ∈ V', ∀ s ∈ P, I u s → s ∈ P') →
      (V.card : ℝ) ≤ V'.card + t * (P.card - P'.card) →
      ∃ P'' ⊆ P', ∃ V'' ⊆ V', (∀ u ∈ V'', ∀ s ∈ P, I u s → s ∈ P'') ∧
        (V.card : ℝ) ≤ V''.card + t * (P.card - P''.card) ∧
        ∀ s ∈ P'', t ≤ ((V''.filter fun u => I u s).card : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro P' _ hm V' _ hinv hcnt
    exact ⟨P', Subset.rfl, V', Subset.rfl, hinv, hcnt, fun s hs => by simp [card_eq_zero.mp hm] at hs⟩
  | succ m ih =>
    intro P' hP' hm V' hV' hinv hcnt
    by_cases hall : ∀ s ∈ P', t ≤ ((V'.filter fun u => I u s).card : ℝ)
    · exact ⟨P', Subset.rfl, V', Subset.rfl, hinv, hcnt, hall⟩
    push Not at hall
    obtain ⟨s, hs, hsd⟩ := hall
    have hm1 : (P'.erase s).card = m := by rw [card_erase_of_mem hs, hm]; rfl
    have hinv1 : ∀ u ∈ V'.filter (fun u => ¬ I u s), ∀ s' ∈ P, I u s' → s' ∈ P'.erase s :=
      fun u hu s' hs' hI => mem_erase.mpr
        ⟨fun e => (mem_filter.mp hu).2 (e ▸ hI), hinv u (mem_filter.mp hu).1 s' hs' hI⟩
    have hsplitR : (V'.card : ℝ) = ((V'.filter fun u => I u s).card : ℝ) +
        ((V'.filter fun u => ¬ I u s).card : ℝ) := by
      exact_mod_cast (card_filter_add_card_filter_not (s := V') fun u => I u s).symm
    have hcR : ((P'.erase s).card : ℝ) = (P'.card : ℝ) - 1 := by
      rw [card_erase_of_mem hs, Nat.cast_sub (card_pos.mpr ⟨s, hs⟩), Nat.cast_one]
    have hcnt1 : (V.card : ℝ) ≤ ((V'.filter fun u => ¬ I u s).card : ℝ) +
        t * (P.card - (P'.erase s).card) := by rw [hcR]; linarith
    obtain ⟨P'', hP'', V'', hV'', h1, h2, h3⟩ :=
      ih (P'.erase s) ((erase_subset _ _).trans hP') hm1 _ ((filter_subset _ _).trans hV') hinv1 hcnt1
    exact ⟨P'', hP''.trans (erase_subset _ _), V'', hV''.trans (filter_subset _ _), h1, h2, h3⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R4.H1 := by
  intro ε hε
  refine ⟨ε / 32, by positivity, fun S U hU hdense => ?_⟩
  let I (u q : ℝ²) := q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1
  have hcnt : ∀ u ∈ U, 2 ^ S.card ≤ 16 * (S.powerset.filter fun X => (X.filter (I u)).card = 2).card := by
    intro u hu
    set F := S.filter (I u)
    have hF4 : F.card = 4 := (hU u hu).2
    obtain ⟨Y0, hY0F, hY0c⟩ := exists_subset_card_eq (show 2 ≤ F.card by omega)
    have hdis : ∀ Z ∈ (S \ F).powerset, Disjoint Y0 Z := fun Z hZ =>
      disjoint_left.mpr fun _ hxY hxZ => (mem_sdiff.mp (mem_powerset.mp hZ hxZ)).2 (hY0F hxY)
    have hc : ((S \ F).powerset).card ≤ (S.powerset.filter fun X => (X.filter (I u)).card = 2).card := by
      refine card_le_card_of_injOn (fun Z => Y0 ∪ Z) (fun Z hZ => ?_) (fun Z1 h1 Z2 h2 he => ?_)
      · have hZS := mem_powerset.mp hZ
        refine mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset (hY0F.trans (filter_subset _ _)) (hZS.trans sdiff_subset)), ?_⟩
        rw [show (Y0 ∪ Z).filter (I u) = Y0 by
          ext x; simp only [mem_filter, mem_union]
          exact ⟨by rintro ⟨hx | hx, hc⟩
                    · exact hx
                    · exact ((mem_sdiff.mp (hZS hx)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hZS hx)).1, hc⟩)).elim,
            fun hx => ⟨Or.inl hx, (mem_filter.mp (hY0F hx)).2⟩⟩, hY0c]
      · have h3 := congrArg (· \ Y0) he
        dsimp only at h3
        rwa [union_sdiff_cancel_left (hdis Z1 h1), union_sdiff_cancel_left (hdis Z2 h2)] at h3
    rw [card_powerset] at hc
    have hRc : S.card ≤ (S \ F).card + 4 := by
      have := card_le_card_sdiff_add_card (s := S) (t := F); omega
    calc 2 ^ S.card ≤ 2 ^ ((S \ F).card + 4) := Nat.pow_le_pow_right (by norm_num) hRc
      _ = 16 * 2 ^ (S \ F).card := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  have hsum : U.card * 2 ^ S.card ≤
      16 * ∑ X ∈ S.powerset, (U.filter fun u => (X.filter (I u)).card = 2).card := by
    have hswap : ∑ X ∈ S.powerset, (U.filter fun u => (X.filter (I u)).card = 2).card =
        ∑ u ∈ U, (S.powerset.filter fun X => (X.filter (I u)).card = 2).card := by
      simp only [card_filter]; exact sum_comm
    rw [hswap, mul_sum, show U.card * 2 ^ S.card = ∑ _u ∈ U, 2 ^ S.card by rw [sum_const, smul_eq_mul]]
    exact sum_le_sum hcnt
  obtain ⟨X, hX, hXc⟩ : ∃ X ∈ S.powerset,
      U.card ≤ 16 * (U.filter fun u => (X.filter (I u)).card = 2).card := by
    by_contra! hcon
    have h1 : 16 * ∑ X ∈ S.powerset, (U.filter fun u => (X.filter (I u)).card = 2).card <
        ∑ _X ∈ S.powerset, U.card := by
      rw [mul_sum]; exact sum_lt_sum_of_nonempty ⟨∅, empty_mem_powerset S⟩ hcon
    rw [sum_const, card_powerset, smul_eq_mul, mul_comm (2 ^ S.card)] at h1
    exact lt_irrefl _ (hsum.trans_lt h1)
  have hXS := mem_powerset.mp hX
  obtain ⟨P, hPS, V, hVU, hinv, hVc, hdeg⟩ :=
    prune2 I S (U.filter fun u => (X.filter (I u)).card = 2) (ε / 32 * S.card) S.card S Subset.rfl rfl
      _ Subset.rfl (fun _ _ _ hs _ => hs) (by simp)
  refine ⟨X ∩ P, (S \ X) ∩ P, V, inter_subset_left.trans hXS, inter_subset_left.trans sdiff_subset,
    disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left disjoint_sdiff),
    hVU.trans (filter_subset _ _), ?_, ?_,
    fun q hq => hdeg q (by rcases mem_union.mp hq with h | h <;> exact (mem_inter.mp h).2)⟩
  · have hXcR : (U.card : ℝ) ≤ 16 * ((U.filter fun u => (X.filter (I u)).card = 2).card : ℝ) := by
      exact_mod_cast hXc
    have hP0 : 0 ≤ ε / 32 * (S.card : ℝ) * P.card := by positivity
    linarith
  · intro u hu
    obtain ⟨huU, hX2⟩ := mem_filter.mp (hVU hu)
    have hS4 : (S.filter (I u)).card = 4 := (hU u huU).2
    have eA : (X ∩ P).filter (I u) = X.filter (I u) := by
      ext q; simp only [mem_filter, mem_inter]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hinv u hu q (hXS h1) h2⟩, h2⟩⟩
    have eB : ((S \ X) ∩ P).filter (I u) = (S \ X).filter (I u) := by
      ext q; simp only [mem_filter, mem_inter]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hinv u hu q (sdiff_subset h1) h2⟩, h2⟩⟩
    have hd : Disjoint (X.filter (I u)) ((S \ X).filter (I u)) := disjoint_filter_filter disjoint_sdiff
    have hdu := card_union_of_disjoint hd
    rw [← filter_union, union_sdiff_of_subset hXS] at hdu
    exact ⟨by rw [eA]; exact hX2, by rw [eB]; omega⟩
