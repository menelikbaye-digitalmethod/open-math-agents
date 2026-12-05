import OMAStatements.S_mo_371233

namespace OMA.P_mo_371233

open Finset OMA.S_mo_371233
open scoped FinsetFamily symmDiff

theorem centered_iff {n : ℕ} {a : Fin n → ℝ} {s : Finset (Fin n)} :
    s ∈ centered a ↔ |score a s| < 1 := by
  classical
  simp [centered]

theorem score_compl {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n)) :
    score a sᶜ = -score a s := by
  classical
  unfold score
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi]

theorem centered_compl {n : ℕ} {a : Fin n → ℝ} {s : Finset (Fin n)} :
    sᶜ ∈ centered a ↔ s ∈ centered a := by
  rw [centered_iff, centered_iff, score_compl, abs_neg]

theorem score_abs {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n)) :
    score (fun i => |a i|) (s ∆ (univ.filter fun i => a i < 0)) = score a s := by
  classical
  unfold score
  apply sum_congr rfl
  intro i _
  by_cases hs : i ∈ s
  · by_cases ha : a i < 0
    · simp [Finset.mem_symmDiff, hs, ha, abs_of_neg ha]
    · simp [Finset.mem_symmDiff, hs, ha, abs_of_nonneg (le_of_not_gt ha)]
  · by_cases ha : a i < 0
    · simp [Finset.mem_symmDiff, hs, ha, abs_of_neg ha]
    · simp [Finset.mem_symmDiff, hs, ha, abs_of_nonneg (le_of_not_gt ha)]

theorem centered_card_abs {n : ℕ} (a : Fin n → ℝ) :
    (centered a).card ≤ (centered (fun i => |a i|)).card := by
  classical
  let negs : Finset (Fin n) := univ.filter fun i => a i < 0
  let f := fun s : Finset (Fin n) => s ∆ negs
  have inj : Function.Injective f :=
    fun s t h => by simpa [f, symmDiff_symmDiff_cancel_right] using congrArg f h
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  rintro t ht
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  rw [centered_iff]
  change |score (fun i => |a i|) (s ∆ negs)| < 1
  rw [show score (fun i => |a i|) (s ∆ negs) = score a s from score_abs a s]
  exact centered_iff.mp hs

theorem antichain_centered {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 1 ≤ a i) :
    IsAntichain (· ⊆ ·) (centered a : Set (Finset (Fin n))) := by
  classical
  intro s hs t ht hne hst
  have hs' := abs_lt.mp (centered_iff.mp hs)
  have ht' := abs_lt.mp (centered_iff.mp ht)
  obtain ⟨i, his, hi⟩ := Finset.ssubset_iff.mp (ssubset_of_subset_of_ne hst hne)
  have hit : i ∈ t := hi (mem_insert_self _ _)
  let d := fun j : Fin n =>
    (if j ∈ t then a j else -a j) - (if j ∈ s then a j else -a j)
  have hd (j : Fin n) : 0 ≤ d j := by
    by_cases hsj : j ∈ s
    · simp [d, hsj, hst hsj]
    · by_cases htj : j ∈ t
      · simp [d, hsj, htj]
        linarith [ha j]
      · simp [d, hsj, htj]
  have hi : 2 ≤ d i := by
    simp [d, hit, his]
    linarith [ha i]
  have hle := hi.trans (single_le_sum (fun j _ => hd j) (mem_univ i))
  have hsum : (∑ j, d j) = score a t - score a s := by
    simp only [d, score, sum_sub_distrib]
  rw [hsum] at hle
  linarith

/-- An antichain above the middle of the odd Boolean lattice fits into its middle shadow. -/
theorem card_high_le {k : ℕ} {A : Finset (Finset (Fin (2 * k + 1)))}
    (hA : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin (2 * k + 1))))) :
    ∀ d ≤ k, (A.filter fun s => 2 * k + 1 - d ≤ s.card).card ≤
      (falling (2 * k + 1 - d) A).card := by
  classical
  intro d hd
  induction d with
  | zero =>
    rw [Nat.sub_zero]
    apply card_le_card
    intro s hs
    obtain ⟨hs, hl⟩ := mem_filter.mp hs
    have hu : s.card ≤ 2 * k + 1 := by simpa using card_le_univ s
    exact mem_falling.mpr ⟨⟨s, hs, Subset.rfl⟩, le_antisymm hu hl⟩
  | succ d ih =>
    let m := 2 * k + 1 - (d + 1)
    have hm : 2 * k + 1 - d = m + 1 := by dsimp [m]; omega
    have hsplit :
        (A.filter fun s => m ≤ s.card) =
          A # m ∪ (A.filter fun s => m + 1 ≤ s.card) := by
      ext s
      constructor
      · intro h
        obtain ⟨hs, hc⟩ := mem_filter.mp h
        by_cases he : s.card = m
        · exact mem_union_left _ (mem_slice.mpr ⟨hs, he⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hs, by omega⟩)
      · intro h
        rcases mem_union.mp h with hs | hs
        · obtain ⟨hs, he⟩ := mem_slice.mp hs
          exact mem_filter.mpr ⟨hs, by omega⟩
        · obtain ⟨hs, he⟩ := mem_filter.mp hs
          exact mem_filter.mpr ⟨hs, by omega⟩
    have hdis : Disjoint (A # m) (A.filter fun s => m + 1 ≤ s.card) := by
      rw [disjoint_left]
      intro s hs ht
      have h1 := (mem_slice.mp hs).2
      have h2 := (mem_filter.mp ht).2
      omega
    have hshadow := local_lubell_yamamoto_meshalkin_inequality_mul (sized_falling (m + 1) A)
    rw [Fintype.card_fin] at hshadow
    have hmul : 2 * k + 1 - (m + 1) + 1 ≤ m + 1 := by dsimp [m]; omega
    have hsle : (falling (m + 1) A).card ≤ (∂ (falling (m + 1) A)).card :=
      Nat.le_of_mul_le_mul_right (hshadow.trans (Nat.mul_le_mul_left _ hmul)) (by omega)
    have hip := ih (by omega)
    rw [hm] at hip
    change (A.filter fun s => m ≤ s.card).card ≤ (falling m A).card
    rw [hsplit, card_union_of_disjoint hdis, ← slice_union_shadow_falling_succ,
      card_union_of_disjoint (IsAntichain.disjoint_slice_shadow_falling hA)]
    exact Nat.add_le_add_left (hip.trans hsle) _

theorem card_centered_eq (k : ℕ) (a : Fin (2 * k + 1) → ℝ) :
    (centered a).card = 2 * ((centered a).filter fun s => k + 1 ≤ s.card).card := by
  classical
  let F := centered a
  let L := F.filter fun s => k + 1 ≤ s.card
  have he : Lᶜˢ = F.filter fun s => ¬ k + 1 ≤ s.card := by
    ext s
    simp only [mem_compls, L, mem_filter]
    change (sᶜ ∈ centered a ∧ k + 1 ≤ sᶜ.card) ↔
      (s ∈ centered a ∧ ¬ k + 1 ≤ s.card)
    rw [centered_compl, card_compl, Fintype.card_fin]
    have hs : s.card ≤ 2 * k + 1 := by simpa using card_le_univ s
    exact and_congr_right fun _ => by omega
  have h := card_filter_add_card_filter_not (s := F) (fun s => k + 1 ≤ s.card)
  change L.card + (F.filter fun s => ¬ k + 1 ≤ s.card).card = F.card at h
  rw [← he, card_compls] at h
  change F.card = 2 * L.card
  omega

theorem centered_pos_bound (k : ℕ) (a : Fin (2 * k + 1) → ℝ) (ha : ∀ i, 1 ≤ a i) :
    (centered a).card ≤ 2 * (2 * k).choose (k + 1) := by
  classical
  let F := centered a
  let L := F.filter fun s => k + 1 ≤ s.card
  let D := (falling (k + 1) L)ᶜˢ
  have hanti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (2 * k + 1)))) :=
    antichain_centered ha
  have hLanti : IsAntichain (· ⊆ ·) (L : Set (Finset (Fin (2 * k + 1)))) :=
    fun _ hs _ ht hne hsub => hanti (mem_filter.mp hs).1 (mem_filter.mp ht).1 hne hsub
  have hLc : L.card ≤ D.card := by
    have hv := card_high_le hLanti k le_rfl
    have he : 2 * k + 1 - k = k + 1 := by omega
    rw [he] at hv
    have hf : (L.filter fun s => k + 1 ≤ s.card) = L :=
      filter_eq_self.mpr fun _ hs => (mem_filter.mp hs).2
    rw [hf] at hv
    simpa [D] using hv
  have hDs : (D : Set (Finset (Fin (2 * k + 1)))).Sized k := by
    intro s hs
    have h := (mem_falling.mp (mem_compls.mp hs)).2
    rw [card_compl, Fintype.card_fin] at h
    have hle : s.card ≤ 2 * k + 1 := by simpa using card_le_univ s
    omega
  have hDi : (D : Set (Finset (Fin (2 * k + 1)))).Intersecting := by
    intro s hs t ht hst
    obtain ⟨⟨u, hu, hsu⟩, _⟩ := mem_falling.mp (mem_compls.mp hs)
    obtain ⟨⟨v, hv, htv⟩, _⟩ := mem_falling.mp (mem_compls.mp ht)
    have hsub : vᶜ ⊆ u := by
      intro i hi
      by_contra hniu
      have his : i ∈ s := by simpa using (show i ∈ (sᶜ)ᶜ from
        mem_compl.mpr fun hns => mem_compl.mp (mem_compl.mpr hniu) (hsu hns))
      have hit : i ∈ t := by
        by_contra hnit
        exact mem_compl.mp hi (htv (mem_compl.mpr hnit))
      exact disjoint_left.mp hst his hit
    have huv : vᶜ ≠ u := by
      intro h
      have h1 := (mem_filter.mp hu).2
      have h2 := (mem_filter.mp hv).2
      rw [← h, card_compl, Fintype.card_fin] at h1
      omega
    exact hanti (centered_compl.mpr (mem_filter.mp hv).1) (mem_filter.mp hu).1 huv hsub
  have hF : F.card = 2 * L.card := card_centered_eq k a
  cases k with
  | zero =>
    have hd0 : D.card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      have he := card_eq_zero.mp (hDs hs)
      exact hDi hs hs (by rw [he]; simp)
    change F.card ≤ 0
    rw [hF]
    omega
  | succ k =>
    have hEk := erdos_ko_rado hDi hDs (show k + 1 ≤ (2 * (k + 1) + 1) / 2 by omega)
    have he : (2 * (k + 1) + 1 - 1).choose (k + 1 - 1) =
        (2 * (k + 1)).choose (k + 1 + 1) := by
      have hs : 2 * (k + 1) - k = k + 1 + 1 := by omega
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← hs, Nat.choose_symm (by omega)]
    rw [he] at hEk
    change F.card ≤ 2 * (2 * (k + 1)).choose (k + 1 + 1)
    omega

theorem score_eq_subset {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n)) :
    score a s = 2 * (∑ i ∈ s, a i) - ∑ i, a i := by
  unfold score
  calc
    (∑ i, if i ∈ s then a i else -a i) =
        ∑ i, ((if i ∈ s then 2 * a i else 0) - a i) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [hi] <;> ring
    _ = _ := by rw [sum_sub_distrib, sum_ite_mem, univ_inter, mul_sum]

theorem count_witness (k : ℕ) :
    (centered (fun i : Fin (2 * k + 1) => if i = 0 then 2 else 1)).card =
      2 * (2 * k).choose (k + 1) := by
  classical
  let a : Fin (2 * k + 1) → ℝ := fun i => if i = 0 then 2 else 1
  have hsum (s : Finset (Fin (2 * k + 1))) :
      (∑ i ∈ s, a i) = (s.card : ℝ) + if 0 ∈ s then 1 else 0 := by
    have he (i : Fin (2 * k + 1)) : a i = 1 + (if i = 0 then 1 else 0) := by
      by_cases hi : i = 0 <;> norm_num [a, hi]
    simp only [he, sum_add_distrib]
    simp
  have ht : (∑ i, a i) = (2 * (k : ℝ) + 1) + 1 := by
    simp [hsum]
  have hfilter : ((centered a).filter fun s => k + 1 ≤ s.card) =
      (univ.erase 0).powersetCard (k + 1) := by
    ext s
    rw [mem_filter, centered_iff, mem_powersetCard, score_eq_subset, hsum, ht]
    have hs : s ⊆ univ.erase 0 ↔ 0 ∉ s := by
      constructor
      · intro h hn
        exact (notMem_erase 0 univ) (h hn)
      · intro h i hi
        exact mem_erase.mpr ⟨fun he => h (he ▸ hi), mem_univ _⟩
    rw [hs]
    by_cases h0 : (0 : Fin (2 * k + 1)) ∈ s
    · simp only [h0, if_true, not_true_eq_false, false_and, iff_false, not_and]
      intro h hc
      have hl := (abs_lt.mp h).2
      have hc' : (k : ℝ) + 1 ≤ (s.card : ℝ) := by exact_mod_cast hc
      linarith
    · simp only [h0, if_false, not_false_eq_true, true_and, add_zero]
      constructor
      · rintro ⟨h, hk⟩
        have hl := (abs_lt.mp h).2
        by_contra hn
        have hge : k + 2 ≤ s.card := by omega
        have hge' : (k : ℝ) + 2 ≤ (s.card : ℝ) := by exact_mod_cast hge
        linarith
      · intro hc
        refine ⟨?_, le_of_eq hc.symm⟩
        rw [hc]
        have hz : 2 * ((k + 1 : ℕ) : ℝ) - (2 * (k : ℝ) + 1 + 1) = 0 := by
          push_cast
          ring
        rw [hz]
        norm_num
  change (centered a).card = 2 * (2 * k).choose (k + 1)
  rw [card_centered_eq, hfilter, card_powersetCard, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]

end OMA.P_mo_371233

open OMA.P_mo_371233

theorem OMA.solution : type_of% @OMA.S_mo_371233.main := by
  intro k
  refine ⟨?_, count_witness k⟩
  intro a ha
  exact (centered_card_abs a).trans (centered_pos_bound k _ ha)
