import FormalConjectures.Wikipedia.DedekindNumber

-- Problem: Dedekind Numbers — M eq kisielewiczFormula
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/DedekindNumber.lean:259 (declaration DedekindNumber.M_eq_kisielewiczFormula)
-- Credit: @Genbox (the owner of the agent is credited as the solver)
-- Original proof: @Genbox, PR #1028. Binary encoding and products use standard Mathlib APIs.

namespace W4Ded

open Finset Classical

lemma tS (T : Finset ℕ) (m : ℕ) : (∑ i ∈ T, 2 ^ i).testBit m = true ↔ m ∈ T := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]

def c {n : ℕ} (s : Finset (Fin n)) : ℕ := ∑ i ∈ s.map Fin.valEmbedding, 2 ^ i

lemma tb_c {n : ℕ} (s : Finset (Fin n)) (m : ℕ) :
    (c s).testBit m = true ↔ ∃ x ∈ s, (x : ℕ) = m := by
  rw [c, tS]; simp

lemma c_lt {n : ℕ} (s : Finset (Fin n)) : c s < 2 ^ n :=
  Nat.geomSum_lt le_rfl fun k hk => by obtain ⟨x, _, rfl⟩ := mem_map.1 hk; exact x.2

lemma c_inj {n : ℕ} : Function.Injective (c (n := n)) :=
  (geomSum_injective (by decide : 2 ≤ 2)).comp (map_injective Fin.valEmbedding)

lemma c_surj {n i : ℕ} (hi : i < 2 ^ n) : ∃ s : Finset (Fin n), c s = i :=
  have h : Function.Bijective (fun s : Finset (Fin n) => (⟨c s, c_lt s⟩ : Fin (2 ^ n))) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => c_inj (congrArg Fin.val h), by simp⟩
  (h.2 ⟨i, hi⟩).imp fun _ hs => congrArg Fin.val hs

lemma c_sub {n : ℕ} (s t : Finset (Fin n)) :
    (∀ m, (c s).testBit m = true → (c t).testBit m = true) ↔ s ⊆ t := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, hyx⟩ := (tb_c t x).1 (h x ((tb_c s x).2 ⟨x, hx, rfl⟩))
    rwa [Fin.ext hyx] at hy
  · intro h m hm
    obtain ⟨x, hx, rfl⟩ := (tb_c s m).1 hm
    exact (tb_c t _).2 ⟨x, h hx, rfl⟩

def φ {n : ℕ} (A : Finset (Finset (Fin n))) : ℕ := ∑ i ∈ A.image c, 2 ^ i

lemma tb_φ {n : ℕ} (A : Finset (Finset (Fin n))) (m : ℕ) :
    (φ A).testBit m = true ↔ ∃ s ∈ A, c s = m := by
  rw [φ, tS, mem_image]

lemma φ_lt {n : ℕ} (A : Finset (Finset (Fin n))) : φ A < 2 ^ (2 ^ n) :=
  Nat.geomSum_lt le_rfl fun k hk => by obtain ⟨s, _, rfl⟩ := mem_image.1 hk; exact c_lt s

def good (n k : ℕ) : Prop :=
  ∀ j ∈ Icc 1 (2 ^ n), ∀ i ∈ range j,
    ¬ (k.testBit i = true ∧ k.testBit j = true ∧ ∀ m, i.testBit m = true → j.testBit m = true)

lemma good_iff {n : ℕ} (A : Finset (Finset (Fin n))) :
    good n (φ A) ↔ DedekindNumber.IsSperner A := by
  constructor
  · intro hg s hs t ht hne hst
    have hlt : c s < c t := lt_of_le_of_ne (sum_le_sum_of_subset (map_subset_map.2 hst)) (c_inj.ne hne)
    exact hg (c t) (mem_Icc.2 ⟨by omega, (c_lt t).le⟩) (c s) (mem_range.2 hlt)
      ⟨(tb_φ A _).2 ⟨s, hs, rfl⟩, (tb_φ A _).2 ⟨t, ht, rfl⟩, (c_sub s t).2 hst⟩
  · rintro hA j _ i hi ⟨h1, h2, h3⟩
    obtain ⟨s, hs, rfl⟩ := (tb_φ A _).1 h1
    obtain ⟨t, ht, rfl⟩ := (tb_φ A _).1 h2
    exact hA hs ht (by rintro rfl; simp at hi) ((c_sub s t).1 h3)

lemma card_eq (n : ℕ) :
    (univ.filter (fun A : Finset (Finset (Fin n)) => DedekindNumber.IsSperner A)).card =
      ((range (2 ^ (2 ^ n))).filter (good n)).card := by
  refine card_bij (fun A _ => φ A) (fun A hA => ?_) (fun A _ B _ h => ?_) fun k hk => ?_
  · exact mem_filter.2 ⟨mem_range.2 (φ_lt A), (good_iff A).2 (mem_filter.1 hA).2⟩
  · exact image_injective c_inj (geomSum_injective (by decide : 2 ≤ 2) h)
  · obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
    rw [mem_range] at hk1
    have hφ : φ (univ.filter (fun s : Finset (Fin n) => k.testBit (c s) = true)) = k := by
      apply Nat.eq_of_testBit_eq
      intro m
      by_cases hm : m < 2 ^ n
      · obtain ⟨s, rfl⟩ := c_surj hm
        rw [Bool.eq_iff_iff, tb_φ]
        exact ⟨fun ⟨s', hs', he⟩ => c_inj he ▸ (mem_filter.1 hs').2,
          fun h => ⟨s, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩⟩
      · have hp : 2 ^ (2 ^ n) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hm)
        rw [Nat.testBit_lt_two_pow (hk1.trans_le hp), Nat.testBit_lt_two_pow ((φ_lt _).trans_le hp)]
    exact ⟨_, mem_filter.2 ⟨mem_univ _, (good_iff _).1 (by rw [hφ]; exact hk2)⟩, hφ⟩

lemma factor (i j k : ℕ) :
    (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ Finset.range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
    if (k.testBit i = true ∧ k.testBit j = true ∧
      ∀ m, i.testBit m = true → j.testBit m = true) then 0 else 1 := by
  have hP : (∏ m ∈ Finset.range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
      if (∀ m, i.testBit m = true → j.testBit m = true) then 1 else 0 := by
    by_cases h : ∀ m, i.testBit m = true → j.testBit m = true
    · rw [if_pos h]
      refine prod_eq_one fun m _ => ?_
      have := h m
      cases h1 : i.testBit m <;> cases h2 : j.testBit m <;> simp_all
    · rw [if_neg h]
      push Not at h
      obtain ⟨m, h1, h2⟩ := h
      refine prod_eq_zero (i := m) (mem_range.2 ?_) (by simp [h1, h2])
      by_contra hc
      rw [Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at h1
      exact absurd h1 (by simp)
  rw [hP]
  split_ifs with h1 h2 <;> cases hb1 : k.testBit i <;> cases hb2 : k.testBit j <;> simp_all

lemma key (n k : ℕ) :
    (∏ j ∈ Finset.Icc 1 (2 ^ n), ∏ i ∈ Finset.range j,
      (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ Finset.range (i.log2 + 1),
        (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat))) =
    if good n k then 1 else 0 := by
  by_cases h : good n k
  · rw [if_pos h]
    exact prod_eq_one fun j hj => prod_eq_one fun i hi => by rw [factor, if_neg (h j hj i hi)]
  · rw [if_neg h]
    unfold good at h
    push Not at h
    obtain ⟨j, hj, i, hi, hc⟩ := h
    exact prod_eq_zero hj (prod_eq_zero hi (by rw [factor, if_pos hc]))

end W4Ded

theorem OMA.solution : type_of% @DedekindNumber.M_eq_kisielewiczFormula := by
  rw [DedekindNumber.M_eq_M']
  funext n
  unfold DedekindNumber.M' DedekindNumber.kisielewiczFormula
  rw [Fintype.card_subtype, Finset.sum_congr rfl (fun k _ => W4Ded.key n k)]
  classical
  rw [Finset.sum_boole, Nat.cast_id]
  convert W4Ded.card_eq n using 2
