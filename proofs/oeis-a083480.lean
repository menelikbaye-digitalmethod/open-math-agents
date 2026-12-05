import OMAStatements.S_oeis_a083480

namespace OMA.P_oeis_a083480

open OMA.S_oeis_a083480

private def BoxPart (j r c : ℕ) : Finset (Nat.Partition j) :=
  Finset.univ.filter (fun p => (∀ x ∈ p.parts, x ≤ r) ∧ Multiset.card p.parts ≤ c)

private lemma boxPart_zero_left (j c : ℕ) :
    (BoxPart j 0 c).card = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj
    rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨⟨0, fun h => by simp at h, rfl⟩, ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨?_, fun p _ => ?_⟩
    · simp only [BoxPart, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ hx => by simp at hx, by simp⟩
    · apply Nat.Partition.ext
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      have hpos := p.parts_pos hx
      have hsum : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at hsum
      omega
  · rw [if_neg hj, Finset.card_eq_zero, BoxPart, Finset.filter_eq_empty_iff]
    intro p _ ⟨hr, _⟩
    have hne : p.parts ≠ 0 := by
      intro h0
      have hsum := p.parts_sum
      rw [h0, Multiset.sum_zero] at hsum
      exact hj hsum.symm
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := p.parts_pos hx
    have hle := hr x hx
    omega

private lemma gauss_coeff (k m j : ℕ) :
    (gauss k m).coeff j = if m ≤ k then (BoxPart j m (k - m)).card else 0 := by
  induction k generalizing m j with
  | zero =>
    cases m with
    | zero =>
      simp only [gauss, Polynomial.coeff_one, le_refl, ↓reduceIte, Nat.sub_zero, boxPart_zero_left]
    | succ m' =>
      simp [gauss]
  | succ k' ih =>
    cases m with
    | zero =>
      simp only [gauss, Polynomial.coeff_one, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
        boxPart_zero_left]
    | succ m' =>
      rw [gauss, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
      by_cases hmk : m' + 1 ≤ k' + 1
      · rw [if_pos hmk]
        have hmk' : m' ≤ k' := Nat.le_of_succ_le_succ hmk
        rw [ih m' j, if_pos hmk']
        have hsub : k' + 1 - (m' + 1) = k' - m' := Nat.succ_sub_succ k' m'
        rw [hsub]
        by_cases hc : k' - m' = 0
        · have hnot : ¬ (m' + 1 ≤ k') := by omega
          rw [ih (m' + 1) (j - (m' + 1)), if_neg hnot]
          simp only [ite_self, add_zero, hc]
          congr 1
          ext p
          simp only [BoxPart, Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero,
            Multiset.card_eq_zero]
          constructor
          · rintro ⟨_, h0⟩; rw [h0]; exact ⟨fun _ hx => by simp at hx, rfl⟩
          · rintro ⟨_, h0⟩; rw [h0]; exact ⟨fun _ hx => by simp at hx, rfl⟩
        · have hmk1 : m' + 1 ≤ k' := by omega
          rw [ih (m' + 1) (j - (m' + 1)), if_pos hmk1]
          have hc1 : k' - (m' + 1) = k' - m' - 1 := by omega
          rw [hc1]
          by_cases hj : m' + 1 ≤ j
          · rw [if_pos hj]
            have hsplit := Finset.card_filter_add_card_filter_not
              (s := BoxPart j (m' + 1) (k' - m')) (fun p => m' + 1 ∉ p.parts)
            have hA : (BoxPart j (m' + 1) (k' - m')).filter (fun p => m' + 1 ∉ p.parts) =
                BoxPart j m' (k' - m') := by
              ext p
              simp only [BoxPart, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨h1, h2⟩, hnot⟩
                refine ⟨fun x hx => ?_, h2⟩
                have hle := h1 x hx
                have hne : x ≠ m' + 1 := fun heq => hnot (heq ▸ hx)
                omega
              · rintro ⟨h1, h2⟩
                refine ⟨⟨fun x hx => le_trans (h1 x hx) (Nat.le_succ m'), h2⟩, fun hm => ?_⟩
                have := h1 (m' + 1) hm
                omega
            have hB : (BoxPart j (m' + 1) (k' - m')).filter (fun p => ¬ (m' + 1 ∉ p.parts)) =
                (BoxPart j (m' + 1) (k' - m')).filter (fun p => m' + 1 ∈ p.parts) := by
              ext p
              simp
            rw [← hsplit, hA, hB]
            congr 1
            refine Finset.card_bij
              (i := fun q hq => ⟨(m' + 1) ::ₘ q.parts,
                fun h => by
                  rw [Multiset.mem_cons] at h
                  rcases h with rfl | hqmem
                  · exact Nat.succ_pos m'
                  · exact q.parts_pos hqmem,
                by
                  rw [Multiset.sum_cons, q.parts_sum]
                  omega⟩)
              (hi := fun q hq => ?_)
              (i_inj := fun q₁ _ q₂ _ heq => ?_)
              (i_surj := fun p hp => ?_)
            · simp only [BoxPart, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              refine ⟨⟨fun x hx => ?_, ?_⟩, Multiset.mem_cons_self _ _⟩
              · rw [Multiset.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact le_rfl
                · exact hq.1 x hx'
              · rw [Multiset.card_cons]
                have := hq.2
                omega
            · apply Nat.Partition.ext
              have hparts : (m' + 1) ::ₘ q₁.parts = (m' + 1) ::ₘ q₂.parts :=
                congrArg Nat.Partition.parts heq
              exact (Multiset.cons_inj_right (m' + 1)).mp hparts
            · simp only [BoxPart, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              have hpos : ∀ {i : ℕ}, i ∈ p.parts.erase (m' + 1) → 0 < i := fun hi =>
                p.parts_pos (Multiset.mem_of_mem_erase hi)
              have hsum : (p.parts.erase (m' + 1)).sum = j - (m' + 1) := by
                have hs := Multiset.sum_erase hp.2
                rw [p.parts_sum] at hs
                omega
              refine ⟨⟨p.parts.erase (m' + 1), hpos, hsum⟩, ?_, ?_⟩
              · simp only [BoxPart, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨fun x hx => hp.1.1 x (Multiset.mem_of_mem_erase hx), ?_⟩
                rw [Multiset.card_erase_of_mem hp.2, Nat.pred_eq_sub_one]
                have := hp.1.2
                omega
              · apply Nat.Partition.ext
                exact Multiset.cons_erase hp.2
          · rw [if_neg hj, add_zero]
            congr 1
            ext p
            simp only [BoxPart, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨fun x hx => le_trans (h1 x hx) (Nat.le_succ m'), h2⟩
            · rintro ⟨h1, h2⟩
              refine ⟨fun x hx => ?_, h2⟩
              have hle := h1 x hx
              have hsum : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
              rw [p.parts_sum] at hsum
              omega
      · rw [if_neg hmk]
        have hnot1 : ¬ (m' ≤ k') := by omega
        have hnot2 : ¬ (m' + 1 ≤ k') := by omega
        rw [ih m' j, if_neg hnot1, ih (m' + 1) (j - (m' + 1)), if_neg hnot2]
        simp

private def HookPart (n j : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun p =>
    (n : ℤ) - (p.parts.sup : ℕ) - (Multiset.card p.parts : ℤ) + 1 = j)

private def HookSumSet (N j : ℕ) : Finset (ℕ × Nat.Partition j) :=
  ((Finset.range (N - j + 1)).product Finset.univ).filter
    (fun q => q.2 ∈ BoxPart j q.1 (N - j - q.1))

private lemma hookSumSet_card (N j : ℕ) :
    (HookSumSet N j).card = ∑ m ∈ Finset.range (N - j + 1), (BoxPart j m (N - j - m)).card := by
  have heq : HookSumSet N j = (Finset.range (N - j + 1)).biUnion
      (fun m => (BoxPart j m (N - j - m)).image (fun mu => (m, mu))) := by
    ext ⟨m, mu⟩
    simp only [HookSumSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hm, hmu⟩
      exact ⟨m, Finset.mem_range.mp (Finset.mem_product.mp hm).1, mu, hmu, rfl⟩
    · rintro ⟨m', hm', mu', hmu', hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm', Finset.mem_univ _⟩, hmu'⟩
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m _ => ?_
    exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro m₁ _ m₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ ha hb
    simp only [Finset.mem_image] at ha hb
    obtain ⟨_, _, h1⟩ := ha
    obtain ⟨_, _, h2⟩ := hb
    exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)

private lemma multiset_sup_mem_of_ne_zero (s : Multiset ℕ) (hs : s ≠ 0) : s.sup ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | @cons a t ih =>
    by_cases ht : t = 0
    · subst ht; simp
    · have hmem := ih ht
      rw [Multiset.sup_cons]
      rcases le_total a t.sup with h | h
      · rw [sup_eq_right.mpr h]; exact Multiset.mem_cons_of_mem hmem
      · rw [sup_eq_left.mpr h]; exact Multiset.mem_cons_self _ _

private lemma multiset_sum_filter_ne_zero (t : Multiset ℕ) :
    (t.filter (· ≠ 0)).sum = t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases ha : a = 0
    · subst ha; simp [ih]
    · simp [ha, ih]

private lemma multiset_filter_ne_one_add_replicate (q : Multiset ℕ) :
    q.filter (· ≠ 1) + Multiset.replicate (q.count 1) 1 = q := by
  ext a
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases ha : a = 1
  · subst ha; simp
  · simp [ha, Ne.symm ha]

private lemma multiset_sum_map_add_one (s : Multiset ℕ) :
    (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih => simp [ih]; omega

private lemma a049597_eq_hookPart_card (N j : ℕ) (hj : j ≤ N) :
    A049597 N (N - j) = (HookPart (N + 1) j).card := by
  have h1 : A049597 N (N - j) = (HookSumSet N j).card := by
    rw [A049597, Polynomial.finsetSum_coeff, show N - (N - j) = j by omega, hookSumSet_card]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [gauss_coeff, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  rw [h1]
  symm
  refine Finset.card_bij
    (i := fun p hp => by
      have hp' := (Finset.mem_filter.mp hp).2
      have hne : p.parts ≠ 0 := by
        intro h0
        have hs := p.parts_sum
        rw [h0, Multiset.sum_zero] at hs
        omega
      let s := p.parts.sup
      have hs_mem : s ∈ p.parts := multiset_sup_mem_of_ne_zero p.parts hne
      have hs_pos : 1 ≤ s := p.parts_pos hs_mem
      let q := p.parts.erase s
      have hq_pos : ∀ x ∈ q, 1 ≤ x := fun x hx => p.parts_pos (Multiset.mem_of_mem_erase hx)
      have hq_sum : (q.map (· - 1)).sum + q.card = q.sum := by
        have hm1 : (q.map (· - 1)).map (· + 1) = q := by
          rw [Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id q]
          refine Multiset.map_congr rfl fun x hx => ?_
          exact Nat.sub_add_cancel (hq_pos x hx)
        have hm2 := congrArg Multiset.sum hm1
        rw [multiset_sum_map_add_one, Multiset.card_map] at hm2
        exact hm2
      have hsum_eq : ((q.map (· - 1)).filter (· ≠ 0)).sum = j := by
        rw [multiset_sum_filter_ne_zero]
        have hqs := Multiset.sum_erase hs_mem
        rw [p.parts_sum] at hqs
        have hqc := Multiset.card_erase_of_mem hs_mem
        have hpc : 1 ≤ p.parts.card := Multiset.card_pos.mpr hne
        dsimp [q, s] at hq_sum hqs hqc ⊢
        omega
      exact (s - 1, ⟨(q.map (· - 1)).filter (· ≠ 0),
        fun hi => Nat.pos_of_ne_zero (Multiset.mem_filter.mp hi).2, hsum_eq⟩))
    (hi := fun p hp => ?_)
    (i_inj := fun p₁ hp₁ p₂ hp₂ heq => ?_)
    (i_surj := fun q hq => ?_)
  · simp only [HookPart, HookSumSet, BoxPart, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : p.parts ≠ 0 := by
      intro h0; have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
    have hs_mem : p.parts.sup ∈ p.parts := multiset_sup_mem_of_ne_zero p.parts hne
    have hs_pos : 1 ≤ p.parts.sup := p.parts_pos hs_mem
    have hpc : 1 ≤ p.parts.card := Multiset.card_pos.mpr hne
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩,
      ⟨fun x hx => ?_, ?_⟩⟩
    · simp only [Multiset.mem_filter, Multiset.mem_map] at hx
      obtain ⟨⟨y, hy, rfl⟩, _⟩ := hx
      have hle : y ≤ p.parts.sup := Multiset.le_sup (Multiset.mem_of_mem_erase hy)
      omega
    · calc (((p.parts.erase p.parts.sup).map (· - 1)).filter (· ≠ 0)).card
          ≤ ((p.parts.erase p.parts.sup).map (· - 1)).card :=
            Multiset.card_le_card (Multiset.filter_le _ _)
        _ = (p.parts.erase p.parts.sup).card := Multiset.card_map _ _
        _ = p.parts.card - 1 := by rw [Multiset.card_erase_of_mem hs_mem, Nat.pred_eq_sub_one]
        _ ≤ N - j - (p.parts.sup - 1) := by omega
  · have hm : p₁.parts.sup - 1 = p₂.parts.sup - 1 := (Prod.mk.inj heq).1
    have hne₁ : p₁.parts ≠ 0 := by
      intro h0; have hs := p₁.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
    have hne₂ : p₂.parts ≠ 0 := by
      intro h0; have hs := p₂.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
    have hs₁ := multiset_sup_mem_of_ne_zero p₁.parts hne₁
    have hs₂ := multiset_sup_mem_of_ne_zero p₂.parts hne₂
    have hpos₁ : 1 ≤ p₁.parts.sup := p₁.parts_pos hs₁
    have hpos₂ : 1 ≤ p₂.parts.sup := p₂.parts_pos hs₂
    have hsup : p₁.parts.sup = p₂.parts.sup := by omega
    have hmu : (((p₁.parts.erase p₁.parts.sup).map (· - 1)).filter (· ≠ 0)) =
        (((p₂.parts.erase p₂.parts.sup).map (· - 1)).filter (· ≠ 0)) :=
      congrArg Nat.Partition.parts (Prod.mk.inj heq).2
    have hfilt_eq : ∀ p : Nat.Partition (N + 1),
        (((p.parts.erase p.parts.sup).map (· - 1)).filter (· ≠ 0)).map (· + 1) =
          (p.parts.erase p.parts.sup).filter (· ≠ 1) := by
      intro p
      rw [Multiset.filter_map, Multiset.map_map]
      have hfin : (p.parts.erase p.parts.sup).filter ((fun x : ℕ => x ≠ 0) ∘ (· - 1)) =
          (p.parts.erase p.parts.sup).filter (· ≠ 1) := by
        ext a
        rw [Multiset.count_filter, Multiset.count_filter]
        by_cases ha : a = 0
        · subst ha
          have ha0 : 0 ∉ p.parts.erase p.parts.sup := fun hm =>
            Nat.lt_irrefl 0 (p.parts_pos (Multiset.mem_of_mem_erase hm))
          simp [Multiset.count_eq_zero.mpr ha0]
        · have heq_p : (a - 1 ≠ 0) ↔ (a ≠ 1) := by omega
          simp [heq_p]
      rw [hfin]
      conv_rhs => rw [← Multiset.map_id ((p.parts.erase p.parts.sup).filter (· ≠ 1))]
      refine Multiset.map_congr rfl fun x hx => ?_
      have hx_mem := (Multiset.mem_filter.mp hx).1
      have hxp := p.parts_pos (Multiset.mem_of_mem_erase hx_mem)
      dsimp only [Function.comp_apply, id_eq]
      omega
    have hfilts : (p₁.parts.erase p₁.parts.sup).filter (· ≠ 1) =
        (p₂.parts.erase p₂.parts.sup).filter (· ≠ 1) := by
      rw [← hfilt_eq p₁, ← hfilt_eq p₂, hmu]
    have hcard₁ : p₁.parts.card = p₂.parts.card := by
      have hp₁ := (Finset.mem_filter.mp hp₁).2
      have hp₂ := (Finset.mem_filter.mp hp₂).2
      omega
    have herase_card : (p₁.parts.erase p₁.parts.sup).card =
        (p₂.parts.erase p₂.parts.sup).card := by
      rw [Multiset.card_erase_of_mem hs₁, Multiset.card_erase_of_mem hs₂, hcard₁]
    have hcount_one : ∀ q : Multiset ℕ, q.card = (q.filter (· ≠ 1)).card + q.count 1 := by
      intro q
      conv_lhs => rw [← multiset_filter_ne_one_add_replicate q]
      rw [Multiset.card_add, Multiset.card_replicate]
    have hc1 : (p₁.parts.erase p₁.parts.sup).count 1 = (p₂.parts.erase p₂.parts.sup).count 1 := by
      have hc_a := hcount_one (p₁.parts.erase p₁.parts.sup)
      have hc_b := hcount_one (p₂.parts.erase p₂.parts.sup)
      rw [herase_card, hfilts] at hc_a
      omega
    have herase_eq : p₁.parts.erase p₁.parts.sup = p₂.parts.erase p₂.parts.sup := by
      rw [← multiset_filter_ne_one_add_replicate (p₁.parts.erase p₁.parts.sup),
        ← multiset_filter_ne_one_add_replicate (p₂.parts.erase p₂.parts.sup), hfilts, hc1]
    apply Nat.Partition.ext
    rw [← Multiset.cons_erase hs₁, ← Multiset.cons_erase hs₂, herase_eq, hsup]
  · rcases q with ⟨m, mu⟩
    simp only [HookSumSet, BoxPart, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨hm_mem, hmu_le, hmu_card⟩
    have hm : m ≤ N - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hm_mem).1)
    let z := (N - j - m) - mu.parts.card
    let p_parts : Multiset ℕ :=
      (m + 1) ::ₘ (mu.parts.map (· + 1) + Multiset.replicate z 1)
    have hp_pos : ∀ {i : ℕ}, i ∈ p_parts → 0 < i := by
      intro i hi
      simp only [p_parts, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_map,
        Multiset.mem_replicate] at hi
      rcases hi with rfl | ⟨y, _, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hp_sum : p_parts.sum = N + 1 := by
      simp only [p_parts, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
        mul_one]
      have hms : (mu.parts.map (· + 1)).sum = mu.parts.sum + mu.parts.card :=
        multiset_sum_map_add_one mu.parts
      rw [hms, mu.parts_sum]
      omega
    let p : Nat.Partition (N + 1) := ⟨p_parts, hp_pos, hp_sum⟩
    have hp_sup : p.parts.sup = m + 1 := by
      apply le_antisymm
      · rw [Multiset.sup_le]
        intro b hb
        simp only [p, p_parts, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_map,
          Multiset.mem_replicate] at hb
        rcases hb with rfl | ⟨y, hy, rfl⟩ | ⟨_, rfl⟩
        · exact le_rfl
        · exact Nat.succ_le_succ (hmu_le y hy)
        · exact Nat.succ_pos m
      · exact Multiset.le_sup (Multiset.mem_cons_self _ _)
    have hp_card : p.parts.card = N - j - m + 1 := by
      simp only [p, p_parts, Multiset.card_cons, Multiset.card_add, Multiset.card_map,
        Multiset.card_replicate]
      omega
    have hp_mem : p ∈ HookPart (N + 1) j := by
      simp only [HookPart, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hp_sup, hp_card]
      omega
    refine ⟨p, hp_mem, ?_⟩
    apply Prod.ext
    · dsimp only
      rw [hp_sup]
      omega
    · apply Nat.Partition.ext
      dsimp only
      rw [hp_sup]
      have herase : p.parts.erase (m + 1) = mu.parts.map (· + 1) + Multiset.replicate z 1 :=
        Multiset.erase_cons_head _ _
      rw [herase, Multiset.map_add, Multiset.filter_add, Multiset.map_map]
      have hzero_rep : ((Multiset.replicate z 1).map (· - 1)).filter (· ≠ 0) = 0 := by
        rw [Multiset.map_replicate, Multiset.filter_eq_nil]
        intro a ha
        simp only [Multiset.mem_replicate, ne_eq] at ha
        simp [ha.2]
      have hid_mu : mu.parts.map ((· - 1) ∘ (· + 1)) = mu.parts := by
        conv_rhs => rw [← Multiset.map_id mu.parts]
        refine Multiset.map_congr rfl fun y _ => rfl
      have hpos_mu : mu.parts.filter (· ≠ 0) = mu.parts := by
        rw [Multiset.filter_eq_self]
        intro y hy
        exact Nat.ne_of_gt (mu.parts_pos hy)
      rw [hid_mu, hpos_mu, hzero_rep, add_zero]

private lemma hookPart_empty_of_gt (N j : ℕ) (hj : N < j) :
    HookPart (N + 1) j = ∅ := by
  rw [HookPart, Finset.filter_eq_empty_iff]
  intro p _ h
  have hne : p.parts ≠ 0 := by
    intro h0
    have hs := p.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    omega
  have hs_pos : 1 ≤ p.parts.sup := p.parts_pos (multiset_sup_mem_of_ne_zero p.parts hne)
  have hpc : 1 ≤ p.parts.card := Multiset.card_pos.mpr hne
  omega

private lemma hookPart_nonempty_pred (N j : ℕ) (hN : j + 1 ≤ N)
    (hne : (HookPart (N + 1) (j + 1)).Nonempty) :
    (HookPart (N + 1) j).Nonempty := by
  rw [← Finset.card_pos, ← a049597_eq_hookPart_card N (j + 1) hN,
    A049597, Polynomial.finsetSum_coeff, show N - (N - (j + 1)) = j + 1 by omega] at hne
  have hne_ex : ∃ m ∈ Finset.range (N - (j + 1) + 1),
      0 < (gauss (N - (j + 1)) m).coeff (j + 1) := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ m ∈ Finset.range (N - (j + 1) + 1),
        (gauss (N - (j + 1)) m).coeff (j + 1) = 0 := fun m hm =>
      Nat.eq_zero_of_le_zero (hnone m hm)
    rw [Finset.sum_eq_zero hzero] at hne
    exact Nat.lt_irrefl 0 hne
  obtain ⟨m, hm, hmpos⟩ := hne_ex
  have hm_le : m ≤ N - (j + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [gauss_coeff, if_pos hm_le, Finset.card_pos] at hmpos
  obtain ⟨mu, hmu⟩ := hmpos
  simp only [BoxPart, Finset.mem_filter, Finset.mem_univ, true_and] at hmu
  have hmu_ne : mu.parts ≠ 0 := by
    intro h0
    have hs := mu.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    omega
  obtain ⟨x₀, hx₀⟩ := Multiset.exists_mem_of_ne_zero hmu_ne
  have hx₀_pos : 1 ≤ x₀ := mu.parts_pos hx₀
  let mu_parts' : Multiset ℕ :=
    if x₀ = 1 then mu.parts.erase 1 else (x₀ - 1) ::ₘ (mu.parts.erase x₀)
  have hmu'_pos : ∀ {i : ℕ}, i ∈ mu_parts' → 0 < i := by
    intro i hi
    dsimp [mu_parts'] at hi
    split_ifs at hi with hx1
    · exact mu.parts_pos (Multiset.mem_of_mem_erase hi)
    · rw [Multiset.mem_cons] at hi
      rcases hi with rfl | hi'
      · omega
      · exact mu.parts_pos (Multiset.mem_of_mem_erase hi')
  have hmu'_sum : mu_parts'.sum = j := by
    dsimp [mu_parts']
    split_ifs with hx1
    · subst hx1
      have hs := Multiset.sum_erase hx₀
      rw [mu.parts_sum] at hs
      omega
    · have hs := Multiset.sum_erase hx₀
      rw [mu.parts_sum] at hs
      rw [Multiset.sum_cons]
      omega
  let mu' : Nat.Partition j := ⟨mu_parts', hmu'_pos, hmu'_sum⟩
  have hmu'_mem : mu' ∈ BoxPart j m (N - j - m) := by
    simp only [BoxPart, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro i hi
      dsimp [mu', mu_parts'] at hi
      split_ifs at hi with hx1
      · exact hmu.1 i (Multiset.mem_of_mem_erase hi)
      · rw [Multiset.mem_cons] at hi
        rcases hi with rfl | hi'
        · exact le_trans (Nat.sub_le x₀ 1) (hmu.1 x₀ hx₀)
        · exact hmu.1 i (Multiset.mem_of_mem_erase hi')
    · dsimp [mu', mu_parts']
      have hsub : N - (j + 1) - m ≤ N - j - m :=
        Nat.sub_le_sub_right (Nat.sub_le_sub_left (Nat.le_succ j) N) m
      have hcard_le : mu.parts.card ≤ N - j - m := le_trans hmu.2 hsub
      split_ifs with hx1
      · rw [Multiset.card_erase_of_mem (hx1 ▸ hx₀), Nat.pred_eq_sub_one]
        omega
      · rw [Multiset.card_cons, Multiset.card_erase_of_mem hx₀, Nat.pred_eq_sub_one]
        have hcp : 1 ≤ mu.parts.card := Multiset.card_pos.mpr hmu_ne
        omega
  rw [← Finset.card_pos, ← a049597_eq_hookPart_card N j (by omega),
    A049597, Polynomial.finsetSum_coeff, show N - (N - j) = j by omega]
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
  rw [gauss_coeff, if_pos (by omega), Finset.card_pos]
  exact ⟨mu', hmu'_mem⟩

private lemma getD_filter_ne_zero (l : List ℕ)
    (hl : ∀ i (hi : i + 1 < l.length), l[i]'(by omega) = 0 → l[i + 1]'hi = 0) (k : ℕ) :
    (l.filter (fun x => x ≠ 0)).getD k 0 = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha
      have ht0 : ∀ x ∈ t, x = 0 := by
        have hidx : ∀ i (hi : i < t.length), t[i] = 0 := by
          intro i
          induction i with
          | zero =>
            intro hi
            exact hl 0 (by simpa using hi) rfl
          | succ i' ihi =>
            intro hi
            have hi0 := ihi (by omega)
            exact hl (i' + 1) (by simpa using hi) hi0
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        exact hidx i hi
      have hfilt : (0 :: t).filter (fun x => x ≠ 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · simp
        · simp [ht0 x hx']
      rw [hfilt]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.getD_nil, List.getD_cons_succ]
        symm
        by_cases hk : k' < t.length
        · simp [List.getD_eq_getElem?_getD, hk, ht0 t[k'] (List.getElem_mem hk)]
        · have hnone : t[k']? = none := List.getElem?_eq_none (by omega)
          simp [List.getD_eq_getElem?_getD, hnone]
    · have hfilt : (a :: t).filter (fun x => x ≠ 0) = a :: t.filter (fun x => x ≠ 0) := by
        simp [ha]
      rw [hfilt]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.getD_cons_succ]
        exact ih (fun i hi h0 => hl (i + 1) (by simpa using hi) h0) k'

private lemma list_range_reverse (N : ℕ) :
    (List.range (N + 1)).reverse = (List.range (N + 1)).map (fun j => N - j) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_reverse, List.length_range] at h1
    rw [List.getElem_reverse]
    simp only [List.getElem_range, List.length_range, List.getElem_map]
    omega

end OMA.P_oeis_a083480

open OMA.S_oeis_a083480 OMA.P_oeis_a083480 in
theorem OMA.solution : type_of% @OMA.S_oeis_a083480.main := by
  intro n hn k
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hrow : A049597row (N + 1 - 1) = (List.range (N + 1)).map (A049597 N) := by
    simp [A049597row]
  have hrev : (A049597row (N + 1 - 1)).reverse =
      (List.range (N + 1)).map (fun j => A049597 N (N - j)) := by
    rw [hrow, ← List.map_reverse, list_range_reverse, List.map_map]
    rfl
  let l := (List.range (N + 1)).map (fun j => A049597 N (N - j))
  have hl : ∀ i (hi : i + 1 < l.length), l[i]'(by omega) = 0 → l[i + 1]'hi = 0 := by
    intro i hi h0
    simp only [l, List.length_map, List.length_range] at hi
    simp only [l, List.getElem_map, List.getElem_range] at h0 ⊢
    rw [a049597_eq_hookPart_card N i (by omega), Finset.card_eq_zero] at h0
    rw [a049597_eq_hookPart_card N (i + 1) (by omega), Finset.card_eq_zero]
    by_contra hne
    rw [← Ne, ← Finset.nonempty_iff_ne_empty] at hne
    have hne' := hookPart_nonempty_pred N i (by omega) hne
    rw [Finset.nonempty_iff_ne_empty] at hne'
    exact hne' h0
  have hT : T (N + 1) k = l.getD k 0 := by
    unfold T row
    rw [hrev]
    exact getD_filter_ne_zero l hl k
  rw [hT]
  change _ = (HookPart (N + 1) k).card
  by_cases hk : k < N + 1
  · simp only [l, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    exact a049597_eq_hookPart_card N k (by omega)
  · have hnone : l[k]? = none := by
      rw [List.getElem?_eq_none]
      simp only [l, List.length_map, List.length_range]
      omega
    rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none,
      hookPart_empty_of_gt N k (by omega), Finset.card_empty]
