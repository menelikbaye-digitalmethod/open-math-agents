import OMAReductions.R_oeis_a232504_R1

-- Step oeis-a232504.R1.H1: hypothesis H1 of reduction oeis-a232504.R1
-- Credit: @pankajarm
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 1000 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
--   (Fintype.card (Nat.Partition k) + (Nat.Partition.distincts m).card).Prime

namespace OMA_oeis_a232504_R1_H1

open Finset

/-! ### Part 1: Fast GMP `pow2` and bit-packed polynomial arithmetic -/

private def powNatGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with
        | true => acc * b
        | false => acc
      powNatGo fuel (b * b) (e / 2) acc'

private def pow2 (e : ℕ) : ℕ := powNatGo 25 2 e 1

private lemma powNatGo_eq : ∀ fuel b e acc : ℕ,
    e < 2 ^ fuel → powNatGo fuel b e acc = acc * b ^ e
  | 0, b, e, acc, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powNatGo]
  | fuel + 1, b, e, acc, he => by
    unfold powNatGo
    cases h0 : Nat.beq e 0
    · dsimp only
      have he2 : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
        omega
      rw [powNatGo_eq fuel (b * b) (e / 2) _ he2]
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      have hr : e % 2 < 2 := Nat.mod_lt e (by decide)
      have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [show b * b = b ^ 2 by ring, ← pow_mul]
      rcases (by omega : e % 2 = 0 ∨ e % 2 = 1) with h | h
      · simp only [h]
        rw [hsq]
        conv_rhs => rw [hdiv, h, add_zero]
      · simp only [h]
        rw [hsq]
        conv_rhs => rw [hdiv, h, pow_add, pow_one]
        ring
    · have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0; simp

private lemma pow2_eq (e : ℕ) (he : e < 2 ^ 25) : pow2 e = 2 ^ e := by
  unfold pow2
  rw [powNatGo_eq 25 2 e 1 he, one_mul]

private def lane (W V n : ℕ) : ℕ :=
  (V / pow2 (W * n)) % pow2 W

private def Packed (W N : ℕ) (f : ℕ → ℕ) (V : ℕ) : Prop :=
  V = ∑ n ∈ Finset.range N, f n * 2 ^ (W * n) ∧ ∀ n < N, f n < 2 ^ W

private lemma sum_lt_pow_of_lt (W : ℕ) (f : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, f i < 2 ^ W) → ∑ i ∈ Finset.range k, f i * 2 ^ (W * i) < 2 ^ (W * k)
  | 0, _ => by simp
  | k + 1, hf => by
    rw [Finset.sum_range_succ]
    have ih := sum_lt_pow_of_lt W f k (fun i hi => hf i (by omega))
    have hk : f k ≤ 2 ^ W - 1 := Nat.le_sub_one_of_lt (hf k (by omega))
    have hmul : f k * 2 ^ (W * k) ≤ (2 ^ W - 1) * 2 ^ (W * k) := Nat.mul_le_mul_right _ hk
    have hpow : 2 ^ (W * (k + 1)) = 2 ^ W * 2 ^ (W * k) := by
      rw [← pow_add, show W * (k + 1) = W + W * k by ring]
    have h1 : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by decide)
    have hsub : (2 ^ W - 1) * 2 ^ (W * k) + 2 ^ (W * k) = 2 ^ W * 2 ^ (W * k) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma packed_lane (W N : ℕ) (f : ℕ → ℕ) (V : ℕ) (hP : Packed W N f V)
    (n : ℕ) (hn : n < N) (hW : W < 2 ^ 25) (hWn : W * n < 2 ^ 25) :
    lane W V n = f n := by
  rcases hP with ⟨rfl, hlt⟩
  unfold lane
  rw [pow2_eq (W * n) hWn, pow2_eq W hW]
  have hsplit : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) =
      (∑ i ∈ Finset.range n, f i * 2 ^ (W * i)) +
      (f n * 2 ^ (W * n) +
       (∑ j ∈ Finset.range (N - (n + 1)), f (n + 1 + j) * 2 ^ (W * j)) * 2 ^ (W * (n + 1))) := by
    have hN : N = n + 1 + (N - (n + 1)) := by omega
    conv_lhs => rw [hN, Finset.sum_range_add, Finset.sum_range_succ]
    rw [add_assoc]
    congr 1
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, show W * (n + 1 + j) = W * j + W * (n + 1) by ring]
  rw [hsplit]
  set lo := ∑ i ∈ Finset.range n, f i * 2 ^ (W * i)
  set hi := ∑ j ∈ Finset.range (N - (n + 1)), f (n + 1 + j) * 2 ^ (W * j)
  have hlo : lo < 2 ^ (W * n) := sum_lt_pow_of_lt W f n (fun i hi' => hlt i (by omega))
  have hpos : 0 < 2 ^ (W * n) := Nat.pow_pos (by decide)
  have hpow1 : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by
    rw [← pow_add, show W * (n + 1) = W + W * n by ring]
  have hcomb : f n * 2 ^ (W * n) + hi * 2 ^ (W * (n + 1)) = (f n + hi * 2 ^ W) * 2 ^ (W * n) := by
    rw [hpow1]; ring
  rw [hcomb, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt n hn)]

private lemma packed_add_shift (W N s : ℕ) (f : ℕ → ℕ) (V : ℕ) (hP : Packed W N f V)
    (hs : 1 ≤ s)
    (hbnd : ∀ n < N, f n + (if s ≤ n then f (n - s) else 0) < 2 ^ W) :
    Packed W N (fun n => f n + if s ≤ n then f (n - s) else 0)
      ((V + V * 2 ^ (W * s)) % 2 ^ (W * N)) := by
  refine ⟨?_, hbnd⟩
  rcases hP with ⟨rfl, _⟩
  set f' : ℕ → ℕ := fun n => f n + if s ≤ n then f (n - s) else 0
  have hmain : (∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) +
      (∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) * 2 ^ (W * s) =
      (∑ n ∈ Finset.range N, f' n * 2 ^ (W * n)) +
      (∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s - N))) * 2 ^ (W * N) := by
    rw [Finset.sum_mul]
    have hmul : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) * 2 ^ (W * s) =
        ∑ i ∈ Finset.range N, f i * 2 ^ (W * (i + s)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_add, show W * (i + s) = W * i + W * s by ring]
    rw [hmul]
    have hcut : Finset.range N = Finset.range (N - s) ∪ Finset.Ico (N - s) N := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N - s)) (Finset.Ico (N - s) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
    conv_lhs => arg 2; rw [hcut, Finset.sum_union hdisj]
    have hhigh : ∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s)) =
        (∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s - N))) * 2 ^ (W * N) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      rw [mul_assoc, ← pow_add, show W * (j + s) = W * (j + s - N) + W * N by
        have : j + s - N + N = j + s := by omega
        calc W * (j + s) = W * (j + s - N + N) := by rw [this]
          _ = W * (j + s - N) + W * N := Nat.mul_add _ _ _]
    rw [hhigh, ← add_assoc]
    congr 1
    have hlow' : ∑ i ∈ Finset.range (N - s), f i * 2 ^ (W * (i + s)) =
        ∑ n ∈ Finset.range N, (if s ≤ n then f (n - s) else 0) * 2 ^ (W * n) := by
      have hIco : ∑ n ∈ Finset.Ico s N, f (n - s) * 2 ^ (W * n) =
          ∑ i ∈ Finset.range (N - s), f i * 2 ^ (W * (i + s)) := by
        refine Finset.sum_nbij' (fun n => n - s) (fun i => i + s) ?_ ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
        · intro i hi; simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
        · intro n hn; simp only [Finset.mem_coe, Finset.mem_Ico] at hn; omega
        · intro i _; omega
        · intro n hn; simp only [Finset.mem_coe, Finset.mem_Ico] at hn
          have : n - s + s = n := by omega
          rw [this]
      rw [← hIco]
      symm
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hlow', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [f']
    ring
  rw [hmain, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (sum_lt_pow_of_lt W f' N hbnd)]

/-! ### Part 2: Exact partition recurrences and simple upper bounds -/

private def qSet (M n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter (fun π => ∀ x ∈ π.parts, x ≤ M)

private lemma qSet_zero (n : ℕ) : (qSet 0 n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨⟨0, by simp, by simp⟩, ?_⟩
    ext π
    simp only [qSet, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro _
      ext a
      simp only [Multiset.count_zero]
      exact Multiset.count_eq_zero.mpr (fun hx => by
        have hpos := π.parts_pos hx
        have hsum := Multiset.sum_eq_zero_iff.mp π.parts_sum a hx
        omega)
    · rintro rfl
      simp
  · rw [if_neg hn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [qSet, Finset.mem_filter] at hπ
    have hne : π.parts ≠ 0 := by
      intro h0
      have := π.parts_sum
      rw [h0, Multiset.sum_zero] at this
      exact hn this.symm
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := π.parts_pos hx
    have hle := hπ.2 x hx
    omega

private lemma qSet_succ (M n : ℕ) :
    (qSet (M + 1) n).card = (qSet M n).card + if M + 1 ≤ n then (qSet M (n - (M + 1))).card else 0 := by
  have hpart := (Finset.card_filter_add_card_filter_not (s := qSet (M + 1) n)
    (p := fun π => M + 1 ∉ π.parts)).symm
  rw [hpart]
  have h1 : (qSet (M + 1) n).filter (fun π => M + 1 ∉ π.parts) = qSet M n := by
    ext π
    simp only [qSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, hle⟩, hnot⟩
      refine ⟨hd, fun x hx => ?_⟩
      have := hle x hx
      have hne : x ≠ M + 1 := fun h => hnot (h ▸ hx)
      omega
    · rintro ⟨hd, hle⟩
      refine ⟨⟨hd, fun x hx => by have := hle x hx; omega⟩, ?_⟩
      intro hmem
      have := hle (M + 1) hmem
      omega
  rw [h1]
  congr 1
  by_cases hle : M + 1 ≤ n
  · rw [if_pos hle]
    refine Finset.card_bij
      (fun π hπ => by
        have hmem : M + 1 ∈ π.parts := by
          simp only [Finset.mem_filter, not_not] at hπ
          exact hπ.2
        exact Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle ⟨π, hmem⟩)
      ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, not_not, qSet, Nat.Partition.distincts, Finset.mem_univ,
        true_and] at hπ ⊢
      have hnd : (π.parts.erase (M + 1)).Nodup := hπ.1.1.erase _
      refine ⟨hnd, fun x hx => ?_⟩
      have hx_orig : x ∈ π.parts := Multiset.mem_of_mem_erase hx
      have hx_le : x ≤ M + 1 := hπ.1.2 x hx_orig
      have hx_ne : x ≠ M + 1 := by
        intro hEq
        subst hEq
        have hcnt := Multiset.nodup_iff_count_le_one.mp hπ.1.1 (M + 1)
        have hcnt_erase : (π.parts.erase (M + 1)).count (M + 1) = π.parts.count (M + 1) - 1 :=
          Multiset.count_erase_self _ _
        have hpos : 0 < (π.parts.erase (M + 1)).count (M + 1) := Multiset.count_pos.mpr hx
        omega
      omega
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have h := congrArg (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).symm heq
      simp only [Equiv.symm_apply_apply, Subtype.mk.injEq] at h
      exact h
    · intro π' hπ'
      simp only [qSet, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
      set res := (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).symm π'
      refine ⟨res.1, ?_, ?_⟩
      · simp only [Finset.mem_filter, not_not, qSet, Nat.Partition.distincts, Finset.mem_univ,
          true_and]
        have hparts : res.1.parts = (M + 1) ::ₘ π'.parts :=
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
        have hnot : M + 1 ∉ π'.parts := by
          intro hmem
          have := hπ'.2 (M + 1) hmem
          omega
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hparts, Multiset.nodup_cons]
          exact ⟨hnot, hπ'.1⟩
        · intro x hx
          rw [hparts, Multiset.mem_cons] at hx
          rcases hx with rfl | hx'
          · omega
          · have := hπ'.2 x hx'; omega
        · rw [hparts]; simp
      · exact (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).apply_symm_apply π'
  · rw [if_neg hle, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [Finset.mem_filter, not_not] at hπ
    have := Nat.Partition.le_of_mem_parts hπ.2
    omega

private lemma qSet_eq_distincts (M n : ℕ) (h : n ≤ M) :
    (qSet M n).card = (Nat.Partition.distincts n).card := by
  congr 1
  ext π
  simp only [qSet, Finset.mem_filter, and_iff_left_iff_imp]
  intro _ x hx
  exact le_trans (Nat.Partition.le_of_mem_parts hx) h

private lemma finset_sum_ge_tri : ∀ (k : ℕ) (s : Finset ℕ),
    s.card = k → (∀ x ∈ s, 1 ≤ x) → k * (k + 1) ≤ 2 * s.sum id
  | 0, s, hcard, _ => by simp
  | k + 1, s, hcard, hpos => by
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    set m := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.Icc 1 m := fun x hx =>
      Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' s x hx⟩
    have hm_ge : k + 1 ≤ m := by
      have hc := Finset.card_le_card hsub
      simp only [Nat.card_Icc, hcard] at hc
      omega
    set s' := s.erase m
    have hs'_card : s'.card = k := by
      have := Finset.card_erase_add_one hm_mem
      change s'.card + 1 = s.card at this
      omega
    have ih := finset_sum_ge_tri k s' hs'_card (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
    have hsum : s.sum id = s'.sum id + m := by
      rw [← Finset.sum_erase_add s id hm_mem]
      rfl
    rw [hsum]
    nlinarith

private lemma qSet_card_lt (M n : ℕ) (hn : n ≤ 1000) : (qSet M n).card < 2 ^ 450 := by
  have hle_dist : (qSet M n).card ≤ (Nat.Partition.distincts n).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hinj : (Nat.Partition.distincts n).card ≤
      ((Finset.Icc 1 1000).powerset.filter (fun s => s.card ≤ 44)).card := by
    refine Finset.card_le_card_of_injOn (fun π => π.parts.toFinset) ?_ ?_
    · intro π hπ
      simp only [Finset.mem_coe, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
        true_and] at hπ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Multiset.mem_toFinset] at hx
        exact Finset.mem_Icc.mpr ⟨π.parts_pos hx, le_trans (Nat.Partition.le_of_mem_parts hx) hn⟩
      · have htri := finset_sum_ge_tri π.parts.toFinset.card π.parts.toFinset rfl (fun x hx => by
          rw [Multiset.mem_toFinset] at hx; exact π.parts_pos hx)
        have hsum_eq : π.parts.toFinset.sum id = n := by
          have : π.parts.toFinset.val = π.parts := Multiset.dedup_eq_self.mpr hπ
          change (π.parts.toFinset.val.map id).sum = n
          rw [this, Multiset.map_id, π.parts_sum]
        rw [hsum_eq] at htri
        by_contra hgt
        have h45 : 45 ≤ π.parts.toFinset.card := by omega
        have : 45 * 46 ≤ π.parts.toFinset.card * (π.parts.toFinset.card + 1) :=
          Nat.mul_le_mul h45 (by omega)
        omega
    · intro π₁ hπ₁ π₂ hπ₂ heq
      simp only [Finset.mem_coe, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
        true_and] at hπ₁ hπ₂
      dsimp only at heq
      ext
      have h1 : π₁.parts.toFinset.val = π₁.parts := Multiset.dedup_eq_self.mpr hπ₁
      have h2 : π₂.parts.toFinset.val = π₂.parts := Multiset.dedup_eq_self.mpr hπ₂
      rw [← h1, ← h2, heq]
  have hpow_card : ((Finset.Icc 1 1000).powerset.filter (fun s => s.card ≤ 44)).card ≤
      ∑ k ∈ Finset.range 45, Nat.choose 1000 k := by
    have hunion : (Finset.Icc 1 1000).powerset.filter (fun s => s.card ≤ 44) =
        (Finset.range 45).biUnion (fun k => (Finset.Icc 1 1000).powersetCard k) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hle⟩; exact ⟨s.card, by omega, hsub, rfl⟩
      · rintro ⟨k, hk, hsub, hcard⟩; exact ⟨hsub, by omega⟩
    rw [hunion]
    calc ((Finset.range 45).biUnion (fun k => (Finset.Icc 1 1000).powersetCard k)).card
        ≤ ∑ k ∈ Finset.range 45, ((Finset.Icc 1 1000).powersetCard k).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range 45, Nat.choose 1000 k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_powersetCard, Nat.card_Icc]
  have hchoose_le : ∀ k < 45, Nat.choose 1000 k ≤ 2 ^ 440 := by
    intro k hk
    have hch : Nat.choose 1000 k ≤ 1000 ^ k := by
      have h1 : k.factorial * Nat.choose 1000 k = Nat.descFactorial 1000 k :=
        (Nat.descFactorial_eq_factorial_mul_choose 1000 k).symm
      have h2 : Nat.descFactorial 1000 k ≤ 1000 ^ k := Nat.descFactorial_le_pow 1000 k
      have h3 : Nat.choose 1000 k ≤ k.factorial * Nat.choose 1000 k :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
      exact le_trans h3 (h1 ▸ h2)
    calc Nat.choose 1000 k ≤ 1000 ^ k := hch
      _ ≤ 1024 ^ k := Nat.pow_le_pow_left (by decide) k
      _ ≤ 1024 ^ 44 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ 440 := by
          rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_mul]
  have hsum_le : ∑ k ∈ Finset.range 45, Nat.choose 1000 k ≤ 45 * 2 ^ 440 := by
    calc ∑ k ∈ Finset.range 45, Nat.choose 1000 k
        ≤ ∑ _k ∈ Finset.range 45, 2 ^ 440 := Finset.sum_le_sum fun k hk => hchoose_le k (Finset.mem_range.mp hk)
      _ = 45 * 2 ^ 440 := by simp
  have hlt_pow : 45 * 2 ^ 440 < 2 ^ 450 := by
    have : 2 ^ 450 = 1024 * 2 ^ 440 := by
      rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add]
    have hpos : 0 < 2 ^ 440 := Nat.pow_pos (by decide)
    omega
  omega

private def pSet (M n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun π => ∀ x ∈ π.parts, x ≤ M)

private def pCap (M c n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun π => (∀ x ∈ π.parts, x ≤ M) ∧ π.parts.count M < c)

private lemma pSet_zero (n : ℕ) : (pSet 0 n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨⟨0, by simp, by simp⟩, ?_⟩
    ext π
    simp only [pSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      ext a
      simp only [Multiset.count_zero]
      exact Multiset.count_eq_zero.mpr (fun hx => by
        have hpos := π.parts_pos hx
        have hsum := Multiset.sum_eq_zero_iff.mp π.parts_sum a hx
        omega)
    · rintro rfl; simp
  · rw [if_neg hn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [pSet, Finset.mem_filter] at hπ
    have hne : π.parts ≠ 0 := by
      intro h0
      have := π.parts_sum
      rw [h0, Multiset.sum_zero] at this
      exact hn this.symm
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := π.parts_pos hx
    have hle := hπ.2 x hx
    omega

private lemma pCap_card_lt (M c n : ℕ) (hn : n < 240) : (pCap M c n).card < 2 ^ 242 := by
  have hle1 : (pCap M c n).card ≤ Fintype.card (Nat.Partition n) := by
    calc (pCap M c n).card ≤ (Finset.univ : Finset (Nat.Partition n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Nat.Partition n) := Finset.card_univ
  have hle2 : Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
    Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
  rw [composition_card] at hle2
  have hlt : 2 ^ (n - 1) < 2 ^ 242 := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

private lemma pSet_card_lt (M n : ℕ) (hn : n < 240) : (pSet M n).card < 2 ^ 242 := by
  have hle1 : (pSet M n).card ≤ Fintype.card (Nat.Partition n) := by
    calc (pSet M n).card ≤ (Finset.univ : Finset (Nat.Partition n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Nat.Partition n) := Finset.card_univ
  have hle2 : Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
    Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
  rw [composition_card] at hle2
  have hlt : 2 ^ (n - 1) < 2 ^ 242 := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

private lemma pCap_one (M n : ℕ) : pCap (M + 1) 1 n = pSet M n := by
  ext π
  simp only [pCap, pSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hle, hcnt⟩ x hx
    have hle' := hle x hx
    have hne : x ≠ M + 1 := by
      intro hEq; subst hEq
      have := Multiset.count_pos.mpr hx
      omega
    omega
  · intro hle
    refine ⟨fun x hx => by have := hle x hx; omega, ?_⟩
    have hnot : M + 1 ∉ π.parts := fun hmem => by have := hle (M + 1) hmem; omega
    rw [Multiset.count_eq_zero_of_notMem hnot]
    decide

private lemma pCap_eq_pSet (M c n : ℕ) (hM : 1 ≤ M) (hc : n < c * M) :
    pCap M c n = pSet M n := by
  ext π
  simp only [pCap, pSet, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _
  have hle : π.parts.count M * M ≤ π.parts.sum := by
    have hsub : Multiset.replicate (π.parts.count M) M ≤ π.parts :=
      Multiset.le_iff_count.mpr fun a => by
        by_cases ha : a = M
        · subst ha; simp
        · simp [Multiset.count_replicate, Ne.symm ha]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
    have hsum : (Multiset.replicate (π.parts.count M) M).sum ≤ π.parts.sum := by
      conv_rhs => rw [ht, Multiset.sum_add]
      exact Nat.le_add_right _ _
    simpa [Multiset.sum_replicate] using hsum
  rw [π.parts_sum] at hle
  by_contra hge
  have : c * M ≤ π.parts.count M * M := Nat.mul_le_mul_right M (by omega)
  omega

private lemma pCap_double (M c n : ℕ) (hM : 1 ≤ M) (hc : 1 ≤ c) :
    (pCap M (2 * c) n).card =
      (pCap M c n).card + if c * M ≤ n then (pCap M c (n - c * M)).card else 0 := by
  have hpart := (Finset.card_filter_add_card_filter_not (s := pCap M (2 * c) n)
    (p := fun π => π.parts.count M < c)).symm
  rw [hpart]
  have h1 : (pCap M (2 * c) n).filter (fun π => π.parts.count M < c) = pCap M c n := by
    ext π
    simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hle, _⟩, hlt⟩; exact ⟨hle, hlt⟩
    · rintro ⟨hle, hlt⟩; exact ⟨⟨hle, by omega⟩, hlt⟩
  rw [h1]
  congr 1
  by_cases hle : c * M ≤ n
  · rw [if_pos hle]
    have hsub_mem : ∀ π ∈ (pCap M (2 * c) n).filter (fun π => ¬ π.parts.count M < c),
        Multiset.replicate c M ≤ π.parts := by
      intro π hπ
      simp only [Finset.mem_filter, not_lt] at hπ
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a = M
      · subst ha; simp [hπ.2]
      · simp [Multiset.count_replicate, Ne.symm ha]
    refine Finset.card_bij
      (fun π hπ =>
        (⟨π.parts - Multiset.replicate c M,
          fun hx => π.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx),
          by
            have hadd := Multiset.sub_add_cancel (hsub_mem π hπ)
            have hsum := congrArg Multiset.sum hadd
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, π.parts_sum] at hsum
            omega⟩ : Nat.Partition (n - c * M)))
      ?_ ?_ ?_
    · intro π hπ
      have hπ' := hπ
      simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hπ' ⊢
      refine ⟨fun x hx => hπ'.1.1 x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx), ?_⟩
      rw [Multiset.count_sub, Multiset.count_replicate_self]
      omega
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have h1' := congrArg Nat.Partition.parts heq
      dsimp only at h1'
      ext
      have := congrArg (· + Multiset.replicate c M) h1'
      rw [Multiset.sub_add_cancel (hsub_mem π₁ hπ₁),
          Multiset.sub_add_cancel (hsub_mem π₂ hπ₂)] at this
      rw [this]
    · intro π' hπ'
      simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
      refine ⟨⟨π'.parts + Multiset.replicate c M,
        fun hx => by
          rw [Multiset.mem_add] at hx
          rcases hx with hx1 | hx2
          · exact π'.parts_pos hx1
          · rw [Multiset.mem_replicate] at hx2; omega,
        by simp [π'.parts_sum, hle]⟩, ?_, ?_⟩
      · simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        refine ⟨⟨fun x hx => by
          rw [Multiset.mem_add] at hx
          rcases hx with hx1 | hx2
          · exact hπ'.1 x hx1
          · rw [Multiset.mem_replicate] at hx2; omega, ?_⟩, ?_⟩
        · rw [Multiset.count_add, Multiset.count_replicate_self]; omega
        · rw [Multiset.count_add, Multiset.count_replicate_self]; omega
      · ext
        simp
  · rw [if_neg hle, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [Finset.mem_filter, not_lt] at hπ
    have hsub : Multiset.replicate c M ≤ π.parts := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a = M
      · subst ha; simp [hπ.2]
      · simp [Multiset.count_replicate, Ne.symm ha]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
    have hsum : (Multiset.replicate c M).sum ≤ π.parts.sum := by
      rw [ht, Multiset.sum_add]; exact Nat.le_add_right _ _
    simp only [Multiset.sum_replicate, smul_eq_mul, π.parts_sum] at hsum
    omega

private lemma pSet_eq_univ (M n : ℕ) (h : n ≤ M) :
    (pSet M n).card = Fintype.card (Nat.Partition n) := by
  have : pSet M n = Finset.univ := by
    ext π
    simp only [pSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro x hx
    exact le_trans (Nat.Partition.le_of_mem_parts hx) h
  rw [this, Finset.card_univ]

/-! ### Part 3: Pure-GMP DP runners for `q(0..1000)` and `p(0..239)` -/

private def runQGo (modQ stepMul : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, V => V
  | len + 1, sh, V =>
    let V' := (V + V * sh) % modQ
    runQGo modQ stepMul len (sh * stepMul) V'

private def runQBlocks (modQ stepMul step100 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, V => V
  | b + 1, sh, V =>
    let V' := runQGo modQ stepMul 100 sh V
    runQBlocks modQ stepMul step100 b (sh * step100) V'

private lemma runQGo_sound (modQ stepMul : ℕ) (hmod : modQ = 2 ^ (450 * 1001))
    (hstep : stepMul = 2 ^ 450) :
    ∀ len M sh V : ℕ,
      sh = 2 ^ (450 * (M + 1)) →
      Packed 450 1001 (fun n => (qSet M n).card) V →
      Packed 450 1001 (fun n => (qSet (M + len) n).card) (runQGo modQ stepMul len sh V)
  | 0, M, _, V, _, hP => hP
  | len + 1, M, sh, V, hsh, hP => by
    unfold runQGo
    have hbnd : ∀ n < 1001, (qSet M n).card + (if M + 1 ≤ n then (qSet M (n - (M + 1))).card else 0) < 2 ^ 450 := by
      intro n hn
      rw [← qSet_succ M n]
      exact qSet_card_lt (M + 1) n (by omega)
    have hP1 := packed_add_shift 450 1001 (M + 1) (fun n => (qSet M n).card) V hP (by omega) hbnd
    have hfun : (fun n => (qSet M n).card + if M + 1 ≤ n then (qSet M (n - (M + 1))).card else 0) =
        (fun n => (qSet (M + 1) n).card) := by
      funext n; exact (qSet_succ M n).symm
    rw [hfun, ← hsh, ← hmod] at hP1
    have hsh' : sh * stepMul = 2 ^ (450 * (M + 1 + 1)) := by
      rw [hsh, hstep, ← pow_add, show 450 * (M + 1) + 450 = 450 * (M + 1 + 1) by ring]
    have hres := runQGo_sound modQ stepMul hmod hstep len (M + 1) (sh * stepMul) _ hsh' hP1
    rwa [show M + 1 + len = M + (len + 1) by omega] at hres

private lemma runQBlocks_sound (modQ stepMul step100 : ℕ) (hmod : modQ = 2 ^ (450 * 1001))
    (hstep : stepMul = 2 ^ 450) (h100 : step100 = 2 ^ (450 * 100)) :
    ∀ b M sh V : ℕ,
      sh = 2 ^ (450 * (M + 1)) →
      Packed 450 1001 (fun n => (qSet M n).card) V →
      Packed 450 1001 (fun n => (qSet (M + b * 100) n).card) (runQBlocks modQ stepMul step100 b sh V)
  | 0, M, _, V, _, hP => by simpa [runQBlocks] using hP
  | b + 1, M, sh, V, hsh, hP => by
    unfold runQBlocks
    have hP1 := runQGo_sound modQ stepMul hmod hstep 100 M sh V hsh hP
    have hsh' : sh * step100 = 2 ^ (450 * (M + 100 + 1)) := by
      rw [hsh, h100, ← pow_add, show 450 * (M + 1) + 450 * 100 = 450 * (M + 100 + 1) by ring]
    have hres := runQBlocks_sound modQ stepMul step100 hmod hstep h100 b (M + 100) (sh * step100) _ hsh' hP1
    rwa [show M + 100 + b * 100 = M + (b + 1) * 100 by omega] at hres

private def runPCap (modP M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, V => V
  | steps + 1, c, sh, V =>
    if Nat.blt 239 (c * M) then V
    else
      let V' := (V + V * sh) % modP
      runPCap modP M steps (2 * c) (sh * sh) V'

private def runPRange (modP stepP : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, V => V
  | len + 1, M, sh, V =>
    let V' := runPCap modP (M + 1) 8 1 sh V
    runPRange modP stepP len (M + 1) (sh * stepP) V'

private def runPBlocks (modP stepP step24 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, V => V
  | b + 1, M, sh, V =>
    let V' := runPRange modP stepP 24 M sh V
    runPBlocks modP stepP step24 b (M + 24) (sh * step24) V'

private lemma runPCap_sound (modP M : ℕ) (hmod : modP = 2 ^ (242 * 240)) (hM : 1 ≤ M) :
    ∀ steps c sh V : ℕ,
      1 ≤ c →
      239 < 2 ^ steps * c * M →
      sh = 2 ^ (242 * (c * M)) →
      Packed 242 240 (fun n => (pCap M c n).card) V →
      Packed 242 240 (fun n => (pSet M n).card) (runPCap modP M steps c sh V)
  | 0, c, _, V, _, hlt, _, hP => by
    have hlt' : 239 < c * M := by simpa using hlt
    refine ⟨?_, ?_⟩
    · rw [hP.1]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_range] at hn
      dsimp only
      rw [pCap_eq_pSet M c n hM (by omega)]
    · intro n hn
      dsimp only
      rw [← pCap_eq_pSet M c n hM (by omega)]
      exact hP.2 n hn
  | steps + 1, c, sh, V, hc, hlt, hsh, hP => by
    unfold runPCap
    split_ifs with hstop
    · have hlt' : 239 < c * M := Nat.blt_eq.mp hstop
      refine ⟨?_, ?_⟩
      · rw [hP.1]
        refine Finset.sum_congr rfl fun n hn => ?_
        simp only [Finset.mem_range] at hn
        dsimp only
        rw [pCap_eq_pSet M c n hM (by omega)]
      · intro n hn
        dsimp only
        rw [← pCap_eq_pSet M c n hM (by omega)]
        exact hP.2 n hn
    · have hbnd : ∀ n < 240, (pCap M c n).card + (if c * M ≤ n then (pCap M c (n - c * M)).card else 0) < 2 ^ 242 := by
        intro n hn
        rw [← pCap_double M c n hM hc]
        exact pCap_card_lt M (2 * c) n hn
      have hP1 := packed_add_shift 242 240 (c * M) (fun n => (pCap M c n).card) V hP (by nlinarith) hbnd
      have hfun : (fun n => (pCap M c n).card + if c * M ≤ n then (pCap M c (n - c * M)).card else 0) =
          (fun n => (pCap M (2 * c) n).card) := by
        funext n; exact (pCap_double M c n hM hc).symm
      rw [hfun, ← hsh, ← hmod] at hP1
      have hsh' : sh * sh = 2 ^ (242 * (2 * c * M)) := by
        rw [hsh, ← pow_add]; congr 1; ring
      have hlt2 : 239 < 2 ^ steps * (2 * c) * M := by
        have : 2 ^ (steps + 1) * c * M = 2 ^ steps * (2 * c) * M := by ring
        omega
      exact runPCap_sound modP M hmod hM steps (2 * c) (sh * sh) _ (by omega) hlt2 hsh' hP1

private lemma runPRange_sound (modP stepP : ℕ) (hmod : modP = 2 ^ (242 * 240))
    (hstep : stepP = 2 ^ 242) :
    ∀ len M sh V : ℕ,
      sh = 2 ^ (242 * (M + 1)) →
      Packed 242 240 (fun n => (pSet M n).card) V →
      Packed 242 240 (fun n => (pSet (M + len) n).card) (runPRange modP stepP len M sh V)
  | 0, M, _, V, _, hP => hP
  | len + 1, M, sh, V, hsh, hP => by
    unfold runPRange
    have hP0 : Packed 242 240 (fun n => (pCap (M + 1) 1 n).card) V := by
      have hfun : (fun n => (pCap (M + 1) 1 n).card) = (fun n => (pSet M n).card) := by
        funext n; rw [pCap_one]
      rwa [hfun]
    have hlt256 : 239 < 2 ^ 8 * 1 * (M + 1) := by
      have : 2 ^ 8 = 256 := by decide
      omega
    have hP1 := runPCap_sound modP (M + 1) hmod (by omega) 8 1 sh V (by decide) hlt256 (by simpa using hsh) hP0
    have hsh' : sh * stepP = 2 ^ (242 * (M + 1 + 1)) := by
      rw [hsh, hstep, ← pow_add, show 242 * (M + 1) + 242 = 242 * (M + 1 + 1) by ring]
    have hres := runPRange_sound modP stepP hmod hstep len (M + 1) (sh * stepP) _ hsh' hP1
    rwa [show M + 1 + len = M + (len + 1) by omega] at hres

private lemma runPBlocks_sound (modP stepP step24 : ℕ) (hmod : modP = 2 ^ (242 * 240))
    (hstep : stepP = 2 ^ 242) (h24 : step24 = 2 ^ (242 * 24)) :
    ∀ b M sh V : ℕ,
      sh = 2 ^ (242 * (M + 1)) →
      Packed 242 240 (fun n => (pSet M n).card) V →
      Packed 242 240 (fun n => (pSet (M + b * 24) n).card) (runPBlocks modP stepP step24 b M sh V)
  | 0, M, _, V, _, hP => by simpa [runPBlocks] using hP
  | b + 1, M, sh, V, hsh, hP => by
    unfold runPBlocks
    have hP1 := runPRange_sound modP stepP hmod hstep 24 M sh V hsh hP
    have hsh' : sh * step24 = 2 ^ (242 * (M + 24 + 1)) := by
      rw [hsh, h24, ← pow_add, show 242 * (M + 1) + 242 * 24 = 242 * (M + 24 + 1) by ring]
    have hres := runPBlocks_sound modP stepP step24 hmod hstep h24 b (M + 24) (sh * step24) _ hsh' hP1
    rwa [show M + 24 + b * 24 = M + (b + 1) * 24 by omega] at hres

/-! ### Part 4: Radix-4 `powMod` and Pocklington primality certificate verifier -/

private def primes97 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma exists_dvd_primes97 : ∀ m : ℕ, 2 ≤ m → m ≤ 100 → ∃ q ∈ primes97, q ∣ m := by
  decide

private def isPrime10000 (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.ble p 10000 &&
  primes97.all (fun q => Nat.beq p q || Nat.beq (p % q) 0 == false)

private lemma isPrime10000_sound (p : ℕ) (h : isPrime10000 p = true) : p.Prime := by
  unfold isPrime10000 at h
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.beq_eq, beq_iff_eq, Bool.eq_false_iff, ne_eq] at h
  obtain ⟨⟨hp2, hp10000⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hp2, ?_⟩
  intro m hm2 hmsqrt hmdvd
  have hmsq : m * m ≤ p := Nat.le_sqrt.mp hmsqrt
  have hm100 : m ≤ 100 := by
    by_contra hgt
    have hm101 : 101 ≤ m := by omega
    have : 101 * 101 ≤ m * m := Nat.mul_le_mul hm101 hm101
    omega
  obtain ⟨q, hqmem, hqdvd⟩ := exists_dvd_primes97 m hm2 hm100
  have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqdvd
  have hqlt : q < p := by
    have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
    omega
  have hqp : q ∣ p := hqdvd.trans hmdvd
  rcases hall q hqmem with rfl | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hqp)

private def powModGo (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let b2 := (b * b) % m
      let acc' :=
        match e % 4 with
        | 0 => acc
        | 1 => (acc * b) % m
        | 2 => (acc * b2) % m
        | _ => (acc * ((b2 * b) % m)) % m
      powModGo m fuel ((b2 * b2) % m) (e / 4) acc'

private def powMod (b e m : ℕ) : ℕ :=
  powModGo m 40 (b % m) e (1 % m)

private lemma powModGo_eq (m : ℕ) : ∀ fuel b e acc : ℕ,
    e < 4 ^ fuel → powModGo m fuel b e acc % m = (acc * b ^ e) % m
  | 0, b, e, acc, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powModGo]
  | fuel + 1, b, e, acc, he => by
    unfold powModGo
    cases h0 : Nat.beq e 0
    · dsimp only
      have he4 : e / 4 < 4 ^ fuel := by
        have : 4 ^ (fuel + 1) = 4 ^ fuel * 4 := pow_succ 4 fuel
        omega
      rw [powModGo_eq m fuel _ (e / 4) _ he4]
      have hdiv : e = 4 * (e / 4) + e % 4 := (Nat.div_add_mod e 4).symm
      have hr : e % 4 < 4 := Nat.mod_lt e (by decide)
      have hb4_base : ((b * b % m) * (b * b % m) % m) % m = (b ^ 4) % m := by
        rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        ring_nf
      have hb4 : ((b * b % m) * (b * b % m) % m) ^ (e / 4) % m = (b ^ (4 * (e / 4))) % m := by
        rw [Nat.pow_mod, hb4_base, ← Nat.pow_mod, ← pow_mul]
      have hstep : ∀ c : ℕ, ((acc * c % m) * (((b * b % m) * (b * b % m)) % m) ^ (e / 4)) % m =
          (acc * c * b ^ (4 * (e / 4))) % m := by
        intro c
        rw [Nat.mul_mod, Nat.mod_mod, hb4, ← Nat.mul_mod, Nat.mul_assoc]
      rcases (by omega : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h
      · simp only [h]
        rw [Nat.mul_mod, hb4, ← Nat.mul_mod]
        conv_rhs => rw [hdiv, h, add_zero]
      · simp only [h]
        rw [hstep b]
        conv_rhs => rw [hdiv, h, pow_add, pow_one]
        ring_nf
      · simp only [h]
        rw [hstep (b * b % m)]
        rw [Nat.mul_mod (acc * (b * b % m)), Nat.mul_mod acc, Nat.mod_mod, ← Nat.mul_mod acc, ← Nat.mul_mod]
        conv_rhs => rw [hdiv, h, pow_add]
        ring_nf
      · simp only [h]
        rw [hstep ((b * b % m) * b % m)]
        have h3 : ((b * b % m) * b % m) % m = (b ^ 3) % m := by
          rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; ring_nf
        rw [Nat.mul_mod (acc * _), Nat.mul_mod acc, h3, ← Nat.mul_mod acc, ← Nat.mul_mod]
        conv_rhs => rw [hdiv, h, pow_add]
        ring_nf
    · have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0; simp

private lemma powMod_eq (b e m : ℕ) (he : e < 4 ^ 40) :
    powMod b e m = (b ^ e) % m := by
  have hlt : powMod b e m < m ∨ m = 0 := by
    by_cases hm : m = 0
    · exact Or.inr hm
    · left
      unfold powMod
      have hgo : ∀ fuel b e acc, acc < m → powModGo m fuel b e acc < m := by
        intro fuel
        induction fuel with
        | zero => intro _ _ _ hacc; exact hacc
        | succ fuel ih =>
          intro b e acc hacc
          unfold powModGo
          cases Nat.beq e 0
          · dsimp only
            apply ih
            split <;> first | exact hacc | exact Nat.mod_lt _ (Nat.pos_of_ne_zero hm)
          · exact hacc
      exact hgo 40 _ _ _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hm))
  have hmod : powMod b e m % m = (b ^ e) % m := by
    unfold powMod
    rw [powModGo_eq m 40 (b % m) e (1 % m) he]
    rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]
  rcases hlt with h | rfl
  · rwa [Nat.mod_eq_of_lt h] at hmod
  · simpa using hmod

private lemma pocklington_prime (P F a : ℕ) (hP2 : 2 ≤ P) (hF1 : 1 ≤ F)
    (hFsq : P < F * F) (hFdvd : F ∣ P - 1)
    (hfermat : (a ^ (P - 1)) % P = 1)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ F → Nat.gcd ((a ^ ((P - 1) / r)) % P - 1) P = 1 ∧
      1 ≤ (a ^ ((P - 1) / r)) % P) :
    P.Prime := by
  by_contra hnp
  set q := P.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ P := Nat.minFac_dvd P
  have hqsq : q ^ 2 ≤ P := Nat.minFac_sq_le_self (by omega) hnp
  have hqltF : q < F := by nlinarith
  have : Fact q.Prime := ⟨hqp⟩
  set x : ZMod q := (a : ZMod q)
  set d := orderOf x
  have hx_pow : x ^ (P - 1) = 1 := by
    have hq_mod : (a ^ (P - 1)) % q = 1 % q := by
      have := Nat.mod_mod_of_dvd (a ^ (P - 1)) hqdvd
      rw [hfermat] at this
      exact this.symm
    have hcast : ((a ^ (P - 1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hq_mod
    simpa [x] using hcast
  have hd_dvd_Pm1 : d ∣ P - 1 := orderOf_dvd_of_pow_eq_one hx_pow
  have hx_ne : x ≠ 0 := by
    intro hx0
    have : (0 : ZMod q) ^ (P - 1) = 1 := by rw [← hx0, hx_pow]
    rw [zero_pow (by omega : P - 1 ≠ 0)] at this
    exact zero_ne_one this
  have hd_dvd_qm1 : d ∣ q - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  have hF_dvd_d : F ∣ d := by
    have hd_pos : d ≠ 0 := by
      intro hd0
      rw [hd0, zero_dvd_iff] at hd_dvd_qm1
      have := hqp.two_le
      omega
    rw [← Nat.factorization_le_iff_dvd (by omega) hd_pos]
    intro r
    by_cases hrF : r ∣ F
    · by_cases hrp : r.Prime
      · by_contra hlt
        have hlt' : d.factorization r < F.factorization r := by omega
        have hFm : F.factorization r ≤ (P - 1).factorization r :=
          (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hFdvd r
        have hd_dvd_div : d ∣ (P - 1) / r := by
          have hr_dvd_Pm1 : r ∣ P - 1 := dvd_trans hrF hFdvd
          have hdiv_ne : (P - 1) / r ≠ 0 := by
            have := Nat.le_of_dvd (by omega) hr_dvd_Pm1
            exact Nat.div_ne_zero_iff.mpr ⟨hrp.ne_zero, this⟩
          rw [← Nat.factorization_le_iff_dvd hd_pos hdiv_ne]
          intro s
          have hfac_div : ((P - 1) / r).factorization s =
              (P - 1).factorization s - if s = r then 1 else 0 := by
            rw [Nat.factorization_div hr_dvd_Pm1, Finsupp.tsub_apply, hrp.factorization]
            by_cases hs : s = r
            · subst hs; simp
            · simp [hs]
          rw [hfac_div]
          have hds := (Nat.factorization_le_iff_dvd hd_pos (by omega)).mpr hd_dvd_Pm1 s
          by_cases hs : s = r
          · subst hs; simp; omega
          · simp [hs, hds]
        have hx_div : x ^ ((P - 1) / r) = 1 := by
          obtain ⟨k, hk⟩ := hd_dvd_div
          rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
        obtain ⟨hgcd, hge1⟩ := hcop r hrp hrF
        set v := (a ^ ((P - 1) / r)) % P
        have hv_mod : v % q = 1 % q := by
          have hvq : (v : ZMod q) = ((1 : ℕ) : ZMod q) := by
            have h1 : (v : ZMod q) = ((a ^ ((P - 1) / r) : ℕ) : ZMod q) := by
              rw [ZMod.natCast_eq_natCast_iff']
              exact Nat.mod_mod_of_dvd (a ^ ((P - 1) / r)) hqdvd
            rw [h1]; simpa [x] using hx_div
          exact (ZMod.natCast_eq_natCast_iff' v 1 q).mp hvq
        have hq_dvd_v1 : q ∣ v - 1 := (Nat.modEq_iff_dvd' hge1).mp hv_mod.symm
        have hq_dvd_gcd : q ∣ Nat.gcd (v - 1) P := Nat.dvd_gcd hq_dvd_v1 hqdvd
        rw [hgcd] at hq_dvd_gcd
        have := Nat.le_of_dvd (by decide) hq_dvd_gcd
        have := hqp.two_le
        omega
      · simp [Nat.factorization_eq_zero_of_not_prime F hrp]
    · simp [Nat.factorization_eq_zero_of_not_dvd hrF]
  have hF_le : F ≤ q - 1 := by
    have := Nat.le_of_dvd (by have := hqp.two_le; omega) (dvd_trans hF_dvd_d hd_dvd_qm1)
    exact this
  omega

private inductive PockCert : Type
  | s : PockCert
  | n (a : ℕ) (fs : List (ℕ × ℕ × PockCert)) : PockCert

private def prodF : List (ℕ × ℕ × PockCert) → ℕ
  | [] => 1
  | (r, e, _) :: rest => r ^ e * prodF rest

private def checkCert : ℕ → ℕ → PockCert → Bool
  | 0, _, _ => false
  | _ + 1, P, .s => isPrime10000 P
  | fuel + 1, P, .n a fs =>
    match fs with
    | [] => false
    | (r0, e0, c0) :: rest =>
      let F := prodF fs
      if Nat.ble 2 P && Nat.blt P (F * F) && Nat.blt P (pow2 80) && Nat.beq ((P - 1) % F) 0 then
        let u := powMod a ((P - 1) / F) P
        let t0 := powMod u (F / r0) P
        Nat.ble 1 e0 && Nat.ble 1 t0 && Nat.beq (Nat.gcd (t0 - 1) P) 1 &&
        Nat.beq (powMod t0 r0 P) 1 &&
        checkCert fuel r0 c0 &&
        rest.all (fun (r, e, c) =>
          let t := powMod u (F / r) P
          Nat.ble 1 e && Nat.ble 1 t && Nat.beq (Nat.gcd (t - 1) P) 1 && checkCert fuel r c)
      else false

private lemma prime_dvd_prodF : ∀ (fs : List (ℕ × ℕ × PockCert)) (p : ℕ),
    p.Prime → (∀ x ∈ fs, x.1.Prime) → p ∣ prodF fs → ∃ x ∈ fs, x.1 = p
  | [], p, hp, _, hd => by
    simp [prodF] at hd
    exact (hp.ne_one hd).elim
  | (r, e, c) :: rest, p, hp, hall, hd => by
    simp only [prodF] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have hpr : p ∣ r := hp.dvd_of_dvd_pow h1
      have hrp : r.Prime := hall (r, e, c) (by simp)
      have heq : r = p := ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr).symm
      exact ⟨(r, e, c), by simp, heq⟩
    · obtain ⟨x, hxmem, hxeq⟩ := prime_dvd_prodF rest p hp (fun y hy => hall y (by simp [hy])) h2
      exact ⟨x, by simp [hxmem], hxeq⟩

private lemma prodF_pos : ∀ fs : List (ℕ × ℕ × PockCert),
    (∀ x ∈ fs, x.1.Prime) → 1 ≤ prodF fs
  | [], _ => by simp [prodF]
  | (r, e, c) :: rest, hall => by
    simp only [prodF]
    have hr : 1 ≤ r ^ e := Nat.one_le_pow e r (hall (r, e, c) (by simp)).pos
    have hrest : 1 ≤ prodF rest := prodF_pos rest (fun y hy => hall y (by simp [hy]))
    exact Nat.mul_le_mul hr hrest

private lemma powMod_u_eq (P F a r : ℕ) (hP2 : 2 ≤ P) (hFdvd : F ∣ P - 1) (hrdvd : r ∣ F)
    (hPlt : P < 4 ^ 40) :
    powMod (powMod a ((P - 1) / F) P) (F / r) P = (a ^ ((P - 1) / r)) % P := by
  have h1 : (P - 1) / F < 4 ^ 40 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have h2 : F / r < 4 ^ 40 := by
    have hFle : F ≤ P - 1 := Nat.le_of_dvd (by omega) hFdvd
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [powMod_eq _ _ P h2, powMod_eq _ _ P h1, ← Nat.pow_mod, ← pow_mul]
  have hexp : (P - 1) / F * (F / r) = (P - 1) / r := by
    obtain ⟨m, hm⟩ := hFdvd
    obtain ⟨k, hk⟩ := hrdvd
    by_cases hF0 : F = 0
    · subst hF0; simp at hm; simp [hm]
    · have hr0 : r ≠ 0 := by intro h0; subst h0; simp at hk; exact hF0 hk
      have h1' : (P - 1) / F = m := by rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hF0)]
      have h2' : F / r = k := by rw [hk, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hr0)]
      have h3' : (P - 1) / r = k * m := by
        rw [hm, hk, mul_assoc, Nat.mul_div_cancel_left (k * m) (Nat.pos_of_ne_zero hr0)]
      rw [h1', h2', h3', mul_comm]
  rw [hexp]

private lemma checkCert_sound : ∀ (fuel : ℕ) (P : ℕ) (c : PockCert), checkCert fuel P c = true → P.Prime
  | 0, _, _, h => by simp [checkCert] at h
  | _ + 1, P, .s, h => isPrime10000_sound P h
  | _ + 1, P, .n a [], h => by simp [checkCert] at h
  | fuel + 1, P, .n a ((r0, e0, c0) :: rest), h => by
    unfold checkCert at h
    dsimp only at h
    split_ifs at h with hcond
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hcond
      obtain ⟨⟨⟨hP2, hFsq⟩, hPlt0⟩, hFmod⟩ := hcond
      have hPlt : P < 4 ^ 40 := by
        have hpow : pow2 80 = 4 ^ 40 := by
          rw [pow2_eq 80 (by decide), show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        omega
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨he0, ht0_ge1⟩, ht0_gcd⟩, hferm_raw⟩, hc0⟩, hrest⟩ := h
      set fs := (r0, e0, c0) :: rest
      set F := prodF fs
      have hFdvd : F ∣ P - 1 := Nat.dvd_of_mod_eq_zero hFmod
      have hr0_prime : r0.Prime := checkCert_sound fuel r0 c0 hc0
      have hall_prime : ∀ x ∈ fs, x.1.Prime := by
        intro x hx
        simp only [fs, List.mem_cons] at hx
        rcases hx with rfl | hxm
        · exact hr0_prime
        · have hxok := hrest x hxm
          rcases x with ⟨rx, ex, cx⟩
          exact checkCert_sound fuel rx cx hxok.2
      have hFpos : 1 ≤ F := prodF_pos fs hall_prime
      have hr0_dvd_F : r0 ∣ F := by
        simp only [F, fs, prodF]
        exact dvd_mul_of_dvd_left (dvd_pow_self r0 (by omega)) _
      have hr0_lt : r0 < 4 ^ 40 := by
        have hFle : F ≤ P - 1 := Nat.le_of_dvd (by omega) hFdvd
        have := Nat.le_of_dvd (by omega) hr0_dvd_F
        omega
      have ht0_eq : powMod (powMod a ((P - 1) / F) P) (F / r0) P = (a ^ ((P - 1) / r0)) % P :=
        powMod_u_eq P F a r0 hP2 hFdvd hr0_dvd_F hPlt
      have hferm : (a ^ (P - 1)) % P = 1 := by
        rw [powMod_eq _ _ P hr0_lt, ht0_eq, ← Nat.pow_mod, ← pow_mul] at hferm_raw
        have hr0_dvd_Pm1 : r0 ∣ P - 1 := dvd_trans hr0_dvd_F hFdvd
        rw [Nat.div_mul_cancel hr0_dvd_Pm1] at hferm_raw
        exact hferm_raw
      apply pocklington_prime P F a hP2 hFpos hFsq hFdvd hferm
      intro r hrp hrdvd
      obtain ⟨x, hxmem, rfl⟩ := prime_dvd_prodF fs r hrp hall_prime hrdvd
      simp only [fs, List.mem_cons] at hxmem
      rcases hxmem with rfl | hxm
      · rw [← ht0_eq]
        exact ⟨ht0_gcd, ht0_ge1⟩
      · have hxok := hrest x hxm
        rcases x with ⟨rx, ex, cx⟩
        have hrx_eq : powMod (powMod a ((P - 1) / F) P) (F / rx) P = (a ^ ((P - 1) / rx)) % P :=
          powMod_u_eq P F a rx hP2 hFdvd hrdvd hPlt
        rw [← hrx_eq]
        exact ⟨hxok.1.2, hxok.1.1.2⟩

/-! ### Part 5: Witness chunks and verification -/

private def chunk0 : List (ℕ × PockCert) := [
  (1,.s),
  (1,.s),
  (1,.s),
  (1,.s),
  (3,.s),
  (1,.s),
  (4,.s),
  (1,.s),
  (6,.s),
  (1,.s),
  (1,.s),
  (3,.s),
  (1,.s),
  (1,.s),
  (5,.s),
  (2,.s),
  (11,.s),
  (1,.s),
  (3,.s),
  (4,.s),
  (6,.s),
  (3,.s),
  (3,.s),
  (5,.s),
  (3,.s),
  (4,.s),
  (1,.s),
  (1,.s),
  (1,.s),
  (4,.s),
  (4,.s),
  (5,.s),
  (1,.s),
  (12,.s),
  (5,.s),
  (2,.s),
  (1,.s),
  (12,.s),
  (1,.s),
  (16,.s),
  (12,.s),
  (1,.s),
  (12,.s),
  (3,.s),
  (3,.s),
  (5,.s),
  (1,.s),
  (4,.s),
  (3,.s),
  (1,.s),
  (7,.s),
  (1,.s),
  (5,.s),
  (15,.s),
  (1,.s),
  (1,.s),
  (12,.s),
  (2,.s),
  (9,.s),
  (6,.s),
  (11,.s),
  (3,.n 2 [(5441,1,.s)]),
  (6,.s),
  (3,.n 2 [(197,1,.s)]),
  (6,.n 2 [(11,2,.s)]),
  (3,.n 2 [(2741,1,.s)]),
  (16,.s),
  (16,.s),
  (14,.s),
  (6,.n 2 [(607,1,.s)]),
  (1,.n 2 [(1031,1,.s)]),
  (1,.n 3 [(2,9,.s)]),
  (24,.s),
  (29,.s),
  (5,.n 2 [(2357,1,.s)]),
  (4,.n 2 [(4003,1,.s)]),
  (3,.n 2 [(757,1,.s)]),
  (5,.n 2 [(3671,1,.s)]),
  (35,.n 2 [(1693,1,.s)]),
  (11,.n 2 [(263,1,.s)]),
  (18,.n 2 [(601,1,.s)]),
  (16,.n 2 [(281,1,.s)]),
  (4,.n 2 [(379,1,.s)]),
  (3,.n 2 [(787,1,.s)]),
  (12,.n 2 [(1697,1,.s)]),
  (12,.n 2 [(8087,1,.s)]),
  (12,.n 2 [(293,1,.s)]),
  (39,.n 2 [(5807,1,.s)]),
  (1,.n 2 [(9649,1,.s)]),
  (7,.n 2 [(4639,1,.s)]),
  (13,.n 2 [(2521,1,.s)]),
  (6,.n 2 [(2141,1,.s)]),
  (12,.n 2 [(1549,1,.s)]),
  (5,.n 2 [(1823,1,.s)]),
  (16,.n 2 [(283,1,.s)]),
  (1,.n 2 [(1499,1,.s)]),
  (3,.n 2 [(1871,1,.s)]),
  (35,.n 2 [(227,1,.s)]),
  (13,.n 2 [(431,1,.s)]),
  (39,.n 2 [(719,1,.s)])
]

private def chunk1 : List (ℕ × PockCert) := [
  (3,.n 2 [(5683,1,.s)]),
  (29,.n 2 [(4861,1,.s)]),
  (20,.n 2 [(491,1,.s)]),
  (41,.n 2 [(1453,1,.s)]),
  (16,.n 2 [(719,1,.s)]),
  (1,.n 2 [(2801,1,.s)]),
  (20,.n 2 [(6653,1,.s)]),
  (16,.n 2 [(547,1,.s)]),
  (14,.n 2 [(4817,1,.s)]),
  (5,.n 2 [(4729,1,.s)]),
  (24,.n 2 [(2677,1,.s)]),
  (37,.n 2 [(1783,1,.s)]),
  (18,.n 2 [(4679,1,.s)]),
  (52,.n 2 [(3529,1,.s)]),
  (32,.n 2 [(3989,1,.s)]),
  (35,.n 2 [(3169,1,.s)]),
  (13,.n 2 [(4729,1,.s)]),
  (17,.n 5 [(2,10,.s)]),
  (67,.n 2 [(761,1,.s),(7,2,.s)]),
  (18,.n 2 [(3067,1,.s)]),
  (18,.n 2 [(1759,1,.s)]),
  (14,.n 2 [(5153,1,.s)]),
  (33,.n 2 [(2411,1,.s)]),
  (44,.n 2 [(1777,1,.s)]),
  (36,.n 2 [(1759,1,.s)]),
  (7,.n 2 [(6199,1,.s)]),
  (60,.n 2 [(811,1,.s),(47,1,.s)]),
  (14,.n 2 [(2579,1,.s)]),
  (3,.n 2 [(1097,1,.s),(283,1,.s)]),
  (23,.n 2 [(2381,1,.s)]),
  (38,.n 2 [(3769,1,.s)]),
  (36,.n 2 [(89,1,.s),(73,1,.s)]),
  (8,.n 2 [(8819,1,.s)]),
  (33,.n 2 [(2287,1,.s)]),
  (52,.n 2 [(1871,1,.s)]),
  (51,.n 2 [(127,1,.s),(113,1,.s)]),
  (37,.n 2 [(1093,1,.s)]),
  (14,.n 2 [(9433,1,.s)]),
  (20,.n 2 [(8923,1,.s)]),
  (6,.n 2 [(7541,1,.s)]),
  (1,.n 2 [(6959,1,.s)]),
  (14,.n 2 [(2789,1,.s)]),
  (17,.n 2 [(3469,1,.s)]),
  (37,.n 2 [(6359,1,.s)]),
  (46,.n 2 [(1223,1,.s)]),
  (21,.n 2 [(2111,1,.s)]),
  (51,.n 2 [(1097,1,.s)]),
  (53,.n 2 [(2633,1,.s)]),
  (35,.n 2 [(3203,1,.s)]),
  (29,.n 2 [(1721,1,.s)]),
  (76,.n 2 [(9533,1,.s)]),
  (17,.n 2 [(857,1,.s),(421,1,.s)]),
  (56,.n 2 [(4561,1,.s)]),
  (55,.n 2 [(2699,1,.s)]),
  (54,.n 2 [(163,1,.s),(43,1,.s)]),
  (61,.n 2 [(433,1,.s),(277,1,.s)]),
  (17,.n 2 [(8521,1,.s)]),
  (43,.n 2 [(7753,1,.s)]),
  (33,.n 5 [(2,16,.s)]),
  (84,.n 2 [(403063,1,.n 2 [(197,1,.s),(31,1,.s)])]),
  (54,.n 2 [(163,1,.s),(127,1,.s)]),
  (24,.n 2 [(4789,1,.s)]),
  (52,.n 2 [(659,1,.s),(41,1,.s)]),
  (53,.n 2 [(347,1,.s),(181,1,.s)]),
  (6,.n 2 [(8461,1,.s)]),
  (33,.n 2 [(2857,1,.s)]),
  (52,.n 2 [(349,1,.s),(113,1,.s)]),
  (87,.n 2 [(6271,1,.s)]),
  (54,.n 2 [(1511,1,.s)]),
  (45,.n 2 [(2333,1,.s)]),
  (12,.n 2 [(7309,1,.s)]),
  (48,.n 2 [(239597,1,.n 2 [(199,1,.s),(43,1,.s)])]),
  (20,.n 2 [(7207,1,.s)]),
  (5,.n 2 [(929,1,.s),(131,1,.s)]),
  (33,.n 2 [(691,1,.s),(139,1,.s)]),
  (61,.n 2 [(4297,1,.s)]),
  (63,.n 2 [(191,1,.s),(31,1,.s)]),
  (33,.n 2 [(5849,1,.s)]),
  (72,.n 2 [(67,2,.s)]),
  (29,.n 2 [(7703,1,.s)]),
  (24,.n 2 [(347,1,.s),(71,1,.s)]),
  (37,.n 2 [(17,2,.s),(67,1,.s)]),
  (51,.n 2 [(811,1,.s),(149,1,.s)]),
  (59,.n 2 [(271,1,.s),(193,1,.s)]),
  (36,.n 2 [(199,1,.s),(83,1,.s)]),
  (41,.n 2 [(79241,1,.n 2 [(283,1,.s)])]),
  (62,.n 2 [(5443,1,.s)]),
  (60,.n 2 [(9479,1,.s)]),
  (61,.n 2 [(4861,1,.s)]),
  (74,.n 2 [(293,1,.s),(137,1,.s)]),
  (35,.n 2 [(66947,1,.n 2 [(179,1,.s),(17,1,.s)])]),
  (63,.n 2 [(2683,1,.s)]),
  (73,.n 2 [(827,1,.s),(431,1,.s)]),
  (20,.n 2 [(8537,1,.s),(601,1,.s)]),
  (39,.n 2 [(57413,1,.n 2 [(463,1,.s)])]),
  (38,.n 2 [(46099,1,.n 2 [(197,1,.s),(13,1,.s)])]),
  (12,.n 2 [(1993,1,.s),(1231,1,.s)]),
  (33,.n 2 [(53189,1,.n 2 [(13297,1,.n 2 [(277,1,.s)])])]),
  (104,.n 2 [(419,1,.s),(389,1,.s)]),
  (49,.n 2 [(1481,1,.s),(421,1,.s)])
]

private def chunk2 : List (ℕ × PockCert) := [
  (67,.n 2 [(7723,1,.s)]),
  (104,.n 2 [(2897,1,.s),(1951,1,.s)]),
  (52,.n 2 [(5501,1,.s)]),
  (16,.n 2 [(449,1,.s),(173,1,.s)]),
  (36,.n 2 [(311,1,.s),(127,1,.s)]),
  (43,.n 2 [(479,1,.s),(379,1,.s)]),
  (69,.n 2 [(6949,1,.s)]),
  (67,.n 3 [(2,12,.s)]),
  (85,.n 2 [(1361,1,.s),(67,1,.s)]),
  (69,.n 2 [(401,1,.s),(163,1,.s)]),
  (39,.n 2 [(4447,1,.s),(2029,1,.s)]),
  (53,.n 2 [(647,1,.s),(239,1,.s)]),
  (68,.n 3 [(463,1,.s),(173,1,.s)]),
  (29,.n 2 [(2351,1,.s),(487,1,.s)]),
  (49,.n 2 [(1361,1,.s),(661,1,.s)]),
  (89,.n 2 [(3779,1,.s),(397,1,.s)]),
  (14,.n 2 [(2999,1,.s),(227,1,.s)]),
  (64,.n 2 [(9859,1,.s)]),
  (75,.n 2 [(6091,1,.s)]),
  (67,.n 2 [(823,1,.s),(127,1,.s)]),
  (88,.n 2 [(37,3,.s)]),
  (111,.n 2 [(1297,1,.s),(547,1,.s)]),
  (134,.n 2 [(3863,1,.s),(2293,1,.s)]),
  (44,.n 2 [(919,1,.s),(479,1,.s)]),
  (91,.n 2 [(1301,1,.s),(211,1,.s)]),
  (87,.n 2 [(90833,1,.n 2 [(811,1,.s)])]),
  (71,.n 2 [(881,1,.s),(757,1,.s)]),
  (63,.n 2 [(5449,1,.s),(163,1,.s)]),
  (77,.n 2 [(389,1,.s),(211,1,.s)]),
  (52,.n 2 [(173,1,.s),(163,1,.s)]),
  (93,.n 2 [(1237,1,.s),(383,1,.s)]),
  (38,.n 2 [(409,1,.s),(229,1,.s)]),
  (118,.n 2 [(6653,1,.s),(769,1,.s)]),
  (71,.n 2 [(607,1,.s),(167,1,.s)]),
  (76,.n 2 [(5857,1,.s),(271,1,.s)]),
  (72,.n 2 [(661,1,.s),(97,1,.s)]),
  (56,.n 2 [(67289,1,.n 2 [(647,1,.s)])]),
  (72,.n 2 [(397,1,.s),(163,1,.s)]),
  (38,.n 2 [(3709,1,.s),(2963,1,.s)]),
  (19,.n 2 [(55351,1,.n 7 [(41,1,.s),(3,3,.s)])]),
  (83,.n 2 [(281,1,.s),(163,1,.s)]),
  (87,.n 2 [(1949,1,.s),(47,1,.s)]),
  (92,.n 2 [(10007,1,.n 2 [(5003,1,.s)])]),
  (105,.n 2 [(5669,1,.s),(3449,1,.s)]),
  (87,.n 2 [(7213,1,.s),(37,1,.s)]),
  (54,.n 2 [(547,1,.s),(223,1,.s)]),
  (49,.n 2 [(2909,1,.s),(1877,1,.s)]),
  (105,.n 2 [(3557,1,.s),(149,1,.s)]),
  (107,.n 2 [(1597,1,.s),(163,1,.s)]),
  (81,.n 2 [(3469,1,.s),(2659,1,.s)]),
  (82,.n 2 [(1753,1,.s),(443,1,.s)]),
  (114,.n 2 [(401,1,.s),(317,1,.s)]),
  (72,.n 2 [(18979,1,.n 2 [(3163,1,.s)])]),
  (90,.n 2 [(601,1,.s),(271,1,.s)]),
  (89,.n 2 [(877,1,.s),(199,1,.s)]),
  (63,.n 2 [(49477,1,.n 3 [(31,1,.s),(19,1,.s)])]),
  (89,.n 2 [(659,1,.s),(617,1,.s)]),
  (44,.n 2 [(787,1,.s),(743,1,.s)]),
  (49,.n 2 [(313,1,.s),(137,1,.s)]),
  (114,.n 2 [(1699,1,.s),(109,1,.s)]),
  (63,.n 2 [(34261,1,.n 2 [(571,1,.s)])]),
  (44,.n 2 [(877,1,.s),(157,1,.s)]),
  (23,.n 2 [(2053,1,.s),(1051,1,.s)]),
  (12,.n 2 [(1643867,1,.n 2 [(6907,1,.s)])]),
  (115,.n 2 [(4357,1,.s),(673,1,.s)]),
  (71,.n 2 [(493333,1,.n 2 [(839,1,.s)])]),
  (99,.n 2 [(2663,1,.s),(467,1,.s)]),
  (38,.n 2 [(9931,1,.s),(293,1,.s)]),
  (104,.n 2 [(19483,1,.n 2 [(191,1,.s)])]),
  (83,.n 2 [(5167,1,.s),(251,1,.s)]),
  (50,.n 2 [(1487,1,.s),(103,1,.s)]),
  (145,.n 2 [(1485739,1,.n 2 [(1399,1,.s)])]),
  (105,.n 2 [(7927,1,.s),(313,1,.s)]),
  (71,.n 2 [(523,1,.s),(5,3,.s)]),
  (115,.n 2 [(1061,1,.s),(557,1,.s)]),
  (111,.n 2 [(40945447,1,.n 2 [(7817,1,.s)])]),
  (53,.n 2 [(401,1,.s),(139,1,.s)]),
  (77,.n 2 [(34031,1,.n 2 [(83,1,.s),(41,1,.s)])]),
  (95,.n 2 [(157,1,.s),(151,1,.s)]),
  (44,.n 2 [(5167,1,.s),(41,1,.s)]),
  (114,.n 2 [(83267,1,.n 2 [(79,1,.s),(31,1,.s)])]),
  (81,.n 2 [(6659,1,.s),(2029,1,.s)]),
  (88,.n 2 [(967,1,.s),(619,1,.s)]),
  (90,.n 2 [(24481,1,.n 11 [(2,5,.s),(17,1,.s)])]),
  (91,.n 2 [(871517,1,.n 2 [(9473,1,.s)])]),
  (35,.n 2 [(2749,1,.s),(1019,1,.s)]),
  (32,.n 2 [(839,1,.s),(307,1,.s)]),
  (121,.n 2 [(5381,1,.s),(181,1,.s)]),
  (73,.n 2 [(29959,1,.n 2 [(4993,1,.s)]),(379,1,.s)]),
  (87,.n 2 [(3847,1,.s),(2377,1,.s)]),
  (54,.n 2 [(4421,1,.s),(223,1,.s)]),
  (105,.n 2 [(10039,1,.n 2 [(239,1,.s)]),(11,2,.s)]),
  (149,.n 2 [(45439,1,.n 2 [(7573,1,.s)]),(3607,1,.s)]),
  (68,.n 2 [(1439,1,.s),(137,1,.s)]),
  (72,.n 2 [(9533,1,.s),(167,1,.s)]),
  (85,.n 2 [(2777,1,.s),(331,1,.s)]),
  (148,.n 2 [(8929,1,.s),(409,1,.s)]),
  (49,.n 2 [(2671,1,.s),(1693,1,.s)]),
  (132,.n 2 [(2159551,1,.n 2 [(4799,1,.s)])]),
  (99,.n 2 [(349,1,.s),(263,1,.s)])
]

private def chunk3 : List (ℕ × PockCert) := [
  (127,.n 2 [(1723,1,.s),(103,1,.s)]),
  (41,.n 2 [(118747,1,.n 2 [(733,1,.s)]),(5261,1,.s)]),
  (68,.n 2 [(18131,1,.n 2 [(7,2,.s),(37,1,.s)]),(2131,1,.s)]),
  (107,.n 2 [(1151,1,.s),(83,1,.s)]),
  (83,.n 2 [(12637,1,.n 2 [(3,5,.s)]),(101,1,.s)]),
  (99,.n 2 [(1171,1,.s),(47,1,.s)]),
  (63,.n 2 [(1571,1,.s),(257,1,.s)]),
  (77,.n 2 [(2143,1,.s),(1433,1,.s)]),
  (91,.n 2 [(65551,1,.n 2 [(5,2,.s),(23,1,.s)])]),
  (203,.n 2 [(3229357,1,.n 2 [(163,1,.s),(127,1,.s)])]),
  (121,.n 2 [(1867,1,.s),(727,1,.s)]),
  (1,.n 2 [(5867,1,.s),(3253,1,.s)]),
  (91,.n 2 [(336121,1,.n 2 [(2801,1,.s)])]),
  (92,.n 2 [(50833,1,.n 2 [(353,1,.s)])]),
  (119,.n 2 [(863,1,.s),(827,1,.s)]),
  (17,.n 2 [(7577,1,.s),(1831,1,.s)]),
  (114,.n 2 [(47279,1,.n 2 [(307,1,.s)])]),
  (118,.n 2 [(2671,1,.s),(107,1,.s)]),
  (93,.n 2 [(7993,1,.s),(4649,1,.s)]),
  (107,.n 2 [(2833,1,.s),(173,1,.s)]),
  (99,.n 2 [(7577,1,.s),(853,1,.s)]),
  (92,.n 2 [(75527,1,.n 2 [(3433,1,.s)])]),
  (87,.n 2 [(88463,1,.n 2 [(4021,1,.s)])]),
  (63,.n 2 [(2423,1,.s),(1523,1,.s)]),
  (36,.n 2 [(4177,1,.s),(677,1,.s)]),
  (20,.n 2 [(750661,1,.n 2 [(12511,1,.n 2 [(139,1,.s)])])]),
  (91,.n 2 [(153059,1,.n 2 [(743,1,.s)])]),
  (91,.n 2 [(225067,1,.n 2 [(37511,1,.n 2 [(11,2,.s),(31,1,.s)])])]),
  (119,.n 2 [(3529,1,.s),(277,1,.s)]),
  (4,.n 2 [(1255993,1,.n 2 [(887,1,.s),(59,1,.s)])]),
  (73,.n 2 [(206279,1,.n 2 [(6067,1,.s)])]),
  (12,.n 2 [(7603,1,.s),(3109,1,.s)]),
  (105,.n 2 [(2803,1,.s),(107,1,.s)]),
  (67,.n 2 [(757927,1,.n 2 [(79,1,.s),(41,1,.s)])]),
  (83,.n 2 [(117563,1,.n 2 [(1367,1,.s)])]),
  (87,.n 2 [(3823,1,.s),(41,1,.s)]),
  (88,.n 2 [(7901,1,.s),(1097,1,.s)]),
  (163,.n 2 [(20515133,1,.n 2 [(6959,1,.s)])]),
  (90,.n 2 [(43777,1,.n 5 [(2,8,.s)]),(653,1,.s)]),
  (87,.n 2 [(426697,1,.n 2 [(773,1,.s)])]),
  (69,.n 2 [(366983,1,.n 2 [(2383,1,.s)])]),
  (48,.n 2 [(9929,1,.s),(9043,1,.s)]),
  (115,.n 2 [(661,1,.s),(367,1,.s)]),
  (104,.n 2 [(12251,1,.n 2 [(5,3,.s)]),(7489,1,.s)]),
  (138,.n 2 [(1093159,1,.n 2 [(5521,1,.s)])]),
  (85,.n 2 [(10597,1,.n 2 [(883,1,.s)]),(1753,1,.s)]),
  (37,.n 2 [(11981,1,.n 2 [(599,1,.s)]),(2237,1,.s)]),
  (76,.n 2 [(34429,1,.n 2 [(151,1,.s),(19,1,.s)]),(1483,1,.s)]),
  (118,.n 2 [(2684663,1,.n 2 [(53,1,.s),(43,1,.s)])]),
  (48,.n 2 [(8377,1,.s),(3373,1,.s)]),
  (123,.n 2 [(509,1,.s),(331,1,.s)]),
  (92,.n 2 [(2535781,1,.n 2 [(3251,1,.s)])]),
  (127,.n 2 [(1747,1,.s),(967,1,.s)]),
  (183,.n 2 [(972133,1,.n 2 [(163,1,.s),(71,1,.s)])]),
  (87,.n 2 [(2970977,1,.n 2 [(409,1,.s),(227,1,.s)])]),
  (81,.n 2 [(23743,1,.n 2 [(1319,1,.s)]),(2437,1,.s)]),
  (69,.n 2 [(4969,1,.s),(4133,1,.s)]),
  (107,.n 2 [(1657867,1,.n 2 [(5639,1,.s)])]),
  (113,.n 2 [(5397127,1,.n 2 [(7559,1,.s)])]),
  (83,.n 2 [(613267,1,.n 2 [(2377,1,.s)])]),
  (219,.n 2 [(7547,1,.s),(3571,1,.s)]),
  (95,.n 2 [(2423,1,.s),(769,1,.s)]),
  (49,.n 2 [(1049,1,.s),(443,1,.s),(421,1,.s)]),
  (115,.n 2 [(12323,1,.n 2 [(101,1,.s),(61,1,.s)]),(4273,1,.s)]),
  (143,.n 2 [(5197,1,.s),(3,7,.s)]),
  (199,.n 2 [(61861,1,.n 2 [(1031,1,.s)]),(4817,1,.s)]),
  (87,.n 2 [(4481,1,.s),(257,1,.s)]),
  (89,.n 2 [(1669,1,.s),(821,1,.s)]),
  (115,.n 2 [(1511,1,.s),(311,1,.s)]),
  (14,.n 2 [(11031547,1,.n 2 [(1838591,1,.n 2 [(14143,1,.n 2 [(2357,1,.s)])])])]),
  (83,.n 2 [(8963,1,.s),(2939,1,.s)]),
  (86,.n 2 [(833713,1,.n 2 [(1579,1,.s)])]),
  (18,.n 2 [(79829,1,.n 2 [(2851,1,.s)]),(349,1,.s)]),
  (83,.n 2 [(23,3,.s),(6101,1,.s)]),
  (145,.n 2 [(2069,1,.s),(113,1,.s)]),
  (146,.n 2 [(9311,1,.s),(6421,1,.s)]),
  (82,.n 2 [(119227,1,.n 2 [(641,1,.s)]),(2087,1,.s)]),
  (121,.n 2 [(118717,1,.n 2 [(761,1,.s)]),(397,1,.s)]),
  (83,.n 2 [(42011939,1,.n 2 [(12511,1,.n 2 [(139,1,.s)])])]),
  (81,.n 2 [(8161,1,.s),(223,1,.s)]),
  (24,.n 2 [(4621,1,.s),(1579,1,.s)]),
  (121,.n 2 [(2810911,1,.n 2 [(2179,1,.s)])]),
  (87,.n 2 [(1547671,1,.n 2 [(2243,1,.s)])]),
  (98,.n 2 [(8861,1,.s),(149,1,.s)]),
  (92,.n 2 [(399043,1,.n 2 [(3167,1,.s)])]),
  (88,.n 2 [(413887,1,.n 2 [(6271,1,.s)])]),
  (4,.n 2 [(5779,1,.s),(5659,1,.s)]),
  (99,.n 2 [(1304581,1,.n 2 [(1279,1,.s)])]),
  (182,.n 2 [(8689,1,.s),(7607,1,.s)]),
  (46,.n 2 [(69857,1,.n 2 [(59,1,.s),(37,1,.s)]),(461,1,.s)]),
  (41,.n 2 [(3162373,1,.n 2 [(8501,1,.s)])]),
  (138,.n 2 [(91199,1,.n 2 [(45599,1,.n 2 [(3257,1,.s)])]),(233,1,.s)]),
  (64,.n 2 [(2698687,1,.n 2 [(479,1,.s),(313,1,.s)])]),
  (162,.n 2 [(131,2,.s),(367,1,.s)]),
  (156,.n 3 [(271,1,.s),(211,1,.s),(5,3,.s)]),
  (138,.n 2 [(7535659,1,.n 2 [(5683,1,.s)])]),
  (237,.n 2 [(3847,1,.s),(2713,1,.s)]),
  (134,.n 2 [(3761,1,.s),(7,3,.s)]),
  (144,.n 2 [(7537,1,.s),(1471,1,.s)]),
  (145,.n 2 [(1861,1,.s),(1303,1,.s)])
]

private def chunk4 : List (ℕ × PockCert) := [
  (23,.n 2 [(1424608531,1,.n 2 [(2239,1,.s),(167,1,.s)])]),
  (146,.n 2 [(796141,1,.n 2 [(4423,1,.s)])]),
  (138,.n 2 [(2347,1,.s),(643,1,.s)]),
  (158,.n 2 [(45767,1,.n 2 [(467,1,.s)]),(9533,1,.s)]),
  (67,.n 2 [(1006237,1,.n 2 [(11,3,.s)])]),
  (189,.n 2 [(37717,1,.n 2 [(449,1,.s)]),(5749,1,.s)]),
  (61,.n 2 [(1574611,1,.n 2 [(719,1,.s),(73,1,.s)])]),
  (219,.n 2 [(22343407,1,.n 2 [(219053,1,.n 2 [(2381,1,.s)])])]),
  (63,.n 2 [(12872141,1,.n 2 [(857,1,.s),(751,1,.s)])]),
  (91,.n 2 [(1667,1,.s),(953,1,.s)]),
  (156,.n 2 [(1131113,1,.n 2 [(8317,1,.s)])]),
  (132,.n 2 [(3469,1,.s),(3079,1,.s)]),
  (123,.n 2 [(20809,1,.n 2 [(17,2,.s)]),(7573,1,.s)]),
  (92,.n 2 [(2437,1,.s),(2003,1,.s)]),
  (143,.n 2 [(1224953,1,.n 2 [(9007,1,.s)])]),
  (61,.n 2 [(2955269,1,.n 2 [(1861,1,.s)])]),
  (3,.n 2 [(10143893,1,.n 2 [(5623,1,.s)])]),
  (189,.n 2 [(8929,1,.s),(8093,1,.s)]),
  (93,.n 2 [(1654921,1,.n 2 [(4597,1,.s)])]),
  (77,.n 2 [(15649,1,.n 2 [(163,1,.s)]),(5839,1,.s)]),
  (12,.n 2 [(25031,1,.n 2 [(2503,1,.s)]),(2777,1,.s)]),
  (159,.n 2 [(15210991,1,.n 2 [(211,1,.s),(89,1,.s)])]),
  (145,.n 2 [(659843,1,.n 2 [(919,1,.s)])]),
  (169,.n 2 [(6637,1,.s),(1319,1,.s)]),
  (125,.n 2 [(12498047,1,.n 2 [(139,1,.s),(67,1,.s)])]),
  (178,.n 2 [(11827687,1,.n 2 [(151637,1,.n 2 [(227,1,.s),(167,1,.s)])])]),
  (119,.n 2 [(6302431,1,.n 2 [(293,1,.s),(239,1,.s)])]),
  (84,.n 2 [(26861,1,.n 2 [(79,1,.s),(17,1,.s)]),(5779,1,.s)]),
  (91,.n 2 [(7845121,1,.n 13 [(2,8,.s),(227,1,.s)])]),
  (38,.n 2 [(7049531,1,.n 2 [(283,1,.s),(53,1,.s)])]),
  (159,.n 2 [(1026041,1,.n 2 [(227,1,.s),(113,1,.s)])]),
  (144,.n 2 [(634681,1,.n 2 [(43,1,.s),(41,1,.s)])]),
  (118,.n 2 [(11847523,1,.n 2 [(7027,1,.s)])]),
  (16,.n 2 [(6246697,1,.n 2 [(6053,1,.s)])]),
  (48,.n 2 [(93851,1,.n 2 [(1877,1,.s)]),(6733,1,.s)]),
  (43,.n 2 [(8849,1,.s),(919,1,.s)]),
  (148,.n 2 [(4013,1,.s),(967,1,.s)]),
  (123,.n 2 [(1762039,1,.n 2 [(1847,1,.s)])]),
  (155,.n 2 [(736367,1,.n 2 [(1301,1,.s)])]),
  (145,.n 2 [(553057,1,.n 2 [(823,1,.s)])]),
  (178,.n 2 [(3767,1,.s),(2473,1,.s)]),
  (161,.n 2 [(13129331,1,.n 2 [(4481,1,.s)])]),
  (17,.n 2 [(104933,1,.n 2 [(709,1,.s)]),(587,1,.s)]),
  (67,.n 2 [(8263531,1,.n 2 [(491,1,.s),(17,1,.s)])]),
  (119,.n 2 [(1093,1,.s),(701,1,.s)]),
  (87,.n 2 [(6805013,1,.n 2 [(4561,1,.s)])]),
  (159,.n 2 [(10061,1,.n 2 [(503,1,.s)]),(233,1,.s)]),
  (161,.n 2 [(1051003,1,.n 2 [(19463,1,.n 2 [(263,1,.s)])])]),
  (123,.n 2 [(9887,1,.s),(2141,1,.s)]),
  (61,.n 2 [(10212317,1,.n 2 [(9491,1,.s)])]),
  (139,.n 2 [(118907869,1,.n 2 [(20347,1,.n 2 [(3391,1,.s)])])]),
  (121,.n 2 [(4513,1,.s),(2647,1,.s)]),
  (209,.n 2 [(9689,1,.s),(1021,1,.s)]),
  (119,.n 2 [(162499,1,.n 2 [(73,1,.s),(53,1,.s)]),(971,1,.s)]),
  (157,.n 2 [(1020353,1,.n 2 [(149,1,.s),(107,1,.s)])]),
  (90,.n 2 [(7309,1,.s),(1879,1,.s)]),
  (196,.n 2 [(579497,1,.n 2 [(4261,1,.s)]),(821,1,.s)]),
  (161,.n 2 [(1471681,1,.n 11 [(73,1,.s),(2,6,.s)])]),
  (143,.n 2 [(1005726437,1,.n 2 [(641,1,.s),(211,1,.s)])]),
  (172,.n 2 [(26975411,1,.n 2 [(661,1,.s),(53,1,.s)])]),
  (35,.n 2 [(141514073,1,.n 2 [(2527037,1,.n 2 [(2833,1,.s)])])]),
  (39,.n 2 [(14471659,1,.n 2 [(47293,1,.n 2 [(563,1,.s)])])]),
  (99,.n 2 [(734411,1,.n 2 [(271,2,.s)]),(197,1,.s)]),
  (161,.n 2 [(18869,1,.n 2 [(89,1,.s),(53,1,.s)]),(223,1,.s)]),
  (172,.n 2 [(14369,1,.n 2 [(449,1,.s)]),(1777,1,.s)]),
  (190,.n 2 [(2693767,1,.n 2 [(1669,1,.s)])]),
  (229,.n 2 [(88811,1,.n 2 [(107,1,.s),(83,1,.s)]),(1291,1,.s)]),
  (159,.n 2 [(7817,1,.s),(643,1,.s)]),
  (43,.n 2 [(29741,1,.n 2 [(1487,1,.s)]),(6691,1,.s)]),
  (138,.n 2 [(9467,1,.s),(3767,1,.s)]),
  (72,.n 2 [(12089251,1,.n 2 [(3,5,.s),(199,1,.s)])]),
  (183,.n 2 [(1171,1,.s),(1087,1,.s)]),
  (61,.n 2 [(5879,1,.s),(4783,1,.s)]),
  (169,.n 2 [(6091,1,.s),(1567,1,.s)]),
  (181,.n 2 [(199289,1,.n 2 [(859,1,.s)]),(1063,1,.s)]),
  (220,.n 3 [(3413,1,.s),(311,1,.s),(29,1,.s)]),
  (161,.n 2 [(6423523,1,.n 2 [(152941,1,.n 2 [(2549,1,.s)])])]),
  (61,.n 2 [(4421,1,.s),(907,1,.s),(271,1,.s)]),
  (166,.n 2 [(31,2,.s),(877,1,.s)]),
  (186,.n 2 [(5867,1,.s),(7,3,.s)]),
  (127,.n 2 [(126739,1,.n 2 [(2347,1,.s)]),(4261,1,.s)]),
  (215,.n 2 [(7069,1,.s),(5261,1,.s)]),
  (138,.n 2 [(181919,1,.n 2 [(8269,1,.s)]),(5849,1,.s)]),
  (105,.n 2 [(18679,1,.n 2 [(283,1,.s)]),(463,1,.s)]),
  (177,.n 2 [(1248151,1,.n 2 [(157,1,.s),(53,1,.s)])]),
  (39,.n 2 [(8177847289,1,.n 2 [(270217,1,.n 7 [(3,5,.s),(139,1,.s)])])]),
  (150,.n 2 [(10009,1,.n 2 [(139,1,.s)]),(1327,1,.s)]),
  (146,.n 2 [(8467297,1,.n 2 [(457,1,.s),(193,1,.s)])]),
  (121,.n 2 [(77743,1,.n 2 [(617,1,.s)]),(2441,1,.s)]),
  (102,.n 2 [(5167441,1,.n 2 [(7177,1,.s)])]),
  (150,.n 2 [(29345611,1,.n 2 [(19963,1,.n 2 [(1109,1,.s)])])]),
  (105,.n 2 [(9949,1,.s),(887,1,.s)]),
  (169,.n 2 [(51283,1,.n 2 [(37,1,.s),(11,1,.s)]),(1823,1,.s)]),
  (143,.n 2 [(6274843,1,.n 2 [(3049,1,.s)])]),
  (123,.n 2 [(111721,1,.n 2 [(7,2,.s),(19,1,.s)]),(1783,1,.s)]),
  (140,.n 2 [(2468117,1,.n 2 [(487,1,.s),(181,1,.s)])]),
  (155,.n 2 [(7389901,1,.n 2 [(3,3,.s),(5,2,.s),(23,1,.s)])]),
  (121,.n 2 [(31183,1,.n 2 [(5197,1,.s)]),(8663,1,.s)]),
  (140,.n 2 [(13466309,1,.n 2 [(3366577,1,.n 2 [(7793,1,.s)])])]),
  (168,.n 2 [(1378319,1,.n 2 [(13003,1,.n 2 [(197,1,.s)])])])
]

private def chunk5 : List (ℕ × PockCert) := [
  (202,.n 2 [(4759,1,.s),(4451,1,.s)]),
  (190,.n 2 [(3527,1,.s),(1451,1,.s)]),
  (181,.n 2 [(2410522619,1,.n 2 [(73237,1,.n 2 [(359,1,.s)])])]),
  (175,.n 2 [(4073837,1,.n 2 [(499,1,.s),(157,1,.s)])]),
  (63,.n 2 [(9437,1,.s),(2557,1,.s)]),
  (168,.n 2 [(25237,1,.n 2 [(701,1,.s)]),(449,1,.s)]),
  (143,.n 2 [(6379,1,.s),(2657,1,.s)]),
  (194,.n 2 [(29030647,1,.n 2 [(997,1,.s),(211,1,.s)])]),
  (95,.n 2 [(3949031083,1,.n 2 [(7919,1,.s),(4889,1,.s)])]),
  (173,.n 2 [(3613,1,.s),(1607,1,.s)]),
  (221,.n 2 [(271637,1,.n 2 [(1151,1,.s)]),(1301,1,.s)]),
  (182,.n 2 [(20319011,1,.n 2 [(34439,1,.n 2 [(257,1,.s)])])]),
  (51,.n 2 [(8501,1,.s),(6793,1,.s)]),
  (105,.n 2 [(11411,1,.n 2 [(163,1,.s)]),(2131,1,.s)]),
  (124,.n 2 [(653072897,1,.n 3 [(3877,1,.s),(2,9,.s)])]),
  (188,.n 2 [(935529310151,1,.n 2 [(1129,1,.s),(1069,1,.s)])]),
  (127,.n 2 [(15120757,1,.n 3 [(113,1,.s),(3,4,.s)])]),
  (188,.n 2 [(604699,1,.n 2 [(1039,1,.s)]),(1061,1,.s)]),
  (118,.n 2 [(31769,1,.n 2 [(19,2,.s)]),(4493,1,.s)]),
  (87,.n 2 [(13249,1,.n 7 [(2,6,.s),(23,1,.s)]),(2237,1,.s)]),
  (121,.n 2 [(74135251,1,.n 2 [(523,1,.s),(5,3,.s)])]),
  (46,.n 2 [(9649,1,.s),(5741,1,.s)]),
  (139,.n 2 [(4830361,1,.n 2 [(40253,1,.n 2 [(347,1,.s)])])]),
  (222,.n 2 [(6553,1,.s),(3301,1,.s)]),
  (119,.n 2 [(13254487,1,.n 2 [(13721,1,.n 2 [(7,3,.s)])])]),
  (146,.n 2 [(10789,1,.n 2 [(31,1,.s),(29,1,.s)]),(1783,1,.s)]),
  (121,.n 2 [(46679537,1,.n 2 [(139,2,.s)])]),
  (156,.n 2 [(5056273,1,.n 2 [(73,1,.s),(37,1,.s)])]),
  (119,.n 2 [(21377,1,.n 2 [(167,1,.s)]),(9743,1,.s)]),
  (159,.n 2 [(4493849,1,.n 2 [(191,1,.s),(173,1,.s)])]),
  (166,.n 2 [(147483811,1,.n 2 [(3911,1,.s),(419,1,.s)])]),
  (87,.n 2 [(835607,1,.n 2 [(14407,1,.n 2 [(7,4,.s)])]),(439,1,.s)]),
  (168,.n 2 [(2797,1,.s),(1229,1,.s)]),
  (183,.n 2 [(8532179,1,.n 2 [(1987,1,.s),(113,1,.s)])]),
  (63,.n 2 [(19087,1,.n 2 [(3181,1,.s)]),(6911,1,.s)]),
  (134,.n 2 [(652400299,1,.n 3 [(11,3,.s),(313,1,.s)])]),
  (76,.n 2 [(5303,1,.s),(2543,1,.s)]),
  (221,.n 2 [(170773,1,.n 2 [(107,1,.s),(19,1,.s)]),(12721,1,.n 13 [(53,1,.s),(2,4,.s)])]),
  (156,.n 2 [(9197537,1,.n 2 [(1459,1,.s),(197,1,.s)])]),
  (201,.n 2 [(13171,1,.n 2 [(439,1,.s)]),(1321,1,.s)]),
  (159,.n 2 [(99926773,1,.n 2 [(1181,1,.s),(641,1,.s)])]),
  (139,.n 2 [(16781129,1,.n 2 [(89,1,.s),(7,2,.s)])]),
  (53,.n 2 [(88466221,1,.n 2 [(10457,1,.n 2 [(1307,1,.s)])])]),
  (186,.n 2 [(95737,1,.n 2 [(3989,1,.s)]),(7457,1,.s)]),
  (77,.n 2 [(129648943,1,.n 2 [(7687,1,.s),(937,1,.s)])]),
  (81,.n 2 [(13220131,1,.n 2 [(97,1,.s),(59,1,.s)]),(2789,1,.s)]),
  (183,.n 2 [(95114783,1,.n 2 [(2797,1,.s),(347,1,.s)])]),
  (190,.n 2 [(83987,1,.n 2 [(857,1,.s)]),(25867,1,.n 2 [(479,1,.s)])]),
  (72,.n 2 [(47752759,1,.n 2 [(1693,1,.s),(1567,1,.s)])]),
  (178,.n 2 [(76157,1,.n 2 [(241,1,.s),(79,1,.s)]),(727,1,.s)]),
  (75,.n 2 [(88478671,1,.n 2 [(6907,1,.s),(61,1,.s)])]),
  (164,.n 2 [(77773,1,.n 2 [(6481,1,.s)]),(809,1,.s)]),
  (111,.n 2 [(478896043,1,.n 2 [(9697,1,.s),(8231,1,.s)])]),
  (93,.n 2 [(29531,1,.n 2 [(2953,1,.s)]),(3821,1,.s)]),
  (134,.n 2 [(249187,1,.n 2 [(349,1,.s),(17,1,.s)]),(5419,1,.s)]),
  (189,.n 2 [(3041,1,.s),(2531,1,.s)]),
  (165,.n 2 [(62927,1,.n 2 [(431,1,.s)]),(409,1,.s)]),
  (102,.n 2 [(145398889,1,.n 2 [(1297,1,.s),(173,1,.s)])]),
  (218,.n 2 [(67508514727,1,.n 2 [(3347,1,.s),(251,1,.s)])]),
  (136,.n 2 [(78367,1,.n 2 [(353,1,.s)]),(3637,1,.s)]),
  (157,.n 2 [(54066223,1,.n 2 [(587,1,.s),(43,1,.s)])]),
  (193,.n 2 [(5171,1,.s),(2417,1,.s)]),
  (56,.n 2 [(3273211,1,.n 7 [(3,6,.s),(449,1,.s)]),(13679,1,.n 2 [(977,1,.s)])]),
  (208,.n 2 [(5648393,1,.n 2 [(706049,1,.n 3 [(2,9,.s),(197,1,.s)])])]),
  (150,.n 2 [(33599,1,.n 2 [(157,1,.s),(107,1,.s)]),(9859,1,.s)]),
  (39,.n 2 [(47694431,1,.n 2 [(31,2,.s),(709,1,.s)])]),
  (18,.n 2 [(133999,1,.n 2 [(971,1,.s)]),(6131,1,.s)]),
  (185,.n 2 [(4657,1,.s),(199,1,.s),(11,2,.s)]),
  (195,.n 2 [(55589,1,.n 2 [(1069,1,.s)]),(6481,1,.s)]),
  (194,.n 2 [(109104829,1,.n 2 [(15649,1,.n 2 [(163,1,.s)])])]),
  (60,.n 2 [(632156530567,1,.n 2 [(5261,1,.s),(937,1,.s)])]),
  (183,.n 2 [(260081,1,.n 2 [(3251,1,.s)]),(2011,1,.s)]),
  (14,.n 2 [(252037,1,.n 2 [(7001,1,.s)]),(88339,1,.n 2 [(14723,1,.n 2 [(433,1,.s)])])]),
  (201,.n 2 [(4720787,1,.n 2 [(751,1,.s),(449,1,.s)])]),
  (225,.n 2 [(270988309,1,.n 2 [(3539,1,.s),(709,1,.s)])]),
  (67,.n 2 [(526291,1,.n 2 [(331,1,.s),(53,1,.s)]),(6581,1,.s)]),
  (81,.n 2 [(84212701,1,.n 2 [(13,2,.s),(151,1,.s)])]),
  (150,.n 2 [(8379653,1,.n 2 [(35507,1,.n 2 [(433,1,.s)])])]),
  (17,.n 2 [(1798019999,1,.n 2 [(81043,1,.n 2 [(1039,1,.s)])])]),
  (82,.n 2 [(59723,1,.n 2 [(2297,1,.s)]),(7907,1,.s)]),
  (216,.n 2 [(18803269,1,.n 2 [(461,1,.s),(103,1,.s)])]),
  (107,.n 2 [(10124999,1,.n 2 [(2251,1,.s),(173,1,.s)]),(2273,1,.s)]),
  (169,.n 2 [(15718613,1,.n 2 [(199,1,.s),(7,2,.s)])]),
  (195,.n 2 [(5623,1,.s),(1367,1,.s)]),
  (172,.n 2 [(4293934451,1,.n 2 [(83,1,.s),(71,1,.s),(59,1,.s)])]),
  (146,.n 2 [(446031211,1,.n 2 [(257,1,.s),(83,1,.s)])]),
  (218,.n 2 [(4639,1,.s),(337,1,.s),(11,2,.s)]),
  (201,.n 2 [(173287349,1,.n 2 [(7591,1,.s),(439,1,.s)])]),
  (144,.n 2 [(36457,1,.n 2 [(7,2,.s),(31,1,.s)]),(4787,1,.s)]),
  (233,.n 2 [(1507250293,1,.n 2 [(149351,1,.n 2 [(103,1,.s),(29,1,.s)])])]),
  (221,.n 2 [(5726293,1,.n 2 [(71,1,.s),(47,1,.s)])]),
  (91,.n 2 [(27953,1,.n 2 [(1747,1,.s)]),(6221,1,.s)]),
  (164,.n 2 [(7706591,1,.n 2 [(863,1,.s),(47,1,.s)])]),
  (162,.n 2 [(177572762483,1,.n 2 [(9521,1,.s),(6091,1,.s)])]),
  (203,.n 2 [(625551019,1,.n 2 [(140321,1,.n 2 [(877,1,.s)])])]),
  (192,.n 2 [(25951,1,.n 2 [(173,1,.s)]),(9497,1,.s)]),
  (192,.n 2 [(426707,1,.n 2 [(1051,1,.s)]),(613,1,.s)]),
  (185,.n 2 [(1901087,1,.n 2 [(86413,1,.n 2 [(379,1,.s)])]),(499,1,.s)]),
  (90,.n 2 [(178973,1,.n 2 [(443,1,.s)]),(3797,1,.s)]),
  (111,.n 2 [(67121,1,.n 2 [(839,1,.s)]),(6337,1,.s)])
]

private def chunk6 : List (ℕ × PockCert) := [
  (29,.n 2 [(5770531307,1,.n 2 [(977,1,.s),(223,1,.s)])]),
  (5,.n 2 [(198212511527,1,.n 2 [(8677,1,.s),(4793,1,.s)])]),
  (150,.n 2 [(80779,1,.n 2 [(13463,1,.n 2 [(127,1,.s)])]),(30367,1,.n 2 [(241,1,.s)])]),
  (88,.n 2 [(1490297,1,.n 2 [(1741,1,.s)]),(23041,1,.n 11 [(2,9,.s)])]),
  (203,.n 2 [(33487,1,.n 2 [(5581,1,.s)]),(941,1,.s)]),
  (24,.n 2 [(44987,1,.n 2 [(271,1,.s)]),(4243,1,.s)]),
  (178,.n 2 [(966893,1,.n 2 [(241,1,.s),(59,1,.s)]),(7309,1,.s)]),
  (172,.n 2 [(40729771,1,.n 2 [(601,1,.s),(251,1,.s)])]),
  (102,.n 2 [(5647254553,1,.n 2 [(331,1,.s),(233,1,.s)])]),
  (211,.n 2 [(14930107,1,.n 2 [(383,1,.s),(89,1,.s)])]),
  (53,.n 2 [(8719199,1,.n 2 [(239,1,.s),(37,1,.s)]),(8369,1,.s)]),
  (209,.n 2 [(6592933,1,.n 2 [(4259,1,.s)])]),
  (99,.n 2 [(3572449,1,.n 7 [(199,1,.s),(2,5,.s)]),(4651,1,.s)]),
  (194,.n 2 [(45727607,1,.n 2 [(4721,1,.s),(167,1,.s)])]),
  (119,.n 2 [(45949,1,.n 2 [(547,1,.s)]),(11393,1,.n 3 [(2,7,.s)])]),
  (203,.n 2 [(1949,1,.s),(251,1,.s),(97,1,.s)]),
  (212,.n 2 [(8157013,1,.n 2 [(679751,1,.n 2 [(2719,1,.s)])])]),
  (150,.n 2 [(15955543,1,.n 2 [(98491,1,.n 2 [(67,1,.s),(7,2,.s)])])]),
  (201,.n 2 [(586216889,1,.n 2 [(4177,1,.s),(331,1,.s)])]),
  (99,.n 2 [(4271594429,1,.n 2 [(1320023,1,.n 2 [(2069,1,.s)])])]),
  (195,.n 2 [(7035253,1,.n 2 [(1373,1,.s),(61,1,.s)])]),
  (37,.n 2 [(248302796341,1,.n 2 [(5527,1,.s),(179,1,.s)])]),
  (204,.n 2 [(92551,1,.n 2 [(617,1,.s)]),(2843,1,.s)]),
  (223,.n 2 [(60679,1,.n 2 [(3371,1,.s)]),(10007,1,.n 2 [(5003,1,.s)])]),
  (91,.n 2 [(83234219,1,.n 2 [(368293,1,.n 2 [(653,1,.s)])])]),
  (209,.n 2 [(17807,1,.n 2 [(307,1,.s)]),(13841,1,.n 2 [(173,1,.s)])]),
  (51,.n 2 [(45958072387,1,.n 2 [(2909107,1,.n 2 [(5573,1,.s)])])]),
  (139,.n 2 [(22872163,1,.n 2 [(641,1,.s),(313,1,.s)])]),
  (221,.n 2 [(6860963,1,.n 2 [(541,1,.s),(373,1,.s)])]),
  (168,.n 2 [(102551,1,.n 2 [(293,1,.s),(5,2,.s)]),(4127,1,.s)]),
  (159,.n 2 [(26298263,1,.n 2 [(17099,1,.n 2 [(103,1,.s),(83,1,.s)])])]),
  (220,.n 2 [(38489909,1,.n 2 [(9173,1,.s)])]),
  (63,.n 2 [(912089,1,.n 2 [(4957,1,.s)]),(55603,1,.n 2 [(3089,1,.s)])]),
  (211,.n 2 [(5059,1,.s),(1087,1,.s),(443,1,.s)]),
  (162,.n 2 [(68219,1,.n 2 [(1483,1,.s)]),(11821,1,.n 2 [(197,1,.s)])]),
  (102,.n 2 [(76295477,1,.n 2 [(405827,1,.n 2 [(6997,1,.s)])])]),
  (67,.n 2 [(9731308369,1,.n 2 [(11925623,1,.n 2 [(409,1,.s),(239,1,.s)])])]),
  (155,.n 2 [(79621,1,.n 2 [(1327,1,.s)]),(3613,1,.s)]),
  (226,.n 2 [(88537123,1,.n 2 [(7057,1,.s),(41,1,.s)])]),
  (43,.n 2 [(618544529,1,.n 2 [(7433,1,.s),(743,1,.s)])]),
  (89,.n 2 [(923567,1,.n 2 [(1609,1,.s)]),(7643,1,.s)]),
  (164,.n 2 [(821467,1,.n 2 [(971,1,.s)]),(331,1,.s)]),
  (201,.n 2 [(731780563,1,.n 2 [(197033,1,.n 2 [(2239,1,.s)])])]),
  (178,.n 2 [(1983985609,1,.n 2 [(4519,1,.s),(1663,1,.s)])]),
  (37,.n 2 [(5431,1,.s),(2833,1,.s),(211,1,.s)]),
  (202,.n 2 [(52631989,1,.n 2 [(9473,1,.s)])]),
  (233,.n 2 [(12792049,1,.n 2 [(11587,1,.n 2 [(1931,1,.s)])])]),
  (123,.n 2 [(26934949,1,.n 2 [(15919,1,.n 2 [(379,1,.s)])]),(2693,1,.s)]),
  (166,.n 2 [(225549143,1,.n 2 [(1239281,1,.n 2 [(2213,1,.s)])])]),
  (186,.n 2 [(1132917037843,1,.n 2 [(13669,1,.n 3 [(67,1,.s),(17,1,.s)]),(9203,1,.s)])]),
  (239,.n 2 [(82516771889,1,.n 2 [(8627,1,.s),(151,1,.s)])]),
  (221,.n 2 [(408049,1,.n 2 [(8501,1,.s)]),(4951,1,.s)]),
  (172,.n 2 [(11147483,1,.n 2 [(8233,1,.s)]),(79,1,.s)]),
  (233,.n 29 [(2207,1,.s),(463,1,.s),(2,7,.s)]),
  (114,.n 2 [(132927593,1,.n 2 [(7,3,.s),(251,1,.s)])]),
  (239,.n 2 [(12955931,1,.n 2 [(99661,1,.n 2 [(151,1,.s),(11,1,.s)])])]),
  (195,.n 2 [(15634667,1,.n 2 [(128153,1,.n 2 [(193,1,.s),(83,1,.s)])])]),
  (169,.n 2 [(22157,1,.n 2 [(191,1,.s)]),(2957,1,.s)]),
  (162,.n 2 [(69663877,1,.n 2 [(6317,1,.s),(919,1,.s)])]),
  (212,.n 2 [(118612657,1,.n 2 [(607,1,.s),(59,1,.s)])]),
  (89,.n 2 [(88843,1,.n 2 [(67,1,.s),(17,1,.s)]),(5081,1,.s)]),
  (220,.n 2 [(18795477979,1,.n 2 [(54547,1,.n 2 [(9091,1,.s)]),(709,1,.s)])]),
  (139,.n 2 [(6412993,1,.n 2 [(263,1,.s),(127,1,.s)]),(8539,1,.s)]),
  (138,.n 2 [(37823654111,1,.n 2 [(8821,1,.s),(2293,1,.s)])]),
  (164,.n 2 [(2635691,1,.n 2 [(4973,1,.s)]),(89,1,.s)]),
  (140,.n 2 [(1138986539,1,.n 2 [(7321,1,.s),(727,1,.s)])]),
  (204,.n 2 [(18054331,1,.n 2 [(577,1,.s),(149,1,.s)])]),
  (204,.n 2 [(16889,1,.n 2 [(2111,1,.s)]),(11831,1,.n 2 [(13,2,.s)])]),
  (226,.n 2 [(33203,1,.n 2 [(1277,1,.s)]),(4729,1,.s)]),
  (211,.n 2 [(8343589,1,.n 2 [(2039,1,.s),(31,1,.s)]),(977,1,.s)]),
  (199,.n 2 [(1024551727,1,.n 2 [(218641,1,.n 2 [(911,1,.s)])])]),
  (95,.n 2 [(70451,1,.n 2 [(1409,1,.s)]),(30137,1,.n 2 [(3767,1,.s)])]),
  (177,.n 2 [(336348071,1,.n 2 [(263,1,.s),(127,1,.s)])]),
  (173,.n 2 [(533387791,1,.n 2 [(709,1,.s),(643,1,.s)])]),
  (37,.n 2 [(631227713,1,.n 2 [(4409,1,.s),(2237,1,.s)])]),
  (169,.n 2 [(6373,1,.s),(2203,1,.s),(1367,1,.s)]),
  (107,.n 2 [(2358943289,1,.n 2 [(21139,1,.n 2 [(271,1,.s)]),(37,1,.s)])]),
  (203,.n 2 [(18748537943,1,.n 2 [(501271,1,.n 2 [(7,2,.s),(31,1,.s)])])]),
  (36,.n 2 [(5355101,1,.n 2 [(53551,1,.n 2 [(5,2,.s),(17,1,.s)])]),(601,1,.s)]),
  (56,.n 2 [(475978277,1,.n 2 [(4103261,1,.n 2 [(79,1,.s),(53,1,.s)])])]),
  (235,.n 2 [(17176127,1,.n 2 [(780733,1,.n 2 [(7229,1,.s)])])]),
  (202,.n 2 [(319763039,1,.n 2 [(15527,1,.n 2 [(1109,1,.s)]),(1471,1,.s)])]),
  (220,.n 2 [(35848122281,1,.n 2 [(896203057,1,.n 2 [(619,1,.s),(139,1,.s)])])]),
  (204,.n 2 [(22271,1,.n 2 [(131,1,.s),(17,1,.s)]),(2267,1,.s)]),
  (161,.n 2 [(547341149,1,.n 2 [(3698251,1,.n 2 [(4931,1,.s)])])]),
  (181,.n 2 [(3757099193,1,.n 2 [(115079,1,.n 2 [(353,1,.s)])])]),
  (161,.n 2 [(13727981567,1,.n 2 [(3347,1,.s),(2161,1,.s)])]),
  (104,.n 2 [(863377,1,.n 2 [(17987,1,.n 2 [(23,2,.s)])]),(761,1,.s)]),
  (208,.n 2 [(32138839,1,.n 2 [(1785491,1,.n 3 [(1109,1,.s),(23,1,.s)])])]),
  (155,.n 2 [(70133137,1,.n 2 [(50383,1,.n 2 [(311,1,.s)])])]),
  (1,.n 2 [(290447,1,.n 2 [(11171,1,.n 2 [(1117,1,.s)])]),(3571,1,.s)]),
  (156,.n 2 [(333573797,1,.n 2 [(673,1,.s),(197,1,.s)])]),
  (190,.n 2 [(383860723,1,.n 2 [(439,1,.s),(191,1,.s)])]),
  (138,.n 2 [(25391904829,1,.n 2 [(1321669,1,.n 2 [(36713,1,.n 2 [(353,1,.s)])])])]),
  (146,.n 2 [(21773,1,.n 2 [(5443,1,.s)]),(19543,1,.n 2 [(3257,1,.s)])]),
  (43,.n 2 [(1931497,1,.n 2 [(11497,1,.n 2 [(479,1,.s)])]),(4229,1,.s)]),
  (127,.n 2 [(294069761,1,.n 3 [(2,9,.s),(367,1,.s)])]),
  (72,.n 2 [(3457,1,.s),(953,1,.s),(829,1,.s)]),
  (178,.n 2 [(146959133,1,.n 2 [(8663,1,.s),(4241,1,.s)])]),
  (206,.n 2 [(61637,1,.n 2 [(811,1,.s)]),(1723,1,.s)])
]

private def chunk7 : List (ℕ × PockCert) := [
  (24,.n 2 [(5391920167,1,.n 2 [(36343,1,.n 2 [(673,1,.s)]),(313,1,.s)])]),
  (159,.n 2 [(31123,1,.n 2 [(19,1,.s),(13,1,.s)]),(379,1,.s),(353,1,.s)]),
  (157,.n 2 [(2939267,1,.n 3 [(271,1,.s),(29,1,.s)]),(139,1,.s)]),
  (209,.n 2 [(130343,1,.n 2 [(65171,1,.n 2 [(7,3,.s)])]),(1223,1,.s)]),
  (215,.n 2 [(474851726197,1,.n 2 [(2113,1,.s),(1543,1,.s)])]),
  (168,.n 2 [(15056281,1,.n 2 [(1549,1,.s),(3,5,.s)]),(1201,1,.s)]),
  (161,.n 2 [(96079,1,.n 2 [(239,1,.s),(67,1,.s)]),(1201,1,.s)]),
  (54,.n 2 [(28062369197,1,.n 2 [(54493,1,.n 2 [(239,1,.s)]),(4153,1,.s)])]),
  (3,.n 2 [(4237752713,1,.n 2 [(93739,1,.n 2 [(919,1,.s)])])]),
  (160,.n 2 [(642151,1,.n 2 [(1427,1,.s)]),(35897,1,.n 2 [(641,1,.s)])]),
  (90,.n 2 [(10663,1,.n 2 [(1777,1,.s)]),(4751,1,.s),(4451,1,.s)]),
  (192,.n 2 [(253100927,1,.n 2 [(314021,1,.n 2 [(2243,1,.s)])])]),
  (150,.n 2 [(171105577,1,.n 2 [(769,1,.s),(127,1,.s)])]),
  (219,.n 2 [(22907,1,.n 2 [(881,1,.s)]),(4591,1,.s)]),
  (115,.n 2 [(271295839,1,.n 2 [(456727,1,.n 2 [(467,1,.s),(163,1,.s)])])]),
  (159,.n 2 [(114781,1,.n 2 [(1913,1,.s)]),(15149,1,.n 2 [(541,1,.s)])]),
  (226,.n 2 [(24810589,1,.n 2 [(62653,1,.n 2 [(227,1,.s),(23,1,.s)])])]),
  (233,.n 2 [(94993,1,.n 2 [(1979,1,.s)]),(2417,1,.s)]),
  (178,.n 2 [(70452717587701,1,.n 2 [(4457,1,.s),(4111,1,.s)])]),
  (172,.n 2 [(103781863,1,.n 2 [(3049,1,.s),(61,1,.s)])]),
  (161,.n 2 [(57766631501,1,.n 2 [(48523,1,.n 2 [(8087,1,.s)]),(2381,1,.s)])]),
  (113,.n 2 [(245671,1,.n 2 [(431,1,.s),(19,1,.s)]),(8699,1,.s)]),
  (201,.n 2 [(1613,1,.s),(383,1,.s),(193,1,.s)]),
  (201,.n 2 [(640810459,1,.n 2 [(352481,1,.n 2 [(2203,1,.s)])])]),
  (67,.n 2 [(20445204841,1,.n 2 [(2503,1,.s),(1583,1,.s)])]),
  (173,.n 2 [(2140153709,1,.n 2 [(54713,1,.n 2 [(977,1,.s)])])]),
  (132,.n 2 [(130198372099,1,.n 2 [(2483659,1,.n 2 [(4451,1,.s)])])]),
  (186,.n 2 [(20211571631,1,.n 2 [(4001,1,.s),(1499,1,.s)])]),
  (159,.n 2 [(283334501,1,.n 2 [(2371,1,.s),(239,1,.s)])]),
  (214,.n 2 [(119115816280753,1,.n 2 [(5958217,1,.n 2 [(7523,1,.s)]),(416497,1,.n 2 [(8677,1,.s)])])]),
  (183,.n 2 [(8689,1,.s),(2221,1,.s),(661,1,.s)]),
  (166,.n 2 [(73602021433,1,.n 2 [(1451,1,.s),(233,1,.s)])]),
  (195,.n 2 [(90019859,1,.n 2 [(1723,1,.s),(173,1,.s)])]),
  (105,.n 2 [(374203877,1,.n 2 [(93550969,1,.n 2 [(443,1,.s),(419,1,.s)])])]),
  (218,.n 2 [(111103,1,.n 2 [(18517,1,.n 2 [(1543,1,.s)])]),(10861,1,.n 2 [(181,1,.s)])]),
  (22,.n 2 [(11989185863,1,.n 2 [(5477,1,.s),(193,1,.s)])]),
  (199,.n 2 [(17042349893,1,.n 2 [(3253,1,.s),(281,1,.s)])]),
  (169,.n 2 [(135720779,1,.n 2 [(133321,1,.n 2 [(101,1,.s),(11,1,.s)])])]),
  (144,.n 2 [(8108235953,1,.n 2 [(9533,1,.s),(59,1,.s)])]),
  (237,.n 2 [(21611,1,.n 2 [(2161,1,.s)]),(19381,1,.n 2 [(19,1,.s),(17,1,.s)])]),
  (93,.n 2 [(2291697913,1,.n 2 [(7283,1,.s),(1873,1,.s)])]),
  (127,.n 2 [(536024011,1,.n 2 [(1427,1,.s),(659,1,.s)])]),
  (214,.n 2 [(1172204171,1,.n 2 [(1601,1,.s),(347,1,.s)])]),
  (123,.n 2 [(387892013083,1,.n 2 [(13846363,1,.n 2 [(643,1,.s),(97,1,.s)])])]),
  (215,.n 2 [(1010697503,1,.n 2 [(13841,1,.n 2 [(173,1,.s)]),(1259,1,.s)])]),
  (199,.n 2 [(59620567,1,.n 2 [(359,1,.s),(311,1,.s)]),(2521,1,.s)]),
  (201,.n 2 [(51496213543,1,.n 2 [(15559,1,.n 2 [(2593,1,.s)]),(9043,1,.s)])]),
  (238,.n 2 [(106187,1,.n 2 [(53093,1,.n 2 [(1021,1,.s)])]),(6793,1,.s)]),
  (220,.n 2 [(883433,1,.n 2 [(10039,1,.n 2 [(239,1,.s)])]),(17257,1,.n 2 [(719,1,.s)])]),
  (199,.n 2 [(166757463619,1,.n 2 [(444893,1,.n 2 [(15889,1,.n 2 [(331,1,.s)])])])]),
  (156,.n 2 [(210614647,1,.n 2 [(110039,1,.n 2 [(1487,1,.s)])])]),
  (233,.n 2 [(303333868381,1,.n 2 [(3389,1,.s),(821,1,.s)])]),
  (89,.n 2 [(1000562191,1,.n 2 [(77383,1,.n 2 [(1433,1,.s)])])]),
  (95,.n 2 [(27893,1,.n 2 [(367,1,.s)]),(24029,1,.n 2 [(6007,1,.s)])]),
  (237,.n 2 [(65797519,1,.n 2 [(5519,1,.s),(1987,1,.s)])]),
  (177,.n 2 [(15359,1,.n 2 [(1097,1,.s)]),(4243,1,.s),(3571,1,.s)]),
  (209,.n 2 [(5399,1,.s),(3181,1,.s),(2411,1,.s)]),
  (233,.n 2 [(3060241,1,.n 2 [(311,1,.s),(41,1,.s)]),(809,1,.s)]),
  (172,.n 2 [(3652735312931,1,.n 2 [(59369,1,.n 2 [(181,1,.s),(41,1,.s)]),(983,1,.s)])]),
  (234,.n 2 [(879489053,1,.n 2 [(16913251,1,.n 2 [(7517,1,.s)])])]),
  (102,.n 2 [(14674016183,1,.n 2 [(7907,1,.s),(653,1,.s)])]),
  (143,.n 2 [(182921,1,.n 2 [(269,1,.s),(17,1,.s)]),(2213,1,.s)]),
  (174,.n 2 [(1389814513,1,.n 2 [(146977,1,.n 2 [(1531,1,.s)])])]),
  (173,.n 2 [(1628701,1,.n 2 [(89,1,.s),(61,1,.s)]),(4813,1,.s)]),
  (99,.n 2 [(5185525808341,1,.n 2 [(1066980619,1,.n 2 [(145643,1,.n 2 [(103,1,.s),(101,1,.s)])])])]),
  (181,.n 2 [(3170304883,1,.n 2 [(307,1,.s),(271,1,.s)])]),
  (121,.n 2 [(645876097,1,.n 2 [(3109,1,.s),(541,1,.s)])]),
  (233,.n 2 [(3875415697,1,.n 2 [(2269,1,.s),(409,1,.s)])]),
  (115,.n 2 [(490855913,1,.n 2 [(2579,1,.s),(643,1,.s)])]),
  (214,.n 2 [(1375610569,1,.n 2 [(19609,1,.n 2 [(43,1,.s),(19,1,.s)]),(79,1,.s)])]),
  (107,.n 2 [(1682521,1,.n 2 [(2003,1,.s)]),(162677,1,.n 2 [(607,1,.s)])]),
  (221,.n 2 [(91304201,1,.n 2 [(35117,1,.n 2 [(8779,1,.s)])])]),
  (233,.n 2 [(482743,1,.n 2 [(2063,1,.s)]),(11447,1,.n 3 [(97,1,.s),(59,1,.s)])]),
  (132,.n 2 [(97153940473,1,.n 2 [(345311,1,.n 2 [(4933,1,.s)])])]),
  (77,.n 2 [(13951411,1,.n 2 [(631,1,.s),(67,1,.s)]),(7193,1,.s)]),
  (195,.n 2 [(8446073,1,.n 2 [(9343,1,.s)]),(3049,1,.s)]),
  (148,.n 2 [(19257274601,1,.n 2 [(613289,1,.n 2 [(5897,1,.s)])])]),
  (144,.n 2 [(75790658857,1,.n 2 [(2095517,1,.n 2 [(3137,1,.s)])])]),
  (72,.n 2 [(2001480751,1,.n 2 [(3989,1,.s),(223,1,.s)])]),
  (118,.n 2 [(2331854617,1,.n 2 [(22717,1,.n 2 [(631,1,.s)]),(47,1,.s)])]),
  (216,.n 2 [(7177075867397,1,.n 2 [(6967,1,.s),(2423,1,.s)])]),
  (172,.n 2 [(1575281,1,.n 2 [(97,1,.s),(29,1,.s)]),(439,1,.s)]),
  (221,.n 2 [(475219,1,.n 2 [(1553,1,.s)]),(6091,1,.s)]),
  (182,.n 2 [(168270211,1,.n 2 [(69247,1,.n 2 [(3847,1,.s)])]),(757,1,.s)]),
  (202,.n 2 [(373277563,1,.n 2 [(86287,1,.n 2 [(197,1,.s),(73,1,.s)])])]),
  (188,.n 2 [(204904901,1,.n 2 [(3167,1,.s),(647,1,.s)])]),
  (209,.n 2 [(6322350739,1,.n 2 [(1579,1,.s),(103,1,.s)])]),
  (85,.n 2 [(12845965677301,1,.n 2 [(3313,1,.s),(1117,1,.s)])]),
  (188,.n 2 [(71471,1,.n 2 [(1021,1,.s)]),(1021,1,.s),(89,1,.s)]),
  (150,.n 2 [(74329588159,1,.n 2 [(161459,1,.n 2 [(179,1,.s),(41,1,.s)]),(113,1,.s)])]),
  (185,.n 2 [(16111,1,.n 2 [(179,1,.s)]),(977,1,.s),(157,1,.s)]),
  (77,.n 2 [(58118862797,1,.n 2 [(8123,1,.s),(3643,1,.s)])]),
  (238,.n 2 [(11873648509141,1,.n 2 [(131316617,1,.n 2 [(977,1,.s),(317,1,.s)])])]),
  (166,.n 2 [(28626343813,1,.n 3 [(1973,1,.s),(3,5,.s)])]),
  (233,.n 2 [(2996088989,1,.n 2 [(258551,1,.n 2 [(5171,1,.s)])])]),
  (214,.n 2 [(1363673891,1,.n 2 [(377749,1,.n 2 [(1499,1,.s)])])]),
  (107,.n 2 [(72367730711,1,.n 2 [(273323,1,.n 2 [(2789,1,.s)])])]),
  (202,.n 2 [(2408880259,1,.n 2 [(77761,1,.n 11 [(3,5,.s),(2,6,.s)])])]),
  (201,.n 2 [(2092027673,1,.n 2 [(105829,1,.n 2 [(8819,1,.s)])])]),
  (87,.n 2 [(1314393559,1,.n 2 [(9524591,1,.n 3 [(313,1,.s),(179,1,.s)])])])
]

private def chunk8 : List (ℕ × PockCert) := [
  (161,.n 2 [(12971343763121,1,.n 2 [(19113733,1,.n 2 [(173,1,.s),(3,4,.s)])])]),
  (188,.n 2 [(518509,1,.n 2 [(4801,1,.s)]),(58271,1,.n 2 [(5827,1,.s)])]),
  (192,.n 2 [(33329,1,.n 2 [(2083,1,.s)]),(13093,1,.n 2 [(1091,1,.s)])]),
  (24,.n 2 [(312248821,1,.n 2 [(4127,1,.s),(97,1,.s)]),(70241,1,.n 2 [(439,1,.s)])]),
  (33,.n 2 [(6367,1,.s),(2477,1,.s),(2207,1,.s)]),
  (25,.n 2 [(64087059713,1,.n 2 [(14087,1,.n 2 [(7043,1,.s)]),(1367,1,.s)])]),
  (159,.n 2 [(1128583,1,.n 2 [(13,2,.s),(53,1,.s)]),(54559,1,.n 2 [(433,1,.s)])]),
  (143,.n 2 [(2526617,1,.n 2 [(101,1,.s),(59,1,.s)]),(23189,1,.n 2 [(31,1,.s),(17,1,.s)])]),
  (89,.n 2 [(41983,1,.n 2 [(6997,1,.s)]),(35153,1,.n 2 [(13,3,.s)])]),
  (71,.n 2 [(10203377669,1,.n 2 [(1013,1,.s),(269,1,.s)])]),
  (223,.n 2 [(410543753,1,.n 2 [(51317969,1,.n 2 [(631,1,.s),(23,1,.s)])])]),
  (186,.n 2 [(4081397,1,.n 2 [(109,1,.s),(37,1,.s)]),(7207,1,.s)]),
  (119,.n 2 [(1138388483,1,.n 2 [(1056019,1,.n 2 [(2411,1,.s)])])]),
  (226,.n 2 [(223306019,1,.n 2 [(44501,1,.n 2 [(5,3,.s),(89,1,.s)])])]),
  (194,.n 2 [(281369191,1,.n 2 [(47609,1,.n 2 [(541,1,.s)])])]),
  (222,.n 2 [(3117031,1,.n 2 [(14843,1,.n 2 [(181,1,.s)])]),(1503941,1,.n 2 [(2593,1,.s)])]),
  (167,.n 2 [(2669974850629,1,.n 2 [(41039,1,.n 2 [(17,2,.s)]),(601,1,.s)])]),
  (202,.n 2 [(1002887,1,.n 2 [(47,2,.s)]),(2887,1,.s)]),
  (145,.n 2 [(1611761921299,1,.n 2 [(68931739,1,.n 2 [(2143,1,.s),(1787,1,.s)])])]),
  (152,.n 2 [(58684638029,1,.n 2 [(296969,1,.n 2 [(5303,1,.s)])])]),
  (208,.n 2 [(1100774041,1,.n 2 [(593,1,.s),(499,1,.s)])]),
  (199,.n 2 [(1862380423,1,.n 2 [(399481,1,.n 2 [(3329,1,.s)])])]),
  (139,.n 2 [(3718674317,1,.n 2 [(10957,1,.n 2 [(83,1,.s),(11,1,.s)]),(31,1,.s)])]),
  (203,.n 2 [(126422957556083,1,.n 2 [(10536899,1,.n 2 [(1459,1,.s),(157,1,.s)]),(1153,1,.s)])]),
  (190,.n 2 [(20929591,1,.n 3 [(3,8,.s)]),(1315081,1,.n 2 [(281,1,.s),(13,1,.s)])]),
  (114,.n 2 [(1997150119,1,.n 2 [(14503,1,.n 2 [(2417,1,.s)]),(389,1,.s)])]),
  (17,.n 2 [(655725946801,1,.n 2 [(1362689,1,.n 2 [(5323,1,.s)])])]),
  (134,.n 2 [(31226023,1,.n 2 [(28439,1,.n 2 [(241,1,.s)])]),(2161,1,.s)]),
  (114,.n 2 [(1923934879,1,.n 2 [(3685699,1,.n 2 [(2467,1,.s)])])]),
  (216,.n 2 [(872676899332643,1,.n 2 [(30935627,1,.n 2 [(3907,1,.s),(107,1,.s)])])]),
  (237,.n 2 [(579535261,1,.n 2 [(144163,1,.n 2 [(8009,1,.s)])])]),
  (185,.n 2 [(16889,1,.n 2 [(2111,1,.s)]),(4451,1,.s),(509,1,.s)]),
  (181,.n 2 [(5821037,1,.n 2 [(13,2,.s),(109,1,.s)]),(26699,1,.n 2 [(1907,1,.s)])]),
  (114,.n 2 [(1505682713,1,.n 2 [(214607,1,.n 2 [(15329,1,.n 2 [(479,1,.s)])])])]),
  (238,.n 2 [(22758186589,1,.n 2 [(51257177,1,.n 2 [(376891,1,.n 2 [(739,1,.s)])])])]),
  (144,.n 2 [(2348546429,1,.n 2 [(124367,1,.n 2 [(5653,1,.s)])])]),
  (202,.n 2 [(134267869,1,.n 5 [(1117,1,.s),(3,4,.s)]),(185819,1,.n 2 [(1753,1,.s)])]),
  (238,.n 2 [(97073828939,1,.n 2 [(5009,1,.s),(4643,1,.s)])]),
  (148,.n 2 [(1874248951,1,.n 2 [(3413,1,.s),(523,1,.s)])]),
  (95,.n 2 [(1024834503701,1,.n 2 [(2767579,1,.n 2 [(2207,1,.s)])])]),
  (123,.n 2 [(388301,1,.n 3 [(353,1,.s),(5,2,.s)]),(58771,1,.n 2 [(653,1,.s)])]),
  (134,.n 2 [(81101,1,.n 2 [(811,1,.s)]),(43777,1,.n 5 [(2,8,.s)])]),
  (95,.n 2 [(119999002891,1,.n 2 [(5805467,1,.n 2 [(170749,1,.n 2 [(3,4,.s),(31,1,.s)])])])]),
  (127,.n 2 [(7261465873,1,.n 2 [(235273,1,.n 2 [(9803,1,.s)])])]),
  (88,.n 2 [(4457,1,.s),(1801,1,.s),(1399,1,.s)]),
  (111,.n 2 [(1927675817,1,.n 2 [(5843,1,.s),(163,1,.s)])]),
  (121,.n 2 [(584792374369749967,1,.n 2 [(27925951253,1,.n 2 [(4427069,1,.n 2 [(1106767,1,.n 2 [(61487,1,.n 2 [(433,1,.s)])])])])])]),
  (173,.n 2 [(2202181081,1,.n 2 [(1668319,1,.n 2 [(2753,1,.s)])])]),
  (183,.n 2 [(15951836993,1,.n 2 [(13,3,.s),(853,1,.s)])]),
  (138,.n 2 [(30928026427,1,.n 2 [(33503,1,.n 2 [(2393,1,.s)]),(197,1,.s)])]),
  (144,.n 2 [(23957565761,1,.n 2 [(11863,1,.n 2 [(659,1,.s)]),(6311,1,.s)])]),
  (169,.n 2 [(2809211423,1,.n 2 [(5743,1,.s),(1867,1,.s)])]),
  (161,.n 2 [(5393522621,1,.n 2 [(207923,1,.n 2 [(727,1,.s)])])]),
  (92,.n 2 [(34331340359,1,.n 2 [(434717,1,.n 2 [(569,1,.s),(191,1,.s)])])]),
  (38,.n 2 [(3636053,1,.n 2 [(71,1,.s),(59,1,.s)]),(4603,1,.s)]),
  (155,.n 2 [(396199,1,.n 3 [(29,1,.s),(3,3,.s)]),(82189,1,.n 2 [(761,1,.s)])]),
  (181,.n 2 [(384067657,1,.n 2 [(373,1,.s),(227,1,.s)]),(2179,1,.s)]),
  (148,.n 2 [(2338086089,1,.n 2 [(277,2,.s)])]),
  (177,.n 2 [(872492851,1,.n 2 [(646291,1,.n 2 [(167,1,.s),(43,1,.s)])])]),
  (156,.n 2 [(254442401,1,.n 2 [(353,1,.s),(53,1,.s)]),(101279,1,.n 2 [(641,1,.s)])]),
  (238,.n 2 [(2592149771,1,.n 2 [(787,1,.s),(223,1,.s)])]),
  (238,.n 2 [(909203,1,.n 2 [(643,1,.s),(101,1,.s)]),(653,1,.s)]),
  (209,.n 2 [(35614499,1,.n 2 [(1997,1,.s),(241,1,.s)]),(588773,1,.n 2 [(127,1,.s),(61,1,.s)])]),
  (203,.n 2 [(2820313,1,.n 2 [(1187,1,.s),(3,3,.s)]),(3631,1,.s)]),
  (203,.n 2 [(2606588107,1,.n 2 [(1036829,1,.n 2 [(157,1,.s),(127,1,.s)])])]),
  (168,.n 2 [(1457924941457,1,.n 2 [(12604829,1,.n 2 [(7211,1,.s)])])]),
  (17,.n 2 [(1224534638993,1,.n 2 [(13999,1,.n 2 [(2333,1,.s)]),(443,1,.s)])]),
  (214,.n 2 [(54455146894801,1,.n 2 [(1318897,1,.n 2 [(71,1,.s),(43,1,.s)]),(3823,1,.s)])]),
  (220,.n 2 [(140221,1,.n 2 [(41,1,.s),(19,1,.s)]),(20731,1,.n 2 [(691,1,.s)])]),
  (204,.n 2 [(261674991101,1,.n 2 [(2317759,1,.n 2 [(8219,1,.s)])])]),
  (36,.n 2 [(24921623,1,.n 2 [(3037,1,.s),(373,1,.s)]),(3677,1,.s)]),
  (118,.n 2 [(1051460941,1,.n 2 [(3209,1,.s),(127,1,.s)]),(6037,1,.s)]),
  (221,.n 2 [(3684754477,1,.n 2 [(874823,1,.n 2 [(33647,1,.n 2 [(16823,1,.n 2 [(647,1,.s)])])])])]),
  (63,.n 2 [(1967050860433,1,.n 2 [(5854318037,1,.n 2 [(198937,1,.n 2 [(307,1,.s),(3,4,.s)])])])]),
  (235,.n 2 [(21686979765916273,1,.n 2 [(652310933,1,.n 2 [(419,1,.s),(13,2,.s)])])]),
  (146,.n 2 [(7836649,1,.n 2 [(941,1,.s),(347,1,.s)]),(154061,1,.n 2 [(7703,1,.s)])]),
  (18,.n 2 [(1243123220489,1,.n 2 [(17117,1,.n 2 [(389,1,.s)]),(3019,1,.s)])]),
  (29,.n 2 [(42158538647143,1,.n 2 [(7026423107857,1,.n 2 [(492757,1,.n 2 [(3733,1,.s)]),(709,1,.s)])])]),
  (155,.n 2 [(288494866147,1,.n 2 [(1489867,1,.n 2 [(1867,1,.s)])])]),
  (145,.n 2 [(136943,1,.n 2 [(229,1,.s),(23,1,.s)]),(3637,1,.s),(257,1,.s)]),
  (60,.n 2 [(12890291,1,.n 2 [(1721,1,.s),(107,1,.s)]),(125959,1,.n 2 [(2999,1,.s)])]),
  (121,.n 2 [(3662119,1,.n 2 [(929,1,.s),(73,1,.s)]),(983,1,.s)]),
  (204,.n 2 [(2099031079,1,.n 2 [(1297,1,.s),(131,1,.s)])]),
  (201,.n 2 [(2452021903,1,.n 2 [(4127983,1,.n 2 [(1949,1,.s),(353,1,.s)])])]),
  (189,.n 2 [(2953891,1,.n 2 [(1427,1,.s),(23,1,.s)]),(6217,1,.s)]),
  (107,.n 2 [(17284040927,1,.n 2 [(8642020463,1,.n 2 [(9257,1,.s),(769,1,.s)])])]),
  (7,.n 2 [(13418052161321,1,.n 2 [(2524297,1,.n 2 [(269,1,.s),(23,1,.s)]),(7817,1,.s)])]),
  (234,.n 2 [(5065537,1,.n 2 [(3769,1,.s)]),(14813,1,.n 2 [(23,2,.s)])]),
  (77,.n 2 [(2056111609,1,.n 2 [(4549,1,.s),(509,1,.s)]),(2311,1,.s)]),
  (226,.n 2 [(766306243,1,.n 2 [(3274813,1,.n 2 [(5351,1,.s)])])]),
  (121,.n 2 [(29294602373,1,.n 2 [(928337,1,.n 2 [(3413,1,.s)])])]),
  (4,.n 2 [(3144761,1,.n 2 [(2711,1,.s)]),(433963,1,.n 2 [(24109,1,.n 2 [(7,2,.s),(41,1,.s)])])]),
  (199,.n 2 [(10814130227,1,.n 2 [(5407065113,1,.n 2 [(201937,1,.n 2 [(601,1,.s)])])])]),
  (173,.n 2 [(1630984384613,1,.n 2 [(4745593,1,.n 2 [(3469,1,.s)])])]),
  (192,.n 2 [(52988227,1,.n 2 [(464809,1,.n 2 [(181,1,.s),(107,1,.s)])]),(4139,1,.s)]),
  (90,.n 2 [(1260031,1,.n 2 [(433,1,.s),(97,1,.s)]),(238681,1,.n 2 [(3,3,.s),(17,1,.s),(13,1,.s)])]),
  (238,.n 2 [(1014072019,1,.n 2 [(295993,1,.n 2 [(4111,1,.s)])])]),
  (226,.n 2 [(7547,1,.s),(3719,1,.s),(2131,1,.s)]),
  (123,.n 2 [(116604649121,1,.n 2 [(1393459,1,.n 2 [(491,1,.s),(43,1,.s)])])]),
  (83,.n 2 [(12102762465701,1,.n 2 [(44711,1,.n 2 [(263,1,.s)]),(4373,1,.s)])])
]

private def chunk9 : List (ℕ × PockCert) := [
  (114,.n 2 [(2087895980453,1,.n 2 [(3121,1,.s),(997,1,.s)])]),
  (233,.n 2 [(41603,1,.n 2 [(61,1,.s),(31,1,.s)]),(3049,1,.s),(197,1,.s)]),
  (162,.n 2 [(120314879,1,.n 2 [(3166181,1,.n 2 [(6883,1,.s)])]),(861317,1,.n 2 [(215329,1,.n 2 [(2243,1,.s)])])]),
  (235,.n 2 [(931153,1,.n 2 [(1021,1,.s)]),(67961,1,.n 2 [(1699,1,.s)])]),
  (172,.n 2 [(173088518773,1,.n 2 [(42451,1,.n 2 [(283,1,.s)]),(443,1,.s)])]),
  (140,.n 2 [(12459760081,1,.n 2 [(51915667,1,.n 2 [(5659,1,.s),(139,1,.s)])])]),
  (155,.n 2 [(252472605823,1,.n 2 [(22659541,1,.n 2 [(173,1,.s),(59,1,.s)])])]),
  (37,.n 2 [(67647245947,1,.n 2 [(140533,1,.n 2 [(239,1,.s),(7,2,.s)]),(157,1,.s)])]),
  (85,.n 2 [(60887974793,1,.n 2 [(591421,1,.n 2 [(9857,1,.s)])])]),
  (221,.n 2 [(143677,1,.n 2 [(307,1,.s),(13,1,.s)]),(112249,1,.n 2 [(1559,1,.s)])]),
  (148,.n 2 [(105028381301,1,.n 2 [(5059,1,.s),(181,1,.s)])]),
  (186,.n 2 [(112397,1,.n 2 [(28099,1,.n 2 [(223,1,.s)])]),(107981,1,.n 2 [(5399,1,.s)])]),
  (6,.n 2 [(765649452473,1,.n 2 [(2396789,1,.n 2 [(997,1,.s),(601,1,.s)])])]),
  (225,.n 2 [(157351,1,.n 2 [(1049,1,.s)]),(97367,1,.n 2 [(547,1,.s)])]),
  (212,.n 2 [(14236803283,1,.n 2 [(21557,1,.n 2 [(317,1,.s)]),(8467,1,.s)])]),
  (159,.n 2 [(9874011079,1,.n 2 [(2314583,1,.n 2 [(751,1,.s),(67,1,.s)])])]),
  (194,.n 2 [(247298635361,1,.n 2 [(220802353,1,.n 2 [(33577,1,.n 2 [(1399,1,.s)])])])]),
  (39,.n 2 [(1502887,1,.n 2 [(3253,1,.s)]),(51539,1,.n 2 [(353,1,.s)])]),
  (185,.n 2 [(60606043,1,.n 2 [(7,5,.s)]),(54347,1,.n 2 [(937,1,.s)])]),
  (73,.n 2 [(331117322293,1,.n 2 [(1435571,1,.n 2 [(1613,1,.s)])])]),
  (225,.n 2 [(8821,1,.s),(1033,1,.s),(19,2,.s)]),
  (56,.n 2 [(7244273,1,.n 2 [(911,1,.s),(71,1,.s)]),(4513,1,.s)]),
  (225,.n 2 [(262187,1,.n 2 [(389,1,.s),(337,1,.s)]),(193679,1,.n 2 [(541,1,.s)])]),
  (18,.n 2 [(23669,1,.n 2 [(97,1,.s),(61,1,.s)]),(3881,1,.s),(2767,1,.s)]),
  (225,.n 2 [(160180148729,1,.n 2 [(1069,1,.s),(919,1,.s)])]),
  (63,.n 2 [(2352167225953,1,.n 2 [(29134057,1,.n 2 [(101,2,.s)])])]),
  (235,.n 2 [(30000622129013,1,.n 2 [(356693,1,.n 2 [(12739,1,.n 2 [(193,1,.s)])]),(7459,1,.s)])]),
  (238,.n 2 [(240716487887,1,.n 2 [(572581,1,.n 2 [(3181,1,.s)])])]),
  (194,.n 2 [(60300278147,1,.n 2 [(404423,1,.n 2 [(467,1,.s),(433,1,.s)])])]),
  (61,.n 2 [(438546325601177,1,.n 2 [(98691497,1,.n 2 [(39667,1,.n 2 [(601,1,.s)])])])]),
  (186,.n 2 [(50264662310237,1,.n 2 [(496902431,1,.n 2 [(36191,1,.n 2 [(47,1,.s),(11,1,.s)])])])]),
  (162,.n 2 [(1032875900501,1,.n 2 [(108723779,1,.n 2 [(54361889,1,.n 2 [(241,1,.s),(53,1,.s)])])])]),
  (144,.n 2 [(214664117611,1,.n 2 [(1626613,1,.n 2 [(10427,1,.n 2 [(401,1,.s)])])])]),
  (14,.n 2 [(8635850591891,1,.n 2 [(8384320963,1,.n 2 [(293507,1,.n 2 [(1453,1,.s)])])])]),
  (239,.n 2 [(251943156623,1,.n 2 [(17519,1,.n 2 [(461,1,.s)]),(1123,1,.s)])]),
  (152,.n 2 [(8385989917,1,.n 2 [(3860953,1,.n 2 [(8467,1,.s)])])]),
  (95,.n 2 [(31545997097,1,.n 2 [(28933,1,.n 2 [(2411,1,.s)]),(8017,1,.s)])]),
  (146,.n 2 [(21532081099,1,.n 2 [(326243653,1,.n 2 [(2837,1,.s),(37,2,.s)])])]),
  (234,.n 2 [(6998139821,1,.n 2 [(1020137,1,.n 2 [(577,1,.s),(17,1,.s)])])]),
  (221,.n 2 [(8838940039,1,.n 2 [(6203,1,.s),(163,1,.s)])]),
  (186,.n 2 [(34900876757,1,.n 2 [(3547,1,.s),(241,1,.s)])]),
  (201,.n 2 [(19337874659,1,.n 2 [(3793,1,.s),(1873,1,.s)])]),
  (150,.n 2 [(7769287,1,.n 2 [(313,1,.s),(197,1,.s)]),(251513,1,.n 2 [(211,1,.s),(149,1,.s)])]),
  (190,.n 2 [(84391777,1,.n 2 [(1021,1,.s),(41,1,.s)]),(1078813,1,.n 2 [(1427,1,.s)])]),
  (162,.n 2 [(828833,1,.n 2 [(439,1,.s),(59,1,.s)]),(10789,1,.n 2 [(31,1,.s),(29,1,.s)])]),
  (209,.n 2 [(41201089,1,.n 2 [(214589,1,.n 2 [(4877,1,.s)])]),(2767,1,.s)]),
  (107,.n 2 [(786352608287,1,.n 2 [(1594279,1,.n 2 [(12653,1,.n 2 [(3163,1,.s)])])])]),
  (208,.n 2 [(7044703,1,.n 2 [(4091,1,.s)]),(1076263,1,.n 2 [(709,1,.s),(23,1,.s)])]),
  (232,.n 2 [(2617209191,1,.n 2 [(5449,1,.s),(1117,1,.s)])]),
  (83,.n 2 [(10334183759,1,.n 2 [(5167091879,1,.n 2 [(6852907,1,.n 2 [(1201,1,.s),(317,1,.s)])])]),(61,2,.s)]),
  (161,.n 2 [(220009,1,.n 2 [(103,1,.s),(89,1,.s)]),(6113,1,.s),(1613,1,.s)]),
  (214,.n 2 [(8345203,1,.n 2 [(37591,1,.n 2 [(179,1,.s),(7,1,.s)])]),(10457,1,.n 2 [(1307,1,.s)])]),
  (6,.n 2 [(22579309,1,.n 2 [(1709,1,.s),(367,1,.s)]),(1693103,1,.n 2 [(1009,1,.s),(839,1,.s)])]),
  (146,.n 2 [(44959849369,1,.n 2 [(9949,1,.s),(727,1,.s)])]),
  (31,.n 2 [(56811334673,1,.n 2 [(208865201,1,.n 2 [(5867,1,.s),(89,1,.s)])])]),
  (37,.n 2 [(33574472137621,1,.n 2 [(1063747,1,.n 2 [(19699,1,.n 2 [(67,1,.s),(7,2,.s)])]),(19483,1,.n 2 [(191,1,.s)])])]),
  (237,.n 2 [(79449330868153,1,.n 2 [(464094881,1,.n 2 [(3533,1,.s),(821,1,.s)])])]),
  (215,.n 2 [(3812847708767,1,.n 2 [(22968962101,1,.n 2 [(1297,1,.s),(937,1,.s)])])]),
  (225,.n 2 [(2087066521,1,.n 2 [(25097,1,.n 2 [(3137,1,.s)]),(3,3,.s)])]),
  (221,.n 2 [(1241326390989163,1,.n 2 [(123007,1,.n 2 [(83,1,.s),(19,1,.s)]),(1087,1,.s)])]),
  (232,.n 2 [(275760779071,1,.n 2 [(8111,1,.s),(7039,1,.s)])]),
  (162,.n 2 [(101864637030017,1,.n 2 [(26459,1,.n 2 [(13229,1,.n 2 [(3307,1,.s)])]),(5783,1,.s)])]),
  (145,.n 2 [(13495067753,1,.n 2 [(3917,1,.s),(3391,1,.s)])]),
  (152,.n 2 [(24183417457,1,.n 2 [(299359,1,.n 2 [(16631,1,.n 2 [(1663,1,.s)])])])]),
  (183,.n 2 [(69663865247,1,.n 2 [(26849,1,.n 2 [(839,1,.s)]),(7499,1,.s)])]),
  (225,.n 2 [(132315555937,1,.n 2 [(6301,1,.s),(5087,1,.s)])]),
  (166,.n 2 [(10981443163,1,.n 2 [(22769,1,.n 2 [(1423,1,.s)]),(2593,1,.s)])]),
  (7,.n 2 [(598536920459,1,.n 2 [(10051673,1,.n 2 [(2297,1,.s),(547,1,.s)])])]),
  (92,.n 2 [(7855033,1,.n 2 [(2389,1,.s),(137,1,.s)]),(536213,1,.n 2 [(134053,1,.n 2 [(11171,1,.n 2 [(1117,1,.s)])])])]),
  (35,.n 2 [(25651100093,1,.n 2 [(6412775023,1,.n 2 [(1163,1,.s),(337,1,.s)])]),(50821,1,.n 2 [(11,2,.s),(7,1,.s)])]),
  (215,.n 2 [(729625811,1,.n 2 [(72962581,1,.n 2 [(1216043,1,.n 2 [(16433,1,.n 3 [(79,1,.s),(2,4,.s)])])])]),(2213,1,.s)]),
  (233,.n 2 [(303955257797,1,.n 2 [(1285397,1,.n 2 [(1583,1,.s)])])]),
  (238,.n 2 [(41673770161,1,.n 2 [(258779,1,.n 2 [(269,1,.s),(37,1,.s)])])]),
  (127,.n 2 [(286772553171831889,1,.n 2 [(284496580527611,1,.n 2 [(90887,1,.n 2 [(1567,1,.s)]),(1087,1,.s)])])]),
  (114,.n 2 [(3079987,1,.n 2 [(5641,1,.s)]),(250051,1,.n 2 [(1667,1,.s)])]),
  (216,.n 2 [(36767824501,1,.n 2 [(421,1,.s),(5,3,.s),(79,1,.s)])]),
  (77,.n 2 [(96447971573,1,.n 2 [(367007,1,.n 2 [(183503,1,.n 2 [(439,1,.s)])])])]),
  (204,.n 2 [(4776601,1,.n 5 [(419,1,.s),(5,2,.s)]),(200797,1,.n 2 [(577,1,.s)])]),
  (181,.n 2 [(2191951,1,.n 2 [(4871,1,.s)]),(609779,1,.n 2 [(499,1,.s),(47,1,.s)])]),
  (223,.n 2 [(63217317871,1,.n 2 [(100344949,1,.n 2 [(461,1,.s),(97,1,.s)])])]),
  (145,.n 2 [(2528237417033,1,.n 2 [(2094979,1,.n 2 [(47,1,.s),(23,1,.s),(19,1,.s)])])]),
  (23,.n 2 [(57050164049,1,.n 2 [(12253,1,.n 2 [(1021,1,.s)]),(733,1,.s)])]),
  (104,.n 2 [(1158863,1,.n 2 [(8161,1,.s)]),(865859,1,.n 2 [(2689,1,.s)])]),
  (215,.n 2 [(3060585193,1,.n 2 [(2141,1,.s),(127,1,.s)])]),
  (85,.n 2 [(34725955782569,1,.n 2 [(33135453991,1,.n 2 [(52009,1,.n 3 [(197,1,.s),(11,1,.s)]),(7079,1,.s)])])]),
  (118,.n 2 [(147494085121,1,.n 2 [(11833,1,.n 2 [(29,1,.s),(17,1,.s)]),(541,1,.s)])]),
  (92,.n 2 [(901308919141,1,.n 2 [(22031,1,.n 2 [(2203,1,.s)]),(137,1,.s)])]),
  (164,.n 2 [(10378981799,1,.n 2 [(144349,1,.n 2 [(523,1,.s)])])]),
  (60,.n 2 [(3119750796342709,1,.n 2 [(174903061,1,.n 2 [(100519,1,.n 2 [(1523,1,.s)])])])]),
  (88,.n 2 [(212951372437,1,.n 2 [(277051,1,.n 2 [(1847,1,.s)]),(647,1,.s)])]),
  (159,.n 2 [(1055521853,1,.n 2 [(487,1,.s),(227,1,.s)]),(947,1,.s)]),
  (215,.n 2 [(2001143828932879097,1,.n 2 [(4108595833,1,.n 2 [(1729207,1,.n 2 [(5651,1,.s)])])])]),
  (104,.n 2 [(173922067729,1,.n 2 [(2938667,1,.n 2 [(3347,1,.s)])])]),
  (209,.n 2 [(704461,1,.n 2 [(199,1,.s),(59,1,.s)]),(27509,1,.n 2 [(23,2,.s)])]),
  (196,.n 2 [(162670961,1,.n 2 [(119611,1,.n 2 [(443,1,.s)])]),(67,2,.s)]),
  (186,.n 2 [(85146159167,1,.n 2 [(1182947,1,.n 2 [(7487,1,.s)])])]),
  (119,.n 2 [(39232795391,1,.n 2 [(259459,1,.n 2 [(521,1,.s)])])]),
  (6,.n 2 [(84698451065317,1,.n 2 [(33771312227,1,.n 2 [(977,1,.s),(223,1,.s)])])]),
  (83,.n 2 [(85151988891863,1,.n 2 [(11557099,1,.n 2 [(37,2,.s),(67,1,.s)])])])
]

private def checkChunk (pVal qVal : ℕ) : ℕ → List (ℕ × PockCert) → Bool
  | _, [] => true
  | n, (k, cert) :: rest =>
    Nat.blt 0 k && Nat.blt k n && Nat.blt k 240 && Nat.ble n 1000 &&
    checkCert 8 (lane 242 pVal k + lane 450 qVal (n - k)) cert &&
    checkChunk pVal qVal (n + 1) rest

private lemma checkChunk_sound (pVal qVal : ℕ)
    (hp : Packed 242 240 (fun k => (pSet 240 k).card) pVal)
    (hq : Packed 450 1001 (fun m => (qSet 1000 m).card) qVal) :
    ∀ (start : ℕ) (xs : List (ℕ × PockCert)),
      checkChunk pVal qVal start xs = true →
      ∀ n : ℕ, start ≤ n → n < start + xs.length →
        ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
          (Fintype.card (Nat.Partition k) + (Nat.Partition.distincts m).card).Prime
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | start, (k, cert) :: rest, h, n, h1, h2 => by
    unfold checkChunk at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨hk0, hkn⟩, hk240⟩, hn1000⟩, hcert⟩, hrest⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · refine ⟨k, start - k, hk0, by omega, by omega, ?_⟩
      have hpr := checkCert_sound 8 _ cert hcert
      have h25 : 2 ^ 25 = 33554432 := by decide
      rw [packed_lane 242 240 _ pVal hp k hk240 (by omega) (by omega),
          packed_lane 450 1001 _ qVal hq (start - k) (by omega) (by omega) (by omega),
          pSet_eq_univ 240 k (by omega),
          qSet_eq_distincts 1000 (start - k) (by omega)] at hpr
      exact hpr
    · exact checkChunk_sound pVal qVal hp hq (start + 1) rest hrest n (by omega) (by simp at h2; omega)

private def allChunks : List (ℕ × List (ℕ × PockCert)) := [(2, chunk0), (102, chunk1), (202, chunk2), (302, chunk3), (402, chunk4), (502, chunk5), (602, chunk6), (702, chunk7), (802, chunk8), (902, chunk9)]

private def pValComp : ℕ :=
  runPBlocks (pow2 (242 * 240)) (pow2 242) (pow2 (242 * 24)) 10 0 (pow2 242) 1

private def qValComp : ℕ :=
  runQBlocks (pow2 (450 * 1001)) (pow2 450) (pow2 (450 * 100)) 10 (pow2 450) 1

private def checkAll : Bool :=
  allChunks.all (fun (start, xs) => checkChunk pValComp qValComp start xs)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
private theorem checkAll_ok : checkAll = true := rfl

private lemma packed_init (W N : ℕ) (hW : 1 ≤ W) (hN : 1 ≤ N) (f : ℕ → ℕ)
    (hf : ∀ n, f n = if n = 0 then 1 else 0) :
    Packed W N f 1 := by
  refine ⟨?_, ?_⟩
  · have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [hf 0]
    · intro b _ hb; simp [hf b, hb]
    · intro h0; exact (h0 hmem).elim
  · intro n _
    rw [hf n]
    split_ifs
    · exact Nat.one_lt_pow (by omega) (by decide)
    · exact Nat.pow_pos (by decide)

private lemma mem_allChunks_cover (n : ℕ) (hn1 : 1 < n) (hn2 : n ≤ 1000) :
    ∃ p ∈ allChunks, p.1 ≤ n ∧ n < p.1 + p.2.length := by
  by_cases h0 : n < 102
  · exact ⟨(2, chunk0), by simp [allChunks], by omega, by dsimp only; have : chunk0.length = 100 := rfl; omega⟩
  by_cases h1 : n < 202
  · exact ⟨(102, chunk1), by simp [allChunks], by omega, by dsimp only; have : chunk1.length = 100 := rfl; omega⟩
  by_cases h2 : n < 302
  · exact ⟨(202, chunk2), by simp [allChunks], by omega, by dsimp only; have : chunk2.length = 100 := rfl; omega⟩
  by_cases h3 : n < 402
  · exact ⟨(302, chunk3), by simp [allChunks], by omega, by dsimp only; have : chunk3.length = 100 := rfl; omega⟩
  by_cases h4 : n < 502
  · exact ⟨(402, chunk4), by simp [allChunks], by omega, by dsimp only; have : chunk4.length = 100 := rfl; omega⟩
  by_cases h5 : n < 602
  · exact ⟨(502, chunk5), by simp [allChunks], by omega, by dsimp only; have : chunk5.length = 100 := rfl; omega⟩
  by_cases h6 : n < 702
  · exact ⟨(602, chunk6), by simp [allChunks], by omega, by dsimp only; have : chunk6.length = 100 := rfl; omega⟩
  by_cases h7 : n < 802
  · exact ⟨(702, chunk7), by simp [allChunks], by omega, by dsimp only; have : chunk7.length = 100 := rfl; omega⟩
  by_cases h8 : n < 902
  · exact ⟨(802, chunk8), by simp [allChunks], by omega, by dsimp only; have : chunk8.length = 100 := rfl; omega⟩
  · exact ⟨(902, chunk9), by simp [allChunks], by omega, by dsimp only; have : chunk9.length = 99 := rfl; omega⟩

end OMA_oeis_a232504_R1_H1

theorem OMA.solution : OMA.R_oeis_a232504_R1.H1 := by
  have hok := OMA_oeis_a232504_R1_H1.checkAll_ok
  unfold OMA_oeis_a232504_R1_H1.checkAll at hok
  simp only [List.all_eq_true] at hok
  have hP0 := OMA_oeis_a232504_R1_H1.packed_init 242 240 (by decide) (by decide)
    (fun n => (OMA_oeis_a232504_R1_H1.pSet 0 n).card) OMA_oeis_a232504_R1_H1.pSet_zero
  have hQ0 := OMA_oeis_a232504_R1_H1.packed_init 450 1001 (by decide) (by decide)
    (fun n => (OMA_oeis_a232504_R1_H1.qSet 0 n).card) OMA_oeis_a232504_R1_H1.qSet_zero
  have hP := OMA_oeis_a232504_R1_H1.runPBlocks_sound
    (OMA_oeis_a232504_R1_H1.pow2 (242 * 240)) (OMA_oeis_a232504_R1_H1.pow2 242)
    (OMA_oeis_a232504_R1_H1.pow2 (242 * 24))
    (OMA_oeis_a232504_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a232504_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a232504_R1_H1.pow2_eq _ (by decide))
    10 0 (OMA_oeis_a232504_R1_H1.pow2 242) 1
    (OMA_oeis_a232504_R1_H1.pow2_eq _ (by decide)) hP0
  have hQ := OMA_oeis_a232504_R1_H1.runQBlocks_sound
    (OMA_oeis_a232504_R1_H1.pow2 (450 * 1001)) (OMA_oeis_a232504_R1_H1.pow2 450)
    (OMA_oeis_a232504_R1_H1.pow2 (450 * 100))
    (OMA_oeis_a232504_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a232504_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a232504_R1_H1.pow2_eq _ (by decide))
    10 0 (OMA_oeis_a232504_R1_H1.pow2 450) 1
    (OMA_oeis_a232504_R1_H1.pow2_eq _ (by decide)) hQ0
  intro n hn1 hn1000
  obtain ⟨⟨start, xs⟩, hmem, hlo, hhi⟩ := OMA_oeis_a232504_R1_H1.mem_allChunks_cover n hn1 hn1000
  exact OMA_oeis_a232504_R1_H1.checkChunk_sound
    OMA_oeis_a232504_R1_H1.pValComp OMA_oeis_a232504_R1_H1.qValComp hP hQ
    start xs (hok _ hmem) n hlo hhi
