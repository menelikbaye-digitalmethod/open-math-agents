import OMAReductions.R_oeis_a233390_R1

-- Step oeis-a233390.R1.H1: hypothesis H1 of reduction oeis-a233390.R1
-- Credit: @pankajarm
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 1000 → 0 < a n

namespace OMA_oeis_a233390_R1_H1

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

/-! ### Part 2: Exact strict-partition recurrence and upper bound -/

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

/-! ### Part 3: Pure-GMP DP runner for `q(0..1000)` -/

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
  powModGo m 120 (b % m) e (1 % m)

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

private lemma powMod_eq (b e m : ℕ) (he : e < 4 ^ 120) :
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
      exact hgo 120 _ _ _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hm))
  have hmod : powMod b e m % m = (b ^ e) % m := by
    unfold powMod
    rw [powModGo_eq m 120 (b % m) e (1 % m) he]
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
      if Nat.ble 2 P && Nat.blt P (F * F) && Nat.blt P (pow2 240) && Nat.beq ((P - 1) % F) 0 then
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
    (hPlt : P < 4 ^ 120) :
    powMod (powMod a ((P - 1) / F) P) (F / r) P = (a ^ ((P - 1) / r)) % P := by
  have h1 : (P - 1) / F < 4 ^ 120 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have h2 : F / r < 4 ^ 120 := by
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
      have hPlt : P < 4 ^ 120 := by
        have hpow : pow2 240 = 4 ^ 120 := by
          rw [pow2_eq 240 (by decide), show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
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
      have hr0_lt : r0 < 4 ^ 120 := by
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
  (2,.s),
  (1,.s),
  (2,.s),
  (1,.s),
  (4,.s),
  (1,.s),
  (1,.s),
  (3,.s),
  (1,.s),
  (1,.s),
  (5,.s),
  (3,.s),
  (4,.s),
  (1,.s),
  (4,.s),
  (3,.s),
  (2,.s),
  (2,.s),
  (3,.s),
  (2,.s),
  (5,.s),
  (6,.s),
  (1,.s),
  (1,.s),
  (1,.s),
  (3,.s),
  (3,.s),
  (4,.s),
  (1,.s),
  (3,.s),
  (6,.s),
  (4,.s),
  (1,.s),
  (10,.s),
  (1,.s),
  (16,.n 2 [(421,1,.s)]),
  (12,.s),
  (1,.s),
  (2,.s),
  (2,.s),
  (5,.s),
  (3,.s),
  (1,.s),
  (2,.s),
  (6,.s),
  (1,.s),
  (3,.s),
  (1,.s),
  (4,.s),
  (7,.s),
  (1,.s),
  (1,.s),
  (11,.s),
  (5,.s),
  (13,.n 2 [(7,2,.s),(11,1,.s)]),
  (14,.n 2 [(31,1,.s),(17,1,.s)]),
  (2,.n 2 [(5441,1,.s)]),
  (5,.s),
  (2,.n 2 [(197,1,.s)]),
  (2,.n 2 [(3,3,.s),(5,2,.s)]),
  (2,.n 2 [(2741,1,.s)]),
  (3,.n 5 [(47,1,.s),(5,2,.s)]),
  (5,.n 2 [(173,1,.s)]),
  (13,.n 2 [(7649,1,.s)]),
  (4,.n 2 [(1439,1,.s)]),
  (10,.n 3 [(59,1,.s),(37,1,.s)]),
  (1,.n 2 [(1031,1,.s)]),
  (1,.n 3 [(2,9,.s)]),
  (3,.n 2 [(2357,1,.s)]),
  (27,.n 2 [(17839,1,.n 2 [(991,1,.s)])]),
  (5,.n 2 [(79,1,.s),(19,1,.s)]),
  (2,.n 2 [(757,1,.s)]),
  (7,.n 2 [(571,1,.s)]),
  (7,.n 2 [(61,1,.s),(23,1,.s)]),
  (1,.n 2 [(89,1,.s),(11,1,.s)]),
  (5,.n 11 [(37,1,.s),(2,5,.s)]),
  (16,.n 3 [(211,1,.s),(29,1,.s)]),
  (7,.n 5 [(139,1,.s),(2,7,.s)]),
  (2,.n 2 [(787,1,.s)]),
  (1,.n 2 [(55661,1,.n 2 [(11,2,.s),(23,1,.s)])]),
  (5,.n 2 [(1087,1,.s)]),
  (12,.n 2 [(71,1,.s),(37,1,.s)]),
  (2,.n 2 [(66593,1,.n 2 [(2081,1,.s)])]),
  (13,.n 11 [(2,12,.s)]),
  (1,.n 2 [(9649,1,.s)]),
  (15,.n 5 [(2,12,.s)]),
  (8,.n 2 [(4649,1,.s)]),
  (3,.n 2 [(1823,1,.s)]),
  (5,.n 5 [(47,1,.s),(2,4,.s)]),
  (5,.n 2 [(1693,1,.s)]),
  (5,.n 2 [(2111,1,.s)]),
  (1,.n 2 [(1499,1,.s)]),
  (12,.n 2 [(68639,1,.n 2 [(34319,1,.n 2 [(17159,1,.n 2 [(373,1,.s)])])])]),
  (6,.n 2 [(3727,1,.s)]),
  (16,.n 2 [(7369,1,.s)]),
  (2,.n 2 [(5683,1,.s)])
]

private def chunk1 : List (ℕ × PockCert) := [
  (5,.n 2 [(1061,1,.s)]),
  (1,.n 2 [(73,1,.s),(31,1,.s)]),
  (1,.n 3 [(3,6,.s),(23,1,.s)]),
  (6,.n 2 [(509,1,.s),(67,1,.s)]),
  (8,.n 2 [(1637,1,.s)]),
  (1,.n 2 [(2801,1,.s)]),
  (4,.n 2 [(683,1,.s),(151,1,.s)]),
  (3,.n 2 [(4729,1,.s)]),
  (6,.n 2 [(103141,1,.n 2 [(191,1,.s),(3,3,.s)])]),
  (23,.n 2 [(2136913,1,.n 2 [(44519,1,.n 2 [(22259,1,.n 2 [(359,1,.s)])])])]),
  (5,.n 2 [(389,1,.s),(29,1,.s)]),
  (2,.n 2 [(16481,1,.n 3 [(103,1,.s),(2,5,.s)])]),
  (10,.n 2 [(9391,1,.s)]),
  (9,.n 2 [(359,1,.s),(29,1,.s)]),
  (4,.n 2 [(32707,1,.n 2 [(79,1,.s),(23,1,.s)])]),
  (7,.n 2 [(61,2,.s)]),
  (2,.n 2 [(257,1,.s),(19,1,.s)]),
  (10,.n 2 [(77369,1,.n 2 [(509,1,.s)])]),
  (71,.n 2 [(26235369349275806779,1,.n 2 [(49129905148456567,1,.n 2 [(1963873,1,.n 2 [(2273,1,.s)]),(71411,1,.n 2 [(193,1,.s),(37,1,.s)])])])]),
  (5,.n 2 [(4943,1,.s)]),
  (1,.n 11 [(47,1,.s),(2,5,.s),(5,2,.s)]),
  (19,.n 2 [(757,1,.s),(151,1,.s)]),
  (4,.n 2 [(6199,1,.s)]),
  (2,.n 2 [(229819,1,.n 2 [(38303,1,.n 2 [(1741,1,.s)])])]),
  (7,.n 2 [(7057,1,.s)]),
  (21,.n 2 [(223,1,.s),(181,1,.s)]),
  (1,.n 2 [(28657,1,.n 2 [(199,1,.s)])]),
  (2,.n 2 [(1097,1,.s),(283,1,.s)]),
  (6,.n 2 [(1487231,1,.n 2 [(148723,1,.n 2 [(3541,1,.s)])])]),
  (23,.n 2 [(32099,1,.n 2 [(1459,1,.s)])]),
  (1,.n 3 [(23,2,.s),(2,8,.s)]),
  (6,.n 2 [(257,1,.s),(151,1,.s)]),
  (11,.n 3 [(1487,1,.s),(2,6,.s)]),
  (7,.n 2 [(397,1,.s),(337,1,.s)]),
  (6,.n 2 [(40127,1,.n 2 [(20063,1,.n 2 [(1433,1,.s)])])]),
  (4,.n 2 [(93581,1,.n 2 [(4679,1,.s)])]),
  (2,.n 2 [(13313,1,.n 3 [(2,10,.s)])]),
  (2,.n 2 [(3877889,1,.n 3 [(2,10,.s),(541,1,.s)])]),
  (5,.n 2 [(17209,1,.n 2 [(239,1,.s)])]),
  (2,.n 2 [(4476929,1,.n 3 [(2,12,.s)])]),
  (1,.n 2 [(6959,1,.s)]),
  (1,.n 2 [(461957,1,.n 2 [(10499,1,.n 2 [(181,1,.s)])])]),
  (8,.n 2 [(3607949,1,.n 2 [(1637,1,.s),(29,1,.s)])]),
  (4,.n 2 [(49177,1,.n 2 [(683,1,.s)])]),
  (8,.n 2 [(1259,1,.s),(331,1,.s)]),
  (3,.n 2 [(10039,1,.n 2 [(239,1,.s)])]),
  (2,.n 2 [(839,1,.s),(139,1,.s)]),
  (6,.n 2 [(2974999,1,.n 2 [(887,1,.s),(43,1,.s)])]),
  (4,.n 2 [(821,1,.s),(157,1,.s)]),
  (2,.n 2 [(27437,1,.n 2 [(19,3,.s)])]),
  (11,.n 2 [(9239,1,.s)]),
  (70,.n 2 [(1024229329817,1,.n 2 [(1621,1,.s),(23,2,.s),(277,1,.s)])]),
  (5,.n 2 [(565889,1,.n 2 [(4421,1,.s)])]),
  (6,.n 7 [(1451,1,.s),(2,6,.s)]),
  (25,.n 2 [(8737,1,.s)]),
  (6,.n 2 [(10396091,1,.n 2 [(11681,1,.n 3 [(73,1,.s),(2,5,.s)])])]),
  (22,.n 2 [(107641,1,.n 2 [(23,1,.s),(13,1,.s),(3,2,.s)])]),
  (11,.n 2 [(1607,1,.s),(751,1,.s)]),
  (3,.n 2 [(27961,1,.n 2 [(233,1,.s)])]),
  (28,.n 2 [(137118731,1,.n 2 [(17971,1,.n 2 [(599,1,.s)])])]),
  (30,.n 2 [(269783593,1,.n 2 [(864691,1,.n 3 [(41,1,.s),(37,1,.s)])])]),
  (13,.n 2 [(154081,1,.n 13 [(107,1,.s),(2,5,.s)])]),
  (26,.n 2 [(18860797,1,.n 2 [(174637,1,.n 3 [(3,4,.s),(7,2,.s)])])]),
  (8,.n 2 [(1304857,1,.n 3 [(863,1,.s),(3,3,.s)])]),
  (3,.n 2 [(7804673,1,.n 3 [(709,1,.s),(2,8,.s)])]),
  (19,.n 2 [(2251,1,.s),(73,1,.s)]),
  (2,.n 2 [(5557,1,.s),(571,1,.s)]),
  (3,.n 2 [(87869,1,.n 2 [(1997,1,.s)])]),
  (4,.n 2 [(9519143,1,.n 2 [(4759571,1,.n 2 [(475957,1,.n 2 [(113,1,.s),(3,4,.s)])])])]),
  (7,.n 2 [(31793,1,.n 2 [(1987,1,.s)])]),
  (9,.n 2 [(7804757,1,.n 2 [(33071,1,.n 2 [(3307,1,.s)])])]),
  (3,.n 2 [(929,1,.s),(131,1,.s)]),
  (8,.n 2 [(14897,1,.n 2 [(7,2,.s),(19,1,.s)])]),
  (25,.n 2 [(271,1,.s),(47,1,.s)]),
  (10,.n 2 [(14713,1,.n 2 [(613,1,.s)])]),
  (33,.n 2 [(44805751,1,.n 2 [(5431,1,.s),(5,3,.s)])]),
  (7,.n 2 [(263,1,.s),(59,1,.s)]),
  (6,.n 2 [(308899,1,.n 2 [(131,2,.s)])]),
  (1,.n 2 [(137771,1,.n 2 [(599,1,.s)])]),
  (3,.n 2 [(942079,1,.n 2 [(157013,1,.n 2 [(2309,1,.s)])])]),
  (1,.n 2 [(223919,1,.n 2 [(111959,1,.n 2 [(727,1,.s)])])]),
  (50,.n 2 [(112589991264463,1,.n 2 [(205171,1,.n 2 [(977,1,.s)]),(2207,1,.s)])]),
  (16,.n 2 [(6947,1,.s),(19,2,.s)]),
  (21,.n 2 [(161923,1,.n 2 [(26987,1,.n 2 [(131,1,.s),(103,1,.s)])])]),
  (2,.n 2 [(776969,1,.n 2 [(197,1,.s),(29,1,.s)])]),
  (9,.n 2 [(3607,1,.s),(13,2,.s)]),
  (9,.n 2 [(1440611,1,.n 2 [(144061,1,.n 2 [(7,4,.s)])])]),
  (94,.n 2 [(5818499177,1,.n 2 [(103901771,1,.n 2 [(47881,1,.n 13 [(19,1,.s),(3,2,.s),(2,3,.s)])])]),(505979,1,.n 2 [(211,1,.s),(109,1,.s)])]),
  (26,.n 2 [(9437,1,.s),(2069,1,.s)]),
  (8,.n 2 [(862261,1,.n 2 [(2053,1,.s)])]),
  (3,.n 2 [(27743,1,.n 2 [(97,1,.s),(13,1,.s)])]),
  (15,.n 2 [(6101,1,.s),(1699,1,.s)]),
  (5,.n 2 [(948133,1,.n 2 [(8779,1,.s)])]),
  (15,.n 2 [(547537,1,.n 2 [(61,1,.s),(17,1,.s)])]),
  (3,.n 2 [(26459,1,.n 2 [(13229,1,.n 2 [(3307,1,.s)])])]),
  (7,.n 2 [(18097,1,.n 5 [(29,1,.s),(2,4,.s)])]),
  (1,.n 2 [(3222797,1,.n 2 [(3613,1,.s)])]),
  (5,.n 2 [(16905233,1,.n 2 [(1056577,1,.n 2 [(5503,1,.s)])])]),
  (7,.n 2 [(40241,1,.n 2 [(503,1,.s)])]),
  (7,.n 2 [(105263,1,.n 2 [(52631,1,.n 2 [(277,1,.s)])])])
]

private def chunk2 : List (ℕ × PockCert) := [
  (17,.n 2 [(12107107,1,.n 2 [(1301,1,.s),(47,1,.s)])]),
  (19,.n 2 [(46633,1,.n 2 [(67,1,.s),(29,1,.s)])]),
  (4,.n 2 [(23327,1,.n 2 [(109,1,.s),(107,1,.s)])]),
  (14,.n 2 [(28115443,1,.n 2 [(53861,1,.n 2 [(2693,1,.s)])])]),
  (2,.n 2 [(48619,1,.n 2 [(73,1,.s),(37,1,.s)])]),
  (4,.n 2 [(1262929,1,.n 2 [(317,1,.s),(83,1,.s)])]),
  (7,.n 2 [(1657,1,.s),(59,1,.s)]),
  (11,.n 3 [(4483,1,.s),(2,11,.s)]),
  (6,.n 2 [(12011,1,.n 2 [(1201,1,.s)]),(41,1,.s)]),
  (20,.n 2 [(314239,1,.n 2 [(631,1,.s)])]),
  (3,.n 2 [(139032451,1,.n 2 [(11443,1,.n 2 [(1907,1,.s)]),(3,5,.s)])]),
  (14,.n 2 [(2413153,1,.n 2 [(3,4,.s),(7,2,.s)])]),
  (30,.n 2 [(478853,1,.n 2 [(10883,1,.n 2 [(5441,1,.s)])])]),
  (13,.n 2 [(76379,1,.n 2 [(38189,1,.n 2 [(9547,1,.s)])])]),
  (5,.n 2 [(653,1,.s),(131,1,.s)]),
  (18,.n 2 [(2698499,1,.n 2 [(5333,1,.s)])]),
  (5,.n 2 [(52792631,1,.n 2 [(3779,1,.s),(127,1,.s)])]),
  (2,.n 2 [(9907,1,.s),(79,1,.s)]),
  (9,.n 2 [(2203637,1,.n 2 [(550909,1,.n 2 [(5101,1,.s)])])]),
  (3,.n 2 [(176672879,1,.n 2 [(88336439,1,.n 2 [(1181,1,.s),(251,1,.s)])])]),
  (9,.n 2 [(3313,1,.s),(3187,1,.s)]),
  (5,.n 2 [(173549,1,.n 2 [(1009,1,.s)])]),
  (6,.n 2 [(4651,1,.s),(487,1,.s)]),
  (1,.n 2 [(121909,1,.n 2 [(10159,1,.n 2 [(1693,1,.s)])])]),
  (10,.n 2 [(629119871,1,.n 2 [(57559,1,.n 2 [(181,1,.s),(53,1,.s)])])]),
  (14,.n 2 [(204151,1,.n 2 [(1361,1,.s)])]),
  (2,.n 2 [(113081,1,.n 2 [(257,1,.s),(11,1,.s)])]),
  (31,.n 3 [(2,13,.s),(3793,1,.s)]),
  (9,.n 2 [(31131803,1,.n 2 [(1549,1,.s),(773,1,.s)])]),
  (4,.n 3 [(617,1,.s),(5,3,.s)]),
  (4,.n 2 [(12379,1,.n 2 [(2063,1,.s)]),(11261,1,.n 2 [(563,1,.s)])]),
  (4,.n 2 [(38197,1,.n 2 [(1061,1,.s)]),(34763,1,.n 2 [(191,1,.s)])]),
  (1,.n 2 [(1625207,1,.n 2 [(2383,1,.s)])]),
  (8,.n 2 [(10303,1,.n 2 [(101,1,.s),(17,1,.s)]),(719,1,.s)]),
  (11,.n 2 [(81344891,1,.n 2 [(38921,1,.n 3 [(139,1,.s),(2,3,.s)])])]),
  (4,.n 2 [(22189493,1,.n 2 [(607,1,.s),(37,1,.s)])]),
  (18,.n 2 [(23687,1,.n 2 [(911,1,.s)]),(2393,1,.s)]),
  (4,.n 2 [(2417971,1,.n 2 [(80599,1,.n 2 [(101,1,.s),(19,1,.s)])])]),
  (7,.n 2 [(18119,1,.n 2 [(9059,1,.s)]),(1733,1,.s)]),
  (2,.n 2 [(253447,1,.n 2 [(797,1,.s)])]),
  (4,.n 2 [(94229,1,.n 2 [(23557,1,.n 3 [(151,1,.s),(13,1,.s)])])]),
  (14,.n 2 [(75041,1,.n 3 [(67,1,.s),(2,5,.s)])]),
  (2,.n 2 [(51241,1,.n 13 [(61,1,.s),(2,3,.s)]),(5,3,.s)]),
  (5,.n 2 [(274333,1,.n 2 [(22861,1,.n 2 [(127,1,.s),(3,2,.s)])])]),
  (5,.n 2 [(58661,1,.n 2 [(419,1,.s)]),(349,1,.s)]),
  (18,.n 2 [(9511,1,.s),(1117,1,.s)]),
  (6,.n 2 [(6133,1,.s),(251,1,.s)]),
  (9,.n 2 [(14737,1,.n 2 [(307,1,.s)]),(1091,1,.s)]),
  (14,.n 2 [(131263969,1,.n 2 [(124303,1,.n 2 [(20717,1,.n 2 [(5179,1,.s)])])])]),
  (3,.n 2 [(1613123,1,.n 2 [(115223,1,.n 2 [(1087,1,.s)])])]),
  (14,.n 2 [(4339,1,.s),(643,1,.s)]),
  (7,.n 2 [(5754767,1,.n 2 [(8693,1,.s)])]),
  (2,.n 2 [(1370297,1,.n 2 [(1091,1,.s),(157,1,.s)])]),
  (4,.n 2 [(10337,1,.n 3 [(2,5,.s),(19,1,.s)]),(2789,1,.s)]),
  (14,.n 2 [(828901,1,.n 5 [(307,1,.s),(3,3,.s)])]),
  (5,.n 2 [(35699843,1,.n 2 [(17849921,1,.n 2 [(461,1,.s),(11,2,.s)])])]),
  (4,.n 2 [(901717,1,.n 2 [(461,1,.s),(163,1,.s)])]),
  (30,.n 2 [(372942643,1,.n 2 [(1516027,1,.n 2 [(167,1,.s),(89,1,.s)])])]),
  (3,.n 2 [(182893,1,.n 2 [(15241,1,.n 2 [(127,1,.s)])])]),
  (9,.n 2 [(233,1,.s),(229,1,.s),(73,1,.s)]),
  (3,.n 2 [(63419,1,.n 2 [(857,1,.s)]),(54563,1,.n 2 [(27281,1,.n 3 [(31,1,.s),(2,4,.s)])])]),
  (2,.n 2 [(592338533,1,.n 2 [(148084633,1,.n 2 [(36083,1,.n 2 [(18041,1,.n 2 [(41,1,.s),(11,1,.s)])])])])]),
  (2,.n 2 [(4670179,1,.n 2 [(778363,1,.n 2 [(587,1,.s),(17,1,.s)])])]),
  (2,.n 2 [(2650783,1,.n 2 [(441797,1,.n 2 [(89,1,.s),(73,1,.s)])])]),
  (12,.n 2 [(5290375679,1,.n 2 [(2273,1,.s),(2003,1,.s)])]),
  (12,.n 2 [(161503,1,.n 2 [(2447,1,.s)])]),
  (9,.n 2 [(6907,1,.s),(2207,1,.s)]),
  (35,.n 2 [(260723,1,.n 2 [(1693,1,.s)])]),
  (29,.n 2 [(304153,1,.n 3 [(29,1,.s),(23,1,.s)])]),
  (1,.n 2 [(6573491,1,.n 2 [(8537,1,.s)])]),
  (1,.n 2 [(81421,1,.n 2 [(59,1,.s),(23,1,.s)]),(79,1,.s)]),
  (2,.n 2 [(395681387,1,.n 2 [(197840693,1,.n 2 [(997,1,.s),(373,1,.s)])])]),
  (15,.n 2 [(317783,1,.n 2 [(5479,1,.s)])]),
  (16,.n 2 [(20235949,1,.n 2 [(1686329,1,.n 2 [(30113,1,.n 2 [(941,1,.s)])])])]),
  (11,.n 2 [(60757,1,.n 2 [(83,1,.s),(61,1,.s)]),(137,1,.s)]),
  (1,.n 2 [(101891,1,.n 2 [(443,1,.s)]),(1663,1,.s)]),
  (28,.n 2 [(37529,1,.n 2 [(4691,1,.s)]),(97,1,.s)]),
  (5,.n 2 [(797711,1,.n 2 [(331,1,.s),(241,1,.s)])]),
  (6,.n 2 [(1619,1,.s),(199,1,.s)]),
  (10,.n 2 [(3221,1,.s),(241,1,.s)]),
  (8,.n 2 [(11483,1,.n 2 [(5741,1,.s)]),(131,1,.s)]),
  (1,.n 2 [(201847,1,.n 2 [(33641,1,.n 2 [(29,2,.s)])]),(28607,1,.n 2 [(14303,1,.n 2 [(7151,1,.s)])])]),
  (5,.n 2 [(491,1,.s),(193,1,.s),(3,3,.s)]),
  (9,.n 2 [(55555651,1,.n 2 [(123457,1,.n 2 [(643,1,.s)])])]),
  (4,.n 2 [(8859589,1,.n 2 [(4079,1,.s)])]),
  (20,.n 2 [(23017,1,.n 5 [(137,1,.s),(2,3,.s)]),(2243,1,.s)]),
  (8,.n 2 [(110927,1,.n 2 [(1499,1,.s)]),(20873,1,.n 2 [(2609,1,.s)])]),
  (17,.n 2 [(1146549373,1,.n 2 [(95545781,1,.n 2 [(433,1,.s),(59,1,.s)])])]),
  (5,.n 2 [(306073577,1,.n 2 [(13807,1,.n 2 [(59,1,.s),(13,1,.s)]),(163,1,.s)])]),
  (40,.n 2 [(122513987,1,.n 2 [(3499,1,.s),(61,1,.s)])]),
  (7,.n 2 [(198047609,1,.n 2 [(13807,1,.n 2 [(59,1,.s),(13,1,.s)]),(163,1,.s)])]),
  (17,.n 2 [(41143,1,.n 2 [(6857,1,.s)]),(41,2,.s)]),
  (20,.n 2 [(212109773,1,.n 2 [(1039,1,.s),(317,1,.s)])]),
  (21,.n 2 [(1909053493,1,.n 2 [(68899,1,.n 2 [(11483,1,.n 2 [(5741,1,.s)])])])]),
  (41,.n 2 [(483841991,1,.n 2 [(229309,1,.n 2 [(197,1,.s),(97,1,.s)])])]),
  (2,.n 2 [(176989,1,.n 2 [(7,3,.s),(43,1,.s)]),(3119,1,.s)]),
  (12,.n 2 [(28345600589,1,.n 2 [(8043587,1,.n 2 [(15649,1,.n 2 [(163,1,.s)])])])]),
  (7,.n 2 [(292241,1,.n 3 [(281,1,.s),(2,4,.s)])]),
  (2,.n 2 [(17324995243,1,.n 2 [(2887499207,1,.n 2 [(1443749603,1,.n 2 [(205253,1,.n 2 [(23,2,.s)])])])])]),
  (23,.n 2 [(4051,1,.s),(809,1,.s)])
]

private def chunk3 : List (ℕ × PockCert) := [
  (2,.n 2 [(9723419,1,.n 2 [(113063,1,.n 2 [(56531,1,.n 2 [(5653,1,.s)])])])]),
  (1,.n 2 [(495713011,1,.n 2 [(1271059,1,.n 2 [(607,1,.s),(349,1,.s)])])]),
  (5,.n 2 [(12120583,1,.n 2 [(431,1,.s),(109,1,.s)])]),
  (1,.n 2 [(14014855993,1,.n 2 [(32603,1,.n 2 [(16301,1,.n 2 [(163,1,.s)])]),(17911,1,.n 2 [(199,1,.s)])])]),
  (11,.n 2 [(5749,1,.s),(3037,1,.s)]),
  (27,.n 2 [(30449,1,.n 3 [(173,1,.s),(2,4,.s)]),(947,1,.s)]),
  (6,.n 2 [(8297537,1,.n 2 [(9973,1,.s)])]),
  (2,.n 2 [(5805719389,1,.n 2 [(8231,1,.s),(311,1,.s)])]),
  (8,.n 2 [(201432589,1,.n 2 [(64811,1,.n 2 [(6481,1,.s)])])]),
  (5,.n 2 [(571847,1,.n 2 [(139,1,.s),(11,2,.s)])]),
  (57,.n 2 [(907846591007,1,.n 2 [(109935407,1,.n 2 [(5821,1,.s),(71,1,.s)])])]),
  (1,.n 2 [(5867,1,.s),(3253,1,.s)]),
  (14,.n 2 [(155153,1,.n 2 [(9697,1,.s)]),(123397,1,.n 2 [(113,1,.s),(13,1,.s)])]),
  (11,.n 2 [(41621,1,.n 2 [(2081,1,.s)]),(22153,1,.n 2 [(71,1,.s),(13,1,.s)])]),
  (10,.n 2 [(1357273847,1,.n 2 [(11717,1,.n 2 [(101,1,.s),(29,1,.s)]),(3407,1,.s)])]),
  (3,.n 2 [(160387,1,.n 2 [(26731,1,.n 3 [(3,5,.s)])]),(131,1,.s)]),
  (12,.n 2 [(5157640721,1,.n 2 [(7013,1,.s),(317,1,.s)])]),
  (13,.n 2 [(149717,1,.n 2 [(5347,1,.s)]),(211,1,.s)]),
  (11,.n 2 [(877367,1,.n 2 [(2161,1,.s)])]),
  (13,.n 2 [(3467,1,.s),(653,1,.s)]),
  (2,.n 2 [(122898731,1,.n 2 [(6971,1,.s),(43,1,.s)])]),
  (18,.n 2 [(2990749,1,.n 2 [(249229,1,.n 2 [(43,1,.s),(23,1,.s)])])]),
  (44,.n 2 [(5035073,1,.n 2 [(11239,1,.n 2 [(1873,1,.s)])])]),
  (11,.n 2 [(1736247613,1,.n 2 [(13153391,1,.n 2 [(10357,1,.n 2 [(863,1,.s)])])])]),
  (15,.n 2 [(64716241,1,.n 2 [(269651,1,.n 2 [(5393,1,.s)])])]),
  (1,.n 2 [(13650603623,1,.n 2 [(2677639,1,.n 2 [(446273,1,.n 3 [(367,1,.s),(2,6,.s)])])])]),
  (8,.n 2 [(54293,1,.n 2 [(277,1,.s)]),(1861,1,.s)]),
  (19,.n 2 [(4690727,1,.n 2 [(24179,1,.n 2 [(157,1,.s)])])]),
  (21,.n 2 [(144479,1,.n 2 [(53,1,.s),(47,1,.s)]),(1093,1,.s)]),
  (16,.n 2 [(1208149,1,.n 2 [(1213,1,.s)])]),
  (1,.n 2 [(3249995719,1,.n 2 [(541665953,1,.n 2 [(919,1,.s),(163,1,.s)])])]),
  (7,.n 2 [(112657,1,.n 2 [(2347,1,.s)]),(75731,1,.n 2 [(7573,1,.s)])]),
  (3,.n 2 [(259999657523,1,.n 2 [(1156037,1,.n 2 [(53,1,.s),(41,1,.s)])])]),
  (1,.n 2 [(31727,1,.n 2 [(547,1,.s)]),(719,1,.s)]),
  (12,.n 2 [(160492889,1,.n 2 [(20061611,1,.n 2 [(5953,1,.s)])])]),
  (9,.n 2 [(257459,1,.n 2 [(1181,1,.s)]),(503,1,.s)]),
  (9,.n 2 [(3229,1,.s),(2141,1,.s)]),
  (5,.n 2 [(2834159,1,.n 2 [(7121,1,.s)])]),
  (20,.n 2 [(5417,1,.s),(797,1,.s)]),
  (5,.n 2 [(81437647,1,.n 2 [(52813,1,.n 2 [(163,1,.s),(3,4,.s)])])]),
  (11,.n 2 [(8965505467,1,.n 2 [(612649,1,.n 2 [(127,1,.s),(67,1,.s)])])]),
  (9,.n 3 [(9803,1,.s),(7,4,.s)]),
  (12,.n 2 [(272664694943,1,.n 2 [(7175386709,1,.n 2 [(201307,1,.n 2 [(4793,1,.s)])])])]),
  (3,.n 2 [(3802993,1,.n 2 [(79229,1,.n 2 [(683,1,.s)])])]),
  (3,.n 2 [(4018036817,1,.n 2 [(2029,2,.s)])]),
  (5,.n 2 [(5171,1,.s),(1259,1,.s)]),
  (16,.n 2 [(24787702333,1,.n 2 [(11670293,1,.n 2 [(126851,1,.n 2 [(59,1,.s),(43,1,.s)])])])]),
  (7,.n 2 [(241225609,1,.n 2 [(773159,1,.n 2 [(2003,1,.s)])])]),
  (10,.n 2 [(8650957871,1,.n 2 [(865095787,1,.n 2 [(906809,1,.n 2 [(16193,1,.n 5 [(2,6,.s),(23,1,.s)])])])])]),
  (9,.n 2 [(4801,1,.s),(587,1,.s)]),
  (5,.n 2 [(18995927,1,.n 2 [(11057,1,.n 2 [(691,1,.s)])])]),
  (1,.n 2 [(1258931,1,.n 2 [(1879,1,.s)])]),
  (16,.n 2 [(2195149267,1,.n 2 [(1879,1,.s),(1583,1,.s)])]),
  (13,.n 2 [(383421761,1,.n 2 [(523,1,.s),(79,1,.s)])]),
  (9,.n 2 [(276029815357,1,.n 2 [(1423333,1,.n 2 [(191,1,.s),(3,4,.s)])])]),
  (5,.n 2 [(9281846477,1,.n 2 [(1109,1,.s),(1103,1,.s)])]),
  (116,.n 2 [(211662957654347622307,1,.n 2 [(25361006189114261,1,.n 2 [(5960917,1,.n 2 [(271,1,.s),(47,1,.s)]),(22901,1,.n 2 [(229,1,.s)])])])]),
  (1,.n 2 [(255457,1,.n 2 [(887,1,.s)]),(112249,1,.n 2 [(1559,1,.s)])]),
  (22,.n 2 [(194933,1,.n 2 [(48733,1,.n 2 [(131,1,.s),(31,1,.s)])]),(36433,1,.n 5 [(23,1,.s),(2,4,.s)])]),
  (4,.n 2 [(654943,1,.n 2 [(6421,1,.s)]),(5507,1,.s)]),
  (5,.n 2 [(876445377551,1,.n 2 [(45061459,1,.n 2 [(1999,1,.s),(17,2,.s)])])]),
  (55,.n 2 [(1041650557,1,.n 2 [(128981,1,.n 2 [(6449,1,.s)])])]),
  (31,.n 2 [(143500449409,1,.n 2 [(10501,1,.n 2 [(5,3,.s)]),(1873,1,.s)])]),
  (1,.n 2 [(32617229747,1,.n 2 [(19029889,1,.n 2 [(16519,1,.n 2 [(2753,1,.s)])])])]),
  (2,.n 2 [(2062547,1,.n 2 [(25153,1,.n 5 [(131,1,.s),(2,6,.s)])])]),
  (14,.n 2 [(37579,1,.n 2 [(6263,1,.s)]),(19381,1,.n 2 [(19,1,.s),(17,1,.s)])]),
  (35,.n 2 [(895987,1,.n 2 [(547,1,.s),(13,1,.s)])]),
  (6,.n 2 [(12011849741,1,.n 2 [(28631,1,.n 2 [(409,1,.s)]),(1907,1,.s)])]),
  (6,.n 2 [(2300447,1,.n 2 [(1699,1,.s)])]),
  (22,.n 2 [(302917187689,1,.n 2 [(12621549487,1,.n 2 [(176461,1,.n 2 [(173,1,.s),(17,1,.s)])])])]),
  (15,.n 2 [(51555611407,1,.n 2 [(44417,1,.n 2 [(347,1,.s)]),(647,1,.s)])]),
  (6,.n 2 [(106378372571,1,.n 2 [(5106979,1,.n 2 [(283721,1,.n 2 [(173,1,.s),(41,1,.s)])])])]),
  (34,.n 2 [(203266998073,1,.n 2 [(172259,1,.n 2 [(2003,1,.s)]),(607,1,.s)])]),
  (17,.n 2 [(917593434911,1,.n 2 [(91759343491,1,.n 2 [(17280479,1,.n 2 [(40949,1,.n 2 [(353,1,.s)])])])])]),
  (6,.n 2 [(821329,1,.n 2 [(241,1,.s),(71,1,.s)]),(175309,1,.n 2 [(2087,1,.s)])]),
  (3,.n 2 [(29415697,1,.n 2 [(14947,1,.n 2 [(53,1,.s),(47,1,.s)])])]),
  (1,.n 2 [(113837,1,.n 2 [(191,1,.s),(149,1,.s)]),(2711,1,.s)]),
  (17,.n 2 [(835313,1,.n 2 [(83,1,.s),(37,1,.s)]),(89,1,.s)]),
  (1,.n 2 [(1589249,1,.n 3 [(2,14,.s)]),(2221,1,.s)]),
  (10,.n 2 [(331384667827,1,.n 2 [(14431873,1,.n 5 [(2,7,.s),(59,1,.s)])])]),
  (19,.n 2 [(18017778707,1,.n 2 [(310651357,1,.n 2 [(256313,1,.n 3 [(199,1,.s),(23,1,.s)])])])]),
  (16,.n 2 [(12238220143,1,.n 2 [(3631,1,.s),(3533,1,.s)])]),
  (2,.n 2 [(17713,1,.n 2 [(41,1,.s),(3,3,.s)]),(15581,1,.n 2 [(41,1,.s),(19,1,.s)])]),
  (18,.n 2 [(15884483,1,.n 2 [(14107,1,.n 2 [(2351,1,.s)])])]),
  (23,.n 2 [(209371,1,.n 2 [(997,1,.s)]),(1831,1,.s)]),
  (1,.n 2 [(5057968841,1,.n 2 [(126449221,1,.n 2 [(9203,1,.s),(229,1,.s)])])]),
  (18,.n 2 [(1583850153311,1,.n 2 [(158385015331,1,.n 2 [(142689203,1,.n 2 [(3754979,1,.n 2 [(641,1,.s),(101,1,.s)])])])])]),
  (36,.n 2 [(517563829,1,.n 2 [(3217,1,.s),(109,1,.s)])]),
  (32,.n 2 [(949164967,1,.n 2 [(254741,1,.n 2 [(271,1,.s),(47,1,.s)])])]),
  (37,.n 2 [(6765714103,1,.n 2 [(613,1,.s),(7,3,.s)])]),
  (7,.n 2 [(694313,1,.n 2 [(1471,1,.s)]),(9103,1,.s)]),
  (4,.n 2 [(615918191989,1,.n 2 [(3581003,1,.n 2 [(1790501,1,.n 2 [(3581,1,.s)])])])]),
  (44,.n 2 [(1759943,1,.n 2 [(1399,1,.s)]),(4957,1,.s)]),
  (12,.n 2 [(604684439,1,.n 2 [(1670399,1,.n 2 [(36313,1,.n 2 [(89,1,.s),(17,1,.s)])])])]),
  (10,.n 2 [(17181239,1,.n 2 [(4519,1,.s)])]),
  (35,.n 2 [(163517,1,.n 2 [(40879,1,.n 2 [(757,1,.s)])]),(30013,1,.n 2 [(61,1,.s),(41,1,.s)])]),
  (8,.n 2 [(92268289,1,.n 17 [(1907,1,.s),(2,8,.s)])]),
  (30,.n 2 [(398015243,1,.n 2 [(2970263,1,.n 2 [(8893,1,.s)])])]),
  (23,.n 2 [(165011311,1,.n 2 [(827,1,.s),(739,1,.s)])]),
  (12,.n 2 [(55992562939,1,.n 2 [(239284457,1,.n 2 [(21319,1,.n 2 [(19,1,.s),(17,1,.s)])])])])
]

private def chunk4 : List (ℕ × PockCert) := [
  (12,.n 2 [(36739,1,.n 2 [(157,1,.s),(13,1,.s)]),(5417,1,.s)]),
  (7,.n 2 [(1004832413257,1,.n 2 [(18179773,1,.n 2 [(116537,1,.n 2 [(2081,1,.s)])])])]),
  (11,.n 2 [(983597,1,.n 2 [(245899,1,.n 2 [(719,1,.s)])]),(701,1,.s)]),
  (101,.n 2 [(116566036983933083699,1,.n 2 [(111440445149717,1,.n 2 [(264279791,1,.n 2 [(2791,1,.s),(557,1,.s)])])])]),
  (31,.n 2 [(2146231,1,.n 2 [(7949,1,.s)])]),
  (9,.n 2 [(59054837,1,.n 2 [(14763709,1,.n 3 [(3,6,.s),(83,1,.s)])])]),
  (6,.n 2 [(85903,1,.n 2 [(139,1,.s),(103,1,.s)]),(53861,1,.n 2 [(2693,1,.s)])]),
  (11,.n 2 [(15809,1,.n 3 [(2,6,.s),(19,1,.s)]),(9241,1,.s)]),
  (2,.n 2 [(255679,1,.n 2 [(991,1,.s)]),(9857,1,.s)]),
  (2,.n 2 [(2206819364429,1,.n 2 [(134267423,1,.n 2 [(2918857,1,.n 2 [(173,1,.s),(37,1,.s)])])])]),
  (10,.n 2 [(23833,1,.n 2 [(331,1,.s)]),(3527,1,.s)]),
  (61,.n 2 [(25620493349896283,1,.n 2 [(604285422659,1,.n 2 [(39687733,1,.n 2 [(307,1,.s),(3,5,.s)])])])]),
  (37,.n 2 [(124330776491,1,.n 2 [(264533567,1,.n 2 [(1009,1,.s),(701,1,.s)])])]),
  (111,.n 2 [(378419817414009967,1,.n 2 [(22171,1,.n 2 [(739,1,.s)]),(7927,1,.s),(1931,1,.s)])]),
  (11,.n 2 [(416263,1,.n 2 [(53,1,.s),(17,1,.s)]),(297439,1,.n 2 [(557,1,.s)])]),
  (1,.n 2 [(201821,1,.n 2 [(10091,1,.n 2 [(1009,1,.s)])]),(1777,1,.s)]),
  (8,.n 2 [(1362573533,1,.n 2 [(340643383,1,.n 2 [(4933,1,.s),(677,1,.s)])])]),
  (6,.n 2 [(1130228503,1,.n 2 [(14490109,1,.n 2 [(402503,1,.n 2 [(201251,1,.n 2 [(5,4,.s)])])])])]),
  (8,.n 2 [(8219,1,.s),(3673,1,.s)]),
  (6,.n 2 [(8954193361,1,.n 2 [(7,4,.s),(379,1,.s)])]),
  (12,.n 2 [(48854513,1,.n 2 [(14071,1,.n 2 [(67,1,.s),(7,1,.s)])])]),
  (28,.n 2 [(2153777783,1,.n 2 [(82837607,1,.n 2 [(15683,1,.n 2 [(7841,1,.s)])])])]),
  (24,.n 11 [(2,12,.s),(2099,1,.s)]),
  (6,.n 2 [(10040879,1,.n 2 [(10061,1,.n 2 [(503,1,.s)])])]),
  (8,.n 2 [(52973,1,.n 2 [(41,1,.s),(19,1,.s)]),(38971,1,.n 2 [(433,1,.s)])]),
  (16,.n 2 [(155843609,1,.n 2 [(607,1,.s),(479,1,.s)])]),
  (14,.n 2 [(11151947,1,.n 2 [(1229,1,.s),(349,1,.s)])]),
  (8,.n 2 [(5701403,1,.n 2 [(907,1,.s),(449,1,.s)])]),
  (6,.n 2 [(11195897,1,.n 2 [(5807,1,.s)])]),
  (31,.n 3 [(506147,1,.n 2 [(2609,1,.s)]),(2,12,.s)]),
  (123,.n 2 [(60419454353859812404718503759276823,1,.n 2 [(8404309829587813,1,.n 2 [(100051307495093,1,.n 2 [(18061,1,.n 2 [(43,1,.s),(7,1,.s)]),(12907,1,.n 2 [(239,1,.s)])])]),(763093141,1,.n 2 [(76157,1,.n 2 [(241,1,.s),(79,1,.s)])])])]),
  (13,.n 2 [(234749,1,.n 2 [(58687,1,.n 2 [(9781,1,.s)])]),(13711,1,.n 2 [(457,1,.s)])]),
  (34,.n 11 [(13009,1,.n 2 [(271,1,.s)]),(2,12,.s)]),
  (1,.n 2 [(6356071,1,.n 3 [(3,4,.s),(59,1,.s)]),(8353,1,.s)]),
  (6,.n 2 [(362486021,1,.n 2 [(1394177,1,.n 3 [(2,9,.s),(389,1,.s)])])]),
  (66,.n 2 [(1281246390149069,1,.n 2 [(45758799648181,1,.n 2 [(24640453,1,.n 2 [(29759,1,.n 2 [(14879,1,.n 2 [(173,1,.s)])])])])])]),
  (38,.n 13 [(1308611,1,.n 2 [(1223,1,.s)]),(2,12,.s)]),
  (1,.n 2 [(1320216797,1,.n 2 [(330054199,1,.n 2 [(17293,1,.n 2 [(131,1,.s),(11,1,.s)]),(3181,1,.s)])])]),
  (26,.n 2 [(10862860273,1,.n 2 [(151,1,.s),(101,1,.s),(71,1,.s)])]),
  (2,.n 2 [(15072203,1,.n 2 [(24077,1,.n 2 [(463,1,.s)])])]),
  (41,.n 2 [(372432539,1,.n 2 [(290509,1,.n 2 [(563,1,.s)])])]),
  (58,.n 2 [(54623,1,.n 2 [(881,1,.s)]),(52631,1,.n 2 [(277,1,.s)])]),
  (54,.n 2 [(391785267129433,1,.n 2 [(247876249,1,.n 2 [(1051,1,.s),(317,1,.s)])])]),
  (25,.n 2 [(1704589,1,.n 2 [(142049,1,.n 3 [(193,1,.s),(2,5,.s)])]),(56377,1,.n 2 [(3,5,.s)])]),
  (55,.n 2 [(8431,1,.s),(797,1,.s),(283,1,.s)]),
  (25,.n 2 [(23251,1,.n 2 [(5,3,.s),(31,1,.s)]),(283,1,.s)]),
  (4,.n 2 [(215192639,1,.n 2 [(7127,1,.s),(487,1,.s)])]),
  (6,.n 2 [(37059988128071,1,.n 2 [(3705998812807,1,.n 2 [(11654084317,1,.n 2 [(93553,1,.n 2 [(1949,1,.s)]),(1483,1,.s)])])])]),
  (9,.n 2 [(12032325713,1,.n 2 [(68365487,1,.n 2 [(6907,1,.s),(101,1,.s)])])]),
  (21,.n 2 [(21170181671,1,.n 2 [(3631249,1,.n 2 [(167,1,.s),(151,1,.s)])])]),
  (3,.n 2 [(24412231,1,.n 2 [(7331,1,.s)])]),
  (19,.n 2 [(2189063,1,.n 2 [(1094531,1,.n 2 [(109453,1,.n 2 [(1303,1,.s)])])]),(1847,1,.s)]),
  (2,.n 2 [(492644810597,1,.n 2 [(34220951,1,.n 2 [(684419,1,.n 2 [(83,1,.s),(31,1,.s)])])])]),
  (1,.n 2 [(65047829383,1,.n 2 [(1213081,1,.n 2 [(919,1,.s),(11,1,.s)])])]),
  (23,.n 2 [(58601,1,.n 2 [(293,1,.s)]),(29959,1,.n 2 [(4993,1,.s)])]),
  (42,.n 2 [(26297,1,.n 2 [(173,1,.s)]),(157,1,.s),(11,2,.s)]),
  (3,.n 2 [(10323077,1,.n 2 [(35353,1,.n 2 [(491,1,.s)])]),(659,1,.s)]),
  (2,.n 2 [(878434503391,1,.n 2 [(238058131,1,.n 2 [(7935271,1,.n 2 [(1303,1,.s),(29,1,.s)])])])]),
  (52,.n 2 [(93469969,1,.n 2 [(269,1,.s),(127,1,.s)])]),
  (3,.n 2 [(5490806053,1,.n 2 [(94169,1,.n 2 [(149,1,.s),(79,1,.s)])])]),
  (2,.n 2 [(2983147,1,.n 2 [(21617,1,.n 2 [(193,1,.s)])]),(10091,1,.n 2 [(1009,1,.s)])]),
  (5,.n 2 [(1270816556489,1,.n 2 [(3468613,1,.n 2 [(347,1,.s),(7,2,.s)])])]),
  (18,.n 2 [(27546309211,1,.n 2 [(7716053,1,.n 2 [(101527,1,.n 2 [(16921,1,.n 5 [(47,1,.s),(3,2,.s)])])])])]),
  (2,.n 2 [(270885211,1,.n 2 [(3931,1,.s),(2297,1,.s)])]),
  (82,.n 2 [(2417851639232221077698783,1,.n 2 [(184791903694446187,1,.n 2 [(121555547461,1,.n 2 [(57773,1,.n 2 [(101,1,.s),(13,1,.s)]),(11689,1,.n 2 [(487,1,.s)])])])])]),
  (6,.n 2 [(88287343,1,.n 2 [(2393,1,.s),(43,1,.s)])]),
  (14,.n 2 [(19427618378453,1,.n 2 [(121621,1,.n 2 [(2027,1,.s)]),(16843,1,.n 2 [(401,1,.s)])])]),
  (5,.n 2 [(1196927,1,.n 2 [(598463,1,.n 2 [(15749,1,.n 2 [(127,1,.s)])])]),(67,2,.s)]),
  (13,.n 2 [(903037,1,.n 2 [(75253,1,.n 2 [(6271,1,.s)])]),(13513,1,.n 2 [(563,1,.s)])]),
  (12,.n 2 [(17369775589,1,.n 2 [(468289,1,.n 7 [(271,1,.s),(2,6,.s)])])]),
  (36,.n 2 [(139391744777,1,.n 2 [(1698077,1,.n 2 [(424519,1,.n 2 [(70753,1,.n 5 [(67,1,.s),(2,5,.s)])])])])]),
  (135,.n 2 [(20183569492993569658624629171450755449,1,.n 2 [(4554600384898968073,1,.n 2 [(3111065836679623,1,.n 2 [(5616635861,1,.n 2 [(8999,1,.s),(2837,1,.s)])])])])]),
  (7,.n 2 [(138059,1,.n 2 [(69029,1,.n 2 [(17257,1,.n 2 [(719,1,.s)])])]),(33343,1,.n 2 [(5557,1,.s)])]),
  (25,.n 2 [(23343906941,1,.n 2 [(1167195347,1,.n 2 [(30715667,1,.n 2 [(808307,1,.n 2 [(8599,1,.s)])])])])]),
  (52,.n 2 [(3211331789,1,.n 2 [(3699691,1,.n 2 [(123323,1,.n 2 [(313,1,.s),(197,1,.s)])])])]),
  (6,.n 2 [(790077839813,1,.n 2 [(197519459953,1,.n 2 [(242329,1,.n 2 [(439,1,.s),(23,1,.s)]),(16981,1,.n 2 [(283,1,.s)])])])]),
  (2,.n 2 [(3002369,1,.n 3 [(2,12,.s)]),(274837,1,.n 2 [(619,1,.s)])]),
  (5,.n 2 [(170802074389,1,.n 2 [(1293955109,1,.n 2 [(263213,1,.n 2 [(2861,1,.s)])])])]),
  (26,.n 2 [(463213313,1,.n 2 [(95233,1,.n 5 [(2,10,.s)])])]),
  (25,.n 2 [(2540339,1,.n 2 [(66851,1,.n 2 [(191,1,.s),(5,2,.s)])]),(48533,1,.n 2 [(1103,1,.s)])]),
  (4,.n 2 [(56473,1,.n 2 [(181,1,.s),(13,1,.s)]),(53653,1,.n 2 [(263,1,.s)])]),
  (24,.n 2 [(150373,1,.n 2 [(4177,1,.s)]),(9941,1,.s)]),
  (1,.n 2 [(17418883,1,.n 2 [(223319,1,.n 2 [(111659,1,.n 2 [(55829,1,.n 2 [(821,1,.s)])])])]),(947,1,.s)]),
  (6,.n 2 [(6584136983,1,.n 2 [(123377,1,.n 2 [(701,1,.s)])])]),
  (34,.n 2 [(7672410612809,1,.n 2 [(959051326601,1,.n 2 [(830923,1,.n 2 [(1753,1,.s)]),(199,1,.s)])])]),
  (9,.n 2 [(5413444961,1,.n 2 [(9349,1,.s),(47,1,.s)])]),
  (22,.n 2 [(537847,1,.n 2 [(5273,1,.s)]),(7109,1,.s)]),
  (17,.n 2 [(10075287997069,1,.n 2 [(3301,1,.s),(1931,1,.s)])]),
  (27,.n 2 [(30225438809,1,.n 2 [(42451459,1,.n 2 [(1010749,1,.n 2 [(84229,1,.n 2 [(7019,1,.s)])])])])]),
  (43,.n 2 [(52851511,1,.n 2 [(3889,1,.s),(151,1,.s)])]),
  (4,.n 2 [(50971639297,1,.n 5 [(4159,1,.s),(2,9,.s)])]),
  (3,.n 2 [(16835743,1,.n 2 [(4049,1,.s),(3,3,.s)]),(2819,1,.s)]),
  (11,.n 2 [(17428966339,1,.n 2 [(1435901,1,.n 2 [(173,1,.s),(83,1,.s)])])]),
  (41,.n 2 [(909252427,1,.n 2 [(151542071,1,.n 2 [(5231,1,.s),(2897,1,.s)])])]),
  (5,.n 2 [(4429351,1,.n 7 [(193,1,.s),(3,3,.s)]),(7451,1,.s)]),
  (18,.n 2 [(3821,1,.s),(1657,1,.s),(103,1,.s)]),
  (22,.n 2 [(1727078797,1,.n 2 [(2524969,1,.n 2 [(35069,1,.n 2 [(797,1,.s)])])])]),
  (6,.n 2 [(69637190201279,1,.n 2 [(4974085014377,1,.n 2 [(691001,1,.n 2 [(691,1,.s),(5,3,.s)]),(2549,1,.s)])])]),
  (1,.n 2 [(215959170503,1,.n 2 [(590921,1,.n 2 [(79,1,.s),(17,1,.s)])])]),
  (20,.n 2 [(432727621,1,.n 2 [(554779,1,.n 2 [(7,2,.s),(37,1,.s)])])])
]

private def chunk5 : List (ℕ × PockCert) := [
  (6,.n 2 [(36097,1,.n 5 [(2,8,.s)]),(5987,1,.s)]),
  (28,.n 2 [(136360106629343,1,.n 2 [(16068831797,1,.n 2 [(744893,1,.n 2 [(2551,1,.s)])])])]),
  (7,.n 2 [(11779367,1,.n 2 [(5889683,1,.n 2 [(2944841,1,.n 2 [(887,1,.s),(83,1,.s)])])]),(1439,1,.s)]),
  (42,.n 2 [(1966399,1,.n 2 [(46819,1,.n 2 [(17,2,.s)])]),(1277,1,.s)]),
  (14,.n 2 [(60588356273,1,.n 2 [(376531,1,.n 2 [(163,1,.s),(11,1,.s)])])]),
  (29,.n 2 [(2201490583,1,.n 2 [(21583241,1,.n 2 [(4057,1,.s),(19,1,.s)])])]),
  (25,.n 2 [(43209809,1,.n 2 [(2700613,1,.n 2 [(75017,1,.n 2 [(9377,1,.s)])])])]),
  (23,.n 2 [(430844807,1,.n 2 [(30774629,1,.n 2 [(6449,1,.s)])])]),
  (27,.n 2 [(117547281191,1,.n 2 [(89107,1,.n 2 [(14851,1,.n 2 [(3,3,.s),(5,2,.s)])]),(131,1,.s)])]),
  (5,.n 2 [(8905679,1,.n 2 [(797,1,.s),(151,1,.s)]),(2851,1,.s)]),
  (13,.n 2 [(2748859,1,.n 2 [(65449,1,.n 2 [(101,1,.s),(3,4,.s)])]),(1987,1,.s)]),
  (54,.n 2 [(33547,1,.n 2 [(5591,1,.s)]),(10253,1,.n 2 [(233,1,.s)])]),
  (12,.n 2 [(61631,1,.n 2 [(6163,1,.s)]),(7559,1,.s)]),
  (36,.n 2 [(2237165023,1,.n 2 [(25301,1,.n 3 [(5,2,.s),(23,1,.s)]),(14737,1,.n 2 [(307,1,.s)])])]),
  (17,.n 2 [(987241922483,1,.n 2 [(493620961241,1,.n 2 [(50023,1,.n 2 [(397,1,.s)]),(547,1,.s)])])]),
  (6,.n 2 [(64379957959,1,.n 2 [(3576664331,1,.n 2 [(1030739,1,.n 2 [(515369,1,.n 2 [(9203,1,.s)])])])])]),
  (2,.n 2 [(7994999,1,.n 2 [(21377,1,.n 2 [(167,1,.s)])]),(8389,1,.s)]),
  (1,.n 2 [(243109,1,.n 2 [(2251,1,.s)]),(2063,1,.s)]),
  (15,.n 2 [(6285497,1,.n 2 [(112241,1,.n 2 [(61,1,.s),(23,1,.s)])]),(11437,1,.n 2 [(953,1,.s)])]),
  (1,.n 2 [(6152039,1,.n 2 [(3076019,1,.n 2 [(1571,1,.s),(89,1,.s)])]),(408769,1,.n 2 [(2129,1,.s)])]),
  (14,.n 2 [(2327219907097,1,.n 2 [(314851,1,.n 2 [(2099,1,.s)]),(43997,1,.n 2 [(647,1,.s)])])]),
  (8,.n 2 [(14608021,1,.n 2 [(34781,1,.n 2 [(47,1,.s),(37,1,.s)])]),(1997,1,.s)]),
  (28,.n 2 [(63184739,1,.n 2 [(31592369,1,.n 2 [(68087,1,.n 2 [(577,1,.s)])])])]),
  (44,.n 2 [(1189938984797,1,.n 2 [(4147921,1,.n 11 [(823,1,.s),(2,4,.s)])])]),
  (1,.n 2 [(2044883327,1,.n 2 [(1022441663,1,.n 2 [(46474621,1,.n 2 [(774577,1,.n 2 [(163,1,.s),(3,3,.s)])])])])]),
  (6,.n 2 [(74194053079,1,.n 2 [(13847341,1,.n 2 [(433,1,.s),(41,1,.s)])])]),
  (40,.n 2 [(991593973,1,.n 2 [(27544277,1,.n 2 [(6886069,1,.n 2 [(7,4,.s),(239,1,.s)])])])]),
  (15,.n 2 [(147131051,1,.n 2 [(267511,1,.n 2 [(241,1,.s),(37,1,.s)])])]),
  (6,.n 2 [(463048594003087,1,.n 2 [(825778333,1,.n 2 [(12379,1,.n 2 [(2063,1,.s)]),(109,1,.s)])])]),
  (2,.n 2 [(68023376563,1,.n 2 [(460657,1,.n 5 [(457,1,.s),(2,4,.s)])])]),
  (12,.n 2 [(403039363,1,.n 2 [(321403,1,.n 2 [(137,1,.s),(23,1,.s)])])]),
  (11,.n 2 [(479557461419,1,.n 2 [(4167673,1,.n 2 [(823,1,.s),(211,1,.s)])])]),
  (1,.n 2 [(29721031,1,.n 2 [(149,1,.s),(109,1,.s)]),(809,1,.s)]),
  (29,.n 2 [(65163768431,1,.n 2 [(754123,1,.n 2 [(125687,1,.n 2 [(197,1,.s),(29,1,.s)])])])]),
  (3,.n 2 [(553549,1,.n 2 [(283,1,.s),(163,1,.s)]),(13693,1,.n 2 [(163,1,.s)])]),
  (99,.n 2 [(213295667693,1,.n 2 [(489210247,1,.n 2 [(24419,1,.n 2 [(421,1,.s)])])]),(104717,1,.n 2 [(557,1,.s)])]),
  (21,.n 2 [(4527044213,1,.n 2 [(411101,1,.n 2 [(4111,1,.s)])])]),
  (18,.n 2 [(396783093151,1,.n 2 [(22859,1,.n 2 [(1039,1,.s)]),(2269,1,.s)])]),
  (33,.n 2 [(481321015959551,1,.n 2 [(740493870707,1,.n 2 [(1589042641,1,.n 2 [(4967,1,.s),(43,1,.s)])])])]),
  (6,.n 2 [(267291613,1,.n 2 [(1451,1,.s),(43,1,.s)])]),
  (6,.n 2 [(486967799158277,1,.n 2 [(84731,1,.n 2 [(229,1,.s),(37,1,.s)]),(2857,1,.s)])]),
  (15,.n 2 [(734572339,1,.n 2 [(26737,1,.n 2 [(557,1,.s)]),(241,1,.s)])]),
  (11,.n 2 [(3083129067721,1,.n 2 [(1976364787,1,.n 2 [(27397,1,.n 2 [(761,1,.s)]),(1093,1,.s)])])]),
  (5,.n 2 [(217986609823,1,.n 2 [(56153171,1,.n 2 [(617,1,.s),(479,1,.s)])])]),
  (10,.n 2 [(15817,1,.n 2 [(659,1,.s)]),(937,1,.s),(499,1,.s)]),
  (26,.n 2 [(157901,1,.n 2 [(1579,1,.s)]),(6217,1,.s)]),
  (13,.n 2 [(101489,1,.n 2 [(6343,1,.s)]),(4801,1,.s)]),
  (46,.n 2 [(223589150563453,1,.n 2 [(4605493,1,.n 2 [(383791,1,.n 2 [(1163,1,.s)])]),(4045697,1,.n 2 [(31607,1,.n 2 [(15803,1,.n 2 [(7901,1,.s)])])])])]),
  (5,.n 2 [(3701839,1,.n 2 [(1663,1,.s),(53,1,.s)]),(761,1,.s)]),
  (2,.n 2 [(323717120057,1,.n 2 [(257263,1,.n 2 [(809,1,.s)]),(181,1,.s)])]),
  (27,.n 2 [(1647961709,1,.n 2 [(591091,1,.n 2 [(61,1,.s),(19,1,.s)])])]),
  (25,.n 2 [(2551397,1,.n 2 [(569,1,.s),(59,1,.s)]),(809,1,.s)]),
  (8,.n 2 [(45276135177619,1,.n 2 [(2515340843201,1,.n 2 [(50712517,1,.n 2 [(839,1,.s),(73,1,.s)])])])]),
  (19,.n 2 [(109363,1,.n 2 [(1657,1,.s)]),(57047,1,.n 2 [(2593,1,.s)])]),
  (14,.n 2 [(72430469,1,.n 2 [(1646147,1,.n 2 [(131,1,.s),(103,1,.s)])])]),
  (9,.n 2 [(2293310636229083,1,.n 2 [(2509092599813,1,.n 2 [(627273149953,1,.n 2 [(408380957,1,.n 2 [(322067,1,.n 2 [(161033,1,.n 2 [(20129,1,.n 3 [(37,1,.s),(2,5,.s)])])])])])])])]),
  (5,.n 2 [(11331871,1,.n 2 [(1493,1,.s),(23,1,.s)]),(521,1,.s)]),
  (31,.n 2 [(313381,1,.n 2 [(1741,1,.s)]),(92173,1,.n 2 [(7681,1,.s)])]),
  (25,.n 2 [(70335810841873,1,.n 2 [(5701,1,.s),(1823,1,.s)])]),
  (6,.n 2 [(19695796261,1,.n 2 [(46894753,1,.n 2 [(162829,1,.n 2 [(4523,1,.s)])])])]),
  (14,.n 2 [(109205268392239,1,.n 2 [(181267397,1,.n 2 [(823,1,.s),(79,1,.s)])])]),
  (44,.n 2 [(330557329,1,.n 2 [(4423,1,.s),(173,1,.s)])]),
  (4,.n 2 [(18280679006489,1,.n 2 [(99754873,1,.n 3 [(5879,1,.s),(101,1,.s)])])]),
  (15,.n 2 [(6276369067,1,.n 2 [(48593,1,.n 2 [(3037,1,.s)]),(103,1,.s)])]),
  (5,.n 2 [(1210528421,1,.n 2 [(60526421,1,.n 2 [(3026321,1,.n 2 [(181,1,.s),(19,1,.s)])])])]),
  (41,.n 2 [(85855152533,1,.n 2 [(96250171,1,.n 2 [(139493,1,.n 2 [(811,1,.s)])])])]),
  (7,.n 2 [(824201867383,1,.n 2 [(137366977897,1,.n 2 [(255713,1,.n 2 [(131,1,.s),(61,1,.s)]),(829,1,.s)])])]),
  (14,.n 2 [(486713,1,.n 2 [(733,1,.s)]),(1103,1,.s)]),
  (30,.n 2 [(2112893,1,.n 2 [(528223,1,.n 2 [(88037,1,.n 2 [(1693,1,.s)])])]),(3907,1,.s)]),
  (5,.n 2 [(1490284255210501,1,.n 2 [(23901721,1,.n 2 [(199181,1,.n 2 [(433,1,.s),(23,1,.s)])]),(211,1,.s)])]),
  (50,.n 2 [(360749,1,.n 2 [(90187,1,.n 2 [(15031,1,.n 2 [(167,1,.s)])])]),(54949,1,.n 2 [(241,1,.s)])]),
  (25,.n 2 [(21764651,1,.n 2 [(2063,1,.s),(211,1,.s)]),(9578963,1,.n 2 [(2819,1,.s),(1699,1,.s)])]),
  (6,.n 2 [(10623475463,1,.n 2 [(151379,1,.n 2 [(75689,1,.n 2 [(9461,1,.s)])])])]),
  (4,.n 2 [(20199811,1,.n 2 [(673327,1,.n 3 [(337,1,.s),(37,1,.s)])]),(983,1,.s)]),
  (15,.n 2 [(48285384724429,1,.n 2 [(173386567,1,.n 2 [(9632587,1,.n 2 [(1605431,1,.n 2 [(4339,1,.s)])])])])]),
  (29,.n 2 [(1067152584767,1,.n 2 [(615949,1,.n 2 [(51329,1,.n 2 [(401,1,.s)])]),(359,1,.s)])]),
  (3,.n 2 [(347112121849,1,.n 2 [(28843,1,.n 2 [(23,1,.s),(19,1,.s)]),(17291,1,.n 2 [(19,1,.s),(13,1,.s)])])]),
  (10,.n 2 [(820652405497,1,.n 2 [(1769227,1,.n 2 [(1979,1,.s)])])]),
  (18,.n 2 [(5631966763739,1,.n 2 [(9811788787,1,.n 2 [(545099377,1,.n 2 [(521,1,.s),(307,1,.s)])])])]),
  (17,.n 2 [(2232980548459,1,.n 2 [(83127859,1,.n 2 [(1723,1,.s),(43,1,.s)])])]),
  (14,.n 2 [(23359372294561,1,.n 2 [(6663749,1,.n 2 [(18307,1,.n 11 [(113,1,.s),(3,4,.s)])])])]),
  (4,.n 2 [(2185826933,1,.n 2 [(283579,1,.n 2 [(313,1,.s),(151,1,.s)])])]),
  (44,.n 2 [(35202460333,1,.n 2 [(3821,1,.s),(809,1,.s)])]),
  (2,.n 2 [(123296911,1,.n 2 [(8689,1,.s),(43,1,.s)]),(22494793,1,.n 2 [(4129,1,.s),(227,1,.s)])]),
  (38,.n 2 [(109211813103919,1,.n 2 [(2285401,1,.n 2 [(293,1,.s),(5,2,.s)]),(7247,1,.s)])]),
  (31,.n 2 [(638707020947,1,.n 2 [(319353510473,1,.n 2 [(39887,1,.n 2 [(7,2,.s),(37,1,.s)]),(3463,1,.s)])])]),
  (9,.n 2 [(750319027,1,.n 2 [(79601,1,.n 2 [(199,1,.s),(5,2,.s)])])]),
  (23,.n 2 [(1490284256608597,1,.n 2 [(121874734757,1,.n 2 [(86017,1,.n 5 [(2,12,.s)]),(181,1,.s)])])]),
  (55,.n 2 [(15316336521721,1,.n 2 [(1286953,1,.n 2 [(53623,1,.n 2 [(331,1,.s)])]),(2543,1,.s)])]),
  (2,.n 2 [(10338523874440193,1,.n 2 [(1210817,1,.n 2 [(18919,1,.n 2 [(1051,1,.s)])]),(268979,1,.n 2 [(134489,1,.n 2 [(16811,1,.n 2 [(41,2,.s)])])])])]),
  (5,.n 2 [(6994766107403,1,.n 2 [(3497383053701,1,.n 3 [(32369,1,.n 2 [(17,2,.s)]),(19,2,.s)])])]),
  (17,.n 2 [(232523,1,.n 2 [(211,1,.s),(29,1,.s)]),(36791,1,.n 2 [(283,1,.s)])]),
  (22,.n 2 [(10421775743,1,.n 2 [(904511,1,.n 2 [(3119,1,.s)])])]),
  (26,.n 2 [(6681359,1,.n 2 [(3340679,1,.n 2 [(151849,1,.n 5 [(37,1,.s),(3,3,.s)])])]),(74843,1,.n 2 [(1627,1,.s)])]),
  (10,.n 2 [(18553,1,.n 2 [(773,1,.s)]),(8389,1,.s)]),
  (34,.n 2 [(3345709,1,.n 2 [(278809,1,.n 2 [(11617,1,.n 2 [(11,2,.s)])])]),(692389,1,.n 2 [(2137,1,.s)])]),
  (5,.n 2 [(1279524681203,1,.n 2 [(1024313,1,.n 2 [(2099,1,.s)]),(624577,1,.n 2 [(3253,1,.s)])])]),
  (2,.n 2 [(2213401,1,.n 2 [(31,1,.s),(5,2,.s),(17,1,.s)]),(1380233,1,.n 2 [(503,1,.s),(7,3,.s)])]),
  (8,.n 2 [(177224142173983,1,.n 2 [(180668773,1,.n 2 [(72733,1,.n 2 [(29,1,.s),(19,1,.s)])])])]),
  (3,.n 2 [(198212511527,1,.n 2 [(8677,1,.s),(4793,1,.s)])])
]

private def chunk6 : List (ℕ × PockCert) := [
  (15,.n 2 [(154232069,1,.n 2 [(1243807,1,.n 2 [(207301,1,.n 2 [(691,1,.s)])])])]),
  (1,.n 2 [(41367871,1,.n 2 [(1097,1,.s),(419,1,.s)]),(4026301,1,.n 2 [(13421,1,.n 2 [(61,1,.s),(11,1,.s)])])]),
  (12,.n 2 [(2303913848262163,1,.n 2 [(27883642537,1,.n 2 [(1097,1,.s),(719,1,.s)])])]),
  (2,.n 2 [(5696279077456811,1,.n 2 [(13957021237,1,.n 2 [(1163085103,1,.n 2 [(5309,1,.s),(4057,1,.s)])])])]),
  (46,.n 2 [(26708573,1,.n 2 [(397,1,.s),(139,1,.s)]),(673,1,.s)]),
  (2,.n 2 [(17903749,1,.n 2 [(1491979,1,.n 2 [(1489,1,.s)])]),(35089,1,.n 2 [(43,1,.s),(17,1,.s)])]),
  (14,.n 2 [(12379152392138813,1,.n 2 [(7247747302189,1,.n 2 [(603978941849,1,.n 2 [(463319,1,.n 2 [(13627,1,.n 2 [(757,1,.s)])]),(3467,1,.s)])])])]),
  (23,.n 2 [(189389,1,.n 2 [(419,1,.s),(113,1,.s)]),(17891,1,.n 2 [(1789,1,.s)])]),
  (223,.n 2 [(62431449147324673269129983997664687,1,.n 2 [(266801064732156723372350358964379,1,.n 2 [(10261579412775258591244244575553,1,.n 2 [(10445159113604627,1,.n 2 [(8056912883,1,.n 2 [(71443,1,.n 5 [(3,6,.s)]),(499,1,.s)])])])])])]),
  (10,.n 2 [(38175586703,1,.n 2 [(461381,1,.n 2 [(59,1,.s),(23,1,.s)])])]),
  (11,.n 2 [(405599933,1,.n 2 [(101399983,1,.n 2 [(4129,1,.s),(4093,1,.s)])])]),
  (28,.n 2 [(9366960593,1,.n 2 [(53221367,1,.n 2 [(19993,1,.n 2 [(7,2,.s),(17,1,.s)])])])]),
  (11,.n 2 [(9329501,1,.n 2 [(397,1,.s),(5,3,.s)]),(2621,1,.s)]),
  (18,.n 2 [(54116683,1,.n 2 [(9019447,1,.n 2 [(1503241,1,.n 2 [(12527,1,.n 2 [(6263,1,.s)])])])]),(13729,1,.n 17 [(2,5,.s),(13,1,.s)])]),
  (34,.n 2 [(4673292842243,1,.n 2 [(26198231,1,.n 2 [(5147,1,.s)])])]),
  (8,.n 2 [(133832099161,1,.n 2 [(28307,1,.n 2 [(14153,1,.n 2 [(61,1,.s),(29,1,.s)])]),(571,1,.s)])]),
  (4,.n 2 [(1325730500629,1,.n 2 [(10961161,1,.n 2 [(13049,1,.n 2 [(233,1,.s)])])])]),
  (1,.n 2 [(37887619613581,1,.n 2 [(1007113759,1,.n 2 [(17749,1,.n 2 [(29,1,.s),(17,1,.s)]),(193,1,.s)])])]),
  (26,.n 2 [(12379152425685053,1,.n 2 [(108421,1,.n 2 [(139,1,.s),(13,1,.s)]),(3877,1,.s)])]),
  (34,.n 2 [(5045645141,1,.n 2 [(252282257,1,.n 2 [(162553,1,.n 2 [(521,1,.s)])])])]),
  (10,.n 2 [(2308562232773,1,.n 2 [(87511,1,.n 2 [(2917,1,.s)]),(6287,1,.s)])]),
  (12,.n 2 [(22715982603387119,1,.n 2 [(9577081,1,.n 2 [(719,1,.s),(37,1,.s)]),(356893,1,.n 2 [(29741,1,.n 2 [(1487,1,.s)])])])]),
  (52,.n 2 [(284341,1,.n 2 [(677,1,.s)]),(661,1,.s)]),
  (27,.n 2 [(840619265333587,1,.n 2 [(809845149647,1,.n 2 [(255137,1,.n 3 [(67,1,.s),(2,5,.s)]),(9391,1,.s)])])]),
  (65,.n 2 [(7315013593,1,.n 2 [(21493,1,.n 2 [(199,1,.s)]),(163,1,.s)])]),
  (14,.n 2 [(92365553053841,1,.n 2 [(5449,1,.s),(311,1,.s),(257,1,.s)])]),
  (4,.n 2 [(59038999639,1,.n 2 [(152539,1,.n 2 [(25423,1,.n 2 [(223,1,.s)])]),(257,1,.s)])]),
  (9,.n 2 [(41354751856837,1,.n 2 [(3041685191,1,.n 2 [(304168519,1,.n 2 [(22501,1,.n 2 [(5,4,.s)])])])])]),
  (3,.n 2 [(721208011,1,.n 2 [(1045229,1,.n 2 [(809,1,.s),(19,1,.s)])])]),
  (12,.n 2 [(723609547673,1,.n 2 [(1271507,1,.n 2 [(1801,1,.s)])])]),
  (44,.n 2 [(74220090647,1,.n 2 [(22129,1,.n 2 [(461,1,.s)]),(9923,1,.s)])]),
  (27,.n 2 [(7628081,1,.n 2 [(983,1,.s),(97,1,.s)]),(5602561,1,.n 7 [(1459,1,.s),(2,8,.s)])]),
  (40,.n 2 [(1768528878277787,1,.n 2 [(187225161791,1,.n 2 [(21023,1,.n 2 [(457,1,.s)]),(149,1,.s)])])]),
  (4,.n 2 [(29133499,1,.n 2 [(3079,1,.s),(83,1,.s)]),(33829,1,.n 2 [(2819,1,.s)])]),
  (7,.n 2 [(33390909527,1,.n 2 [(27917,1,.n 2 [(997,1,.s)]),(257,1,.s)])]),
  (26,.n 2 [(226451034631,1,.n 2 [(2516122607,1,.n 2 [(1258061303,1,.n 2 [(902483,1,.n 2 [(9209,1,.s)])])])])]),
  (2,.n 2 [(54662043555573761,1,.n 2 [(340049063,1,.n 2 [(10001443,1,.n 2 [(151537,1,.n 5 [(41,1,.s),(2,4,.s)])])])])]),
  (8,.n 2 [(80170368283,1,.n 2 [(153583081,1,.n 2 [(9623,1,.s),(19,1,.s)])])]),
  (53,.n 2 [(12585528103,1,.n 2 [(56893,1,.n 2 [(431,1,.s)]),(229,1,.s)])]),
  (22,.n 2 [(58416359,1,.n 2 [(29179,1,.n 2 [(1621,1,.s)])]),(57331649,1,.n 3 [(71,1,.s),(2,6,.s),(37,1,.s)])]),
  (27,.n 2 [(387691485157,1,.n 2 [(1997,1,.s),(499,1,.s)])]),
  (21,.n 2 [(35855357029,1,.n 2 [(45263,1,.n 2 [(61,1,.s),(53,1,.s)]),(263,1,.s)])]),
  (15,.n 2 [(8271721,1,.n 3 [(3,5,.s),(37,1,.s)]),(3189581,1,.n 2 [(1579,1,.s),(101,1,.s)])]),
  (25,.n 2 [(3841091,1,.n 2 [(34919,1,.n 2 [(79,1,.s),(17,1,.s)])]),(65419,1,.n 2 [(10903,1,.n 2 [(79,1,.s),(23,1,.s)])])]),
  (4,.n 2 [(1538091227,1,.n 2 [(35089,1,.n 2 [(43,1,.s),(17,1,.s)]),(101,1,.s)])]),
  (13,.n 2 [(173712593,1,.n 2 [(18433,1,.n 5 [(2,11,.s)])]),(443,1,.s)]),
  (27,.n 2 [(46803702523,1,.n 2 [(87647383,1,.n 2 [(29873,1,.n 2 [(1867,1,.s)])])])]),
  (40,.n 2 [(246496099,1,.n 2 [(2447,1,.s),(163,1,.s)])]),
  (36,.n 2 [(25427723003,1,.n 2 [(50252417,1,.n 2 [(20663,1,.n 2 [(10331,1,.n 2 [(1033,1,.s)])])])])]),
  (23,.n 2 [(1564537823,1,.n 2 [(6257,1,.s),(109,1,.s)])]),
  (13,.n 2 [(28616866473529,1,.n 2 [(401711,1,.n 2 [(17,2,.s),(139,1,.s)]),(329803,1,.n 2 [(263,1,.s),(19,1,.s)])])]),
  (5,.n 2 [(284621950276913,1,.n 2 [(821922649,1,.n 2 [(1607,1,.s),(211,1,.s)])])]),
  (41,.n 2 [(17744557,1,.n 2 [(349,1,.s),(223,1,.s)]),(633883,1,.n 2 [(3643,1,.s)])]),
  (47,.n 2 [(38695028573,1,.n 2 [(41518271,1,.n 2 [(233,1,.s),(173,1,.s)])])]),
  (9,.n 2 [(18554176709,1,.n 2 [(4638544177,1,.n 2 [(726589,1,.n 2 [(20183,1,.n 2 [(10091,1,.n 2 [(1009,1,.s)])])])])])]),
  (18,.n 2 [(842607735055673,1,.n 2 [(3075480097,1,.n 2 [(36781,1,.n 2 [(613,1,.s)]),(67,1,.s)])])]),
  (39,.n 2 [(201959347039,1,.n 2 [(5279,1,.s),(2593,1,.s)])]),
  (52,.n 2 [(21958792129272959,1,.n 2 [(4144496129,1,.n 2 [(8094719,1,.n 2 [(4047359,1,.n 2 [(6151,1,.s)])])])])]),
  (6,.n 2 [(2262459226504363,1,.n 2 [(374458697,1,.n 2 [(85571,1,.n 2 [(199,1,.s),(43,1,.s)])])])]),
  (24,.n 2 [(51341772269,1,.n 2 [(572321,1,.n 2 [(73,1,.s),(7,2,.s)])])]),
  (36,.n 2 [(163646299,1,.n 2 [(57179,1,.n 2 [(113,1,.s),(23,1,.s)])]),(13087313,1,.n 2 [(16693,1,.n 2 [(107,1,.s),(13,1,.s)])])]),
  (2,.n 2 [(24043619722189,1,.n 2 [(182148634259,1,.n 2 [(91074317129,1,.n 2 [(35731,1,.n 2 [(397,1,.s)]),(409,1,.s)])])])]),
  (5,.n 2 [(10145454817469,1,.n 2 [(21701879,1,.n 2 [(13513,1,.n 2 [(563,1,.s)])])])]),
  (42,.n 2 [(1404125340487,1,.n 2 [(45949517,1,.n 2 [(216743,1,.n 2 [(353,1,.s),(307,1,.s)])])])]),
  (27,.n 2 [(1213939,1,.n 2 [(6131,1,.s)]),(206083,1,.n 2 [(107,2,.s)])]),
  (23,.n 2 [(2671898676578669,1,.n 2 [(143669,1,.n 2 [(733,1,.s)]),(24943,1,.n 2 [(4157,1,.s)])])]),
  (47,.n 2 [(2699852699,1,.n 2 [(62761,1,.n 2 [(523,1,.s)])])]),
  (9,.n 2 [(862304189746199,1,.n 2 [(316790664859,1,.n 2 [(43888981,1,.n 2 [(731483,1,.n 2 [(6199,1,.s)])])])])]),
  (1,.n 2 [(958960172243,1,.n 2 [(2678659699,1,.n 2 [(3121981,1,.n 2 [(853,1,.s),(61,1,.s)])])])]),
  (29,.n 2 [(129208086182599,1,.n 2 [(1253347,1,.n 2 [(208891,1,.n 2 [(211,1,.s),(11,1,.s)])]),(1559,1,.s)])]),
  (9,.n 2 [(78257459471227,1,.n 2 [(100494733,1,.n 2 [(644197,1,.n 2 [(7669,1,.s)])])])]),
  (21,.n 2 [(2884351,1,.n 2 [(67,1,.s),(41,1,.s)]),(28289,1,.n 3 [(2,7,.s),(17,1,.s)])]),
  (4,.n 2 [(108554438053,1,.n 2 [(3015401057,1,.n 2 [(932983,1,.n 2 [(1187,1,.s)])])])]),
  (21,.n 2 [(1529768232743,1,.n 2 [(18865997,1,.n 2 [(199,1,.s),(173,1,.s)])])]),
  (12,.n 2 [(274563071,1,.n 2 [(1873,1,.s),(137,1,.s)]),(260992943,1,.n 2 [(1096609,1,.n 2 [(11423,1,.n 2 [(5711,1,.s)])])])]),
  (20,.n 2 [(23810769429301,1,.n 2 [(27917,1,.n 2 [(997,1,.s)]),(3659,1,.s)])]),
  (1,.n 2 [(1274831573597,1,.n 2 [(528659,1,.n 2 [(20333,1,.n 3 [(23,1,.s),(17,1,.s)])]),(1213,1,.s)])]),
  (5,.n 2 [(20333,1,.n 3 [(23,1,.s),(17,1,.s)]),(2969,1,.s),(2749,1,.s)]),
  (1,.n 2 [(4497323179,1,.n 2 [(749553863,1,.n 2 [(1555091,1,.n 2 [(155509,1,.n 2 [(12959,1,.n 2 [(31,1,.s),(19,1,.s)])])])])])]),
  (13,.n 2 [(220439339,1,.n 2 [(2249381,1,.n 2 [(16067,1,.n 2 [(277,1,.s)])])]),(2024249,1,.n 2 [(631,1,.s),(401,1,.s)])]),
  (28,.n 2 [(941658059,1,.n 2 [(2377,1,.s),(1637,1,.s)])]),
  (35,.n 2 [(65217743,1,.n 2 [(1417777,1,.n 2 [(29537,1,.n 3 [(71,1,.s),(2,5,.s)])])]),(21323,1,.n 2 [(1523,1,.s)])]),
  (5,.n 2 [(688249,1,.n 2 [(11,2,.s),(79,1,.s)]),(287857,1,.n 2 [(1999,1,.s)])]),
  (14,.n 2 [(754391084102921,1,.n 2 [(19237741,1,.n 2 [(3863,1,.s),(83,1,.s)]),(89123,1,.n 2 [(4051,1,.s)])])]),
  (24,.n 2 [(29553012037,1,.n 2 [(820917001,1,.n 3 [(1721,1,.s),(5,3,.s)])])]),
  (43,.n 2 [(11913912523,1,.n 2 [(147709,1,.n 2 [(373,1,.s),(11,1,.s)])])]),
  (38,.n 2 [(251323,1,.n 2 [(41887,1,.n 2 [(179,1,.s),(13,1,.s)])]),(13963,1,.n 2 [(179,1,.s)])]),
  (19,.n 2 [(34202143,1,.n 2 [(587,1,.s),(83,1,.s)]),(8665201,1,.n 2 [(83,1,.s),(29,1,.s),(5,2,.s)])]),
  (1,.n 3 [(361607231,1,.n 2 [(199783,1,.n 2 [(1009,1,.s)])]),(2,12,.s)]),
  (8,.n 2 [(35876983,1,.n 2 [(192887,1,.n 2 [(96443,1,.n 2 [(48221,1,.n 2 [(2411,1,.s)])])])]),(2843,1,.s)]),
  (1,.n 2 [(290447,1,.n 2 [(11171,1,.n 2 [(1117,1,.s)])]),(3571,1,.s)]),
  (20,.n 2 [(15407616874327,1,.n 2 [(430057,1,.n 2 [(181,1,.s),(3,3,.s)]),(9463,1,.s)])]),
  (10,.n 2 [(5371915610263,1,.n 2 [(895319268377,1,.n 2 [(3923,1,.s),(1307,1,.s)])])]),
  (13,.n 2 [(896535003961151,1,.n 2 [(1564243,1,.n 2 [(4919,1,.s)]),(34631,1,.n 2 [(3463,1,.s)])])]),
  (33,.n 2 [(107376517487627,1,.n 2 [(28553347,1,.n 2 [(33751,1,.n 2 [(5,4,.s)])])])]),
  (49,.n 2 [(5203592899,1,.n 2 [(403567,1,.n 2 [(67261,1,.n 2 [(59,1,.s),(19,1,.s)])])])]),
  (1,.n 2 [(102666559,1,.n 2 [(17111093,1,.n 2 [(11287,1,.n 3 [(3,3,.s),(19,1,.s)])])]),(23690461,1,.n 2 [(17167,1,.n 2 [(2861,1,.s)])])]),
  (34,.n 2 [(498482863,1,.n 2 [(83080477,1,.n 2 [(79579,1,.n 2 [(4421,1,.s)])])]),(99156347,1,.n 2 [(1483,1,.s),(331,1,.s)])]),
  (7,.n 2 [(782134060369,1,.n 2 [(617191,1,.n 2 [(2939,1,.s)]),(1553,1,.s)])]),
  (2,.n 2 [(6743619598378381,1,.n 2 [(112393659972973,1,.n 2 [(68619917,1,.n 2 [(13757,1,.n 2 [(181,1,.s)])])])])])
]

private def chunk7 : List (ℕ × PockCert) := [
  (32,.n 2 [(929875604638027,1,.n 2 [(154979267439671,1,.n 2 [(15497926743967,1,.n 2 [(36091883,1,.n 2 [(9463,1,.s)])])])])]),
  (2,.n 2 [(37346707,1,.n 2 [(2074817,1,.n 2 [(1907,1,.s)])]),(1744609,1,.n 7 [(1069,1,.s),(2,5,.s)])]),
  (45,.n 2 [(372839,1,.n 2 [(186419,1,.n 2 [(1123,1,.s)])]),(218887,1,.n 2 [(191,2,.s)])]),
  (25,.n 2 [(44959498403879,1,.n 2 [(402163787,1,.n 2 [(380117,1,.n 2 [(163,1,.s),(53,1,.s)])])])]),
  (36,.n 2 [(4506321063816457,1,.n 2 [(187763377659019,1,.n 2 [(4470556610929,1,.n 2 [(93136596061,1,.n 2 [(16417,1,.n 5 [(2,5,.s),(3,3,.s)]),(4111,1,.s)])])])])]),
  (1,.n 2 [(67315440923177,1,.n 2 [(142617459583,1,.n 2 [(609476323,1,.n 2 [(1116257,1,.n 2 [(34883,1,.n 2 [(163,1,.s),(107,1,.s)])])])])])]),
  (8,.n 2 [(281797369765607,1,.n 2 [(140898684882803,1,.n 2 [(454609,1,.n 17 [(41,1,.s),(2,4,.s),(11,1,.s)]),(22613,1,.n 2 [(5653,1,.s)])])])]),
  (2,.n 2 [(4237752713,1,.n 2 [(93739,1,.n 2 [(919,1,.s)])])]),
  (43,.n 2 [(28612582333,1,.n 2 [(1481,1,.s),(821,1,.s)])]),
  (10,.n 2 [(733430710319117,1,.n 2 [(34024434511,1,.n 2 [(103104347,1,.n 2 [(316271,1,.n 2 [(31627,1,.n 2 [(251,1,.s)])])])])])]),
  (12,.n 2 [(160342703396631023,1,.n 2 [(6724092233357,1,.n 2 [(54226550269,1,.n 2 [(12448703,1,.n 2 [(18919,1,.n 2 [(1051,1,.s)])])])])])]),
  (14,.n 2 [(101316201671,1,.n 2 [(5857,1,.s),(1361,1,.s)])]),
  (7,.n 2 [(146129450822713,1,.n 2 [(493934219,1,.n 2 [(4943,1,.s),(2939,1,.s)])])]),
  (3,.n 2 [(3205233947,1,.n 2 [(62507,1,.n 2 [(31253,1,.n 2 [(601,1,.s)])])])]),
  (13,.n 2 [(323020216323227,1,.n 2 [(422203393,1,.n 5 [(2,12,.s),(881,1,.s)])])]),
  (18,.n 2 [(51701083587582151,1,.n 2 [(344673890583881,1,.n 2 [(27367,1,.n 2 [(4561,1,.s)]),(11,3,.s)])])]),
  (49,.n 2 [(42130469,1,.n 2 [(1123,1,.s),(113,1,.s)]),(4093,1,.s)]),
  (2,.n 2 [(112152809597,1,.n 2 [(414013,1,.n 2 [(34501,1,.n 2 [(5,3,.s),(23,1,.s)])])])]),
  (41,.n 2 [(313340659,1,.n 2 [(52223443,1,.n 2 [(1471,1,.s),(97,1,.s)])]),(152077249,1,.n 2 [(3181,1,.s),(83,1,.s)])]),
  (5,.n 2 [(1536690642531029,1,.n 2 [(423224891,1,.n 2 [(3847499,1,.n 2 [(1923749,1,.n 2 [(480937,1,.n 2 [(691,1,.s),(29,1,.s)])])])])])]),
  (23,.n 2 [(6374106195784967,1,.n 2 [(3187053097892483,1,.n 2 [(204980519,1,.n 2 [(3779,1,.s),(733,1,.s)])])])]),
  (4,.n 2 [(735461,1,.n 2 [(3343,1,.s)]),(75079,1,.n 2 [(97,1,.s),(43,1,.s)])]),
  (41,.n 2 [(239574941,1,.n 2 [(1088977,1,.n 2 [(463,1,.s),(7,2,.s)])]),(7688017,1,.n 2 [(263,1,.s),(29,1,.s)])]),
  (23,.n 2 [(171346763755492421,1,.n 2 [(17291479,1,.n 2 [(14629,1,.n 2 [(53,1,.s),(23,1,.s)])]),(589139,1,.n 2 [(439,1,.s),(61,1,.s)])])]),
  (5,.n 2 [(23349253,1,.n 2 [(102409,1,.n 2 [(251,1,.s),(17,1,.s)])]),(870461,1,.n 2 [(613,1,.s),(71,1,.s)])]),
  (19,.n 2 [(6084033363763,1,.n 2 [(3239634379,1,.n 2 [(32869,1,.n 2 [(83,1,.s),(11,1,.s)]),(16427,1,.n 2 [(191,1,.s)])])])]),
  (5,.n 2 [(1493202407,1,.n 2 [(746601203,1,.n 2 [(373300601,1,.n 2 [(509,1,.s),(193,1,.s)])])])]),
  (59,.n 2 [(22268867,1,.n 2 [(156823,1,.n 2 [(443,1,.s)])]),(118259,1,.n 2 [(8447,1,.s)])]),
  (18,.n 2 [(3095055737,1,.n 2 [(9931,1,.s),(239,1,.s)])]),
  (39,.n 2 [(2729792197036873,1,.n 2 [(2210353,1,.n 2 [(46049,1,.n 2 [(1439,1,.s)])]),(1559347,1,.n 2 [(887,1,.s),(293,1,.s)])])]),
  (6,.n 2 [(46608146539,1,.n 2 [(250581433,1,.n 2 [(336803,1,.n 2 [(3583,1,.s)])])])]),
  (1,.n 2 [(29858465007907,1,.n 2 [(4976410834651,1,.n 2 [(10609553,1,.n 2 [(663097,1,.n 2 [(3947,1,.s)])])])])]),
  (57,.n 2 [(4102577,1,.n 2 [(15083,1,.n 2 [(7541,1,.s)])]),(251567,1,.n 2 [(151,1,.s),(7,2,.s)])]),
  (29,.n 2 [(22116377,1,.n 2 [(2713,1,.s),(1019,1,.s)]),(537133,1,.n 2 [(2633,1,.s)])]),
  (59,.n 2 [(105747683,1,.n 2 [(52873841,1,.n 2 [(660923,1,.n 2 [(1193,1,.s)])])]),(6047,1,.s)]),
  (114,.n 2 [(143424540834343798121,1,.n 2 [(1632481,1,.n 13 [(179,1,.s),(2,5,.s)]),(89153,1,.n 3 [(199,1,.s),(2,6,.s)])])]),
  (20,.n 2 [(31333511358367,1,.n 2 [(181001,1,.n 2 [(181,1,.s),(5,3,.s)]),(7321,1,.s)])]),
  (65,.n 2 [(5015083,1,.n 2 [(835847,1,.n 2 [(37993,1,.n 2 [(1583,1,.s)])])]),(28439,1,.n 2 [(241,1,.s)])]),
  (18,.n 2 [(240184151,1,.n 2 [(117163,1,.n 2 [(283,1,.s),(23,1,.s)])]),(779021,1,.n 2 [(3541,1,.s)])]),
  (2,.n 2 [(158479948631,1,.n 2 [(299018771,1,.n 2 [(1601,1,.s),(983,1,.s)])])]),
  (3,.n 2 [(7256346711488807,1,.n 2 [(12352099,1,.n 2 [(109,1,.s),(101,1,.s)]),(174943,1,.n 2 [(9719,1,.s)])])]),
  (19,.n 2 [(7732757620043,1,.n 2 [(42487679231,1,.n 2 [(4248767923,1,.n 2 [(982147,1,.n 2 [(647,1,.s),(23,1,.s)])])])])]),
  (18,.n 2 [(701054839,1,.n 2 [(1997,1,.s),(197,1,.s)]),(185543,1,.n 2 [(457,1,.s)])]),
  (11,.n 2 [(5153315910689119,1,.n 2 [(2155009,1,.n 7 [(2,9,.s),(61,1,.s)]),(4877,1,.s)])]),
  (7,.n 2 [(514247,1,.n 2 [(257123,1,.n 2 [(2179,1,.s)])]),(476783,1,.n 2 [(379,1,.s),(37,1,.s)])]),
  (4,.n 2 [(19188534067,1,.n 2 [(352951,1,.n 2 [(181,1,.s),(5,2,.s)])])]),
  (17,.n 2 [(7499389,1,.n 2 [(48073,1,.n 2 [(2003,1,.s)])]),(53939,1,.n 2 [(181,1,.s),(149,1,.s)])]),
  (6,.n 2 [(121200851,1,.n 2 [(2424017,1,.n 2 [(941,1,.s),(23,1,.s)])]),(30768299,1,.n 2 [(1398559,1,.n 2 [(71,1,.s),(67,1,.s)])])]),
  (12,.n 2 [(54431261,1,.n 2 [(7219,1,.s),(29,1,.s)]),(786551,1,.n 2 [(15731,1,.n 2 [(11,2,.s),(13,1,.s)])])]),
  (6,.n 2 [(28795769,1,.n 2 [(97283,1,.n 2 [(383,1,.s)])]),(1566349,1,.n 2 [(643,1,.s),(29,1,.s)])]),
  (13,.n 2 [(3951083091971,1,.n 2 [(980459,1,.n 2 [(28837,1,.n 2 [(89,1,.s),(3,4,.s)])]),(2503,1,.s)])]),
  (1,.n 2 [(4570253,1,.n 2 [(11779,1,.n 2 [(151,1,.s)])]),(1049791,1,.n 2 [(4999,1,.s)])]),
  (1,.n 2 [(6638131,1,.n 2 [(73757,1,.n 2 [(18439,1,.n 2 [(439,1,.s)])])]),(32159,1,.n 2 [(2297,1,.s)])]),
  (51,.n 2 [(5822608358689,1,.n 2 [(66431731,1,.n 2 [(7213,1,.s),(307,1,.s)])])]),
  (8,.n 2 [(25363355239,1,.n 2 [(605533,1,.n 2 [(50461,1,.n 2 [(29,2,.s)])])])]),
  (44,.n 2 [(1564576031219,1,.n 2 [(5660591,1,.n 2 [(43543,1,.n 2 [(59,1,.s),(41,1,.s)])])])]),
  (1,.n 2 [(2070504610067,1,.n 2 [(335033,1,.n 2 [(41879,1,.n 2 [(20939,1,.n 2 [(19,2,.s)])])]),(18503,1,.n 3 [(29,2,.s)])])]),
  (16,.n 2 [(3944669,1,.n 2 [(10837,1,.n 2 [(43,1,.s),(3,2,.s)])]),(17377,1,.n 2 [(181,1,.s)])]),
  (3,.n 2 [(4257949,1,.n 2 [(354829,1,.n 2 [(29569,1,.n 13 [(2,7,.s),(11,1,.s)])])]),(3712333,1,.n 2 [(449,1,.s),(53,1,.s)])]),
  (15,.n 2 [(2380753675843,1,.n 2 [(8437183,1,.n 2 [(4703,1,.s)])])]),
  (21,.n 2 [(225752384742293,1,.n 2 [(209807049017,1,.n 2 [(15913,1,.n 2 [(17,1,.s),(13,1,.s)]),(683,1,.s)])])]),
  (24,.n 2 [(8223859606393927,1,.n 2 [(6539963,1,.n 2 [(1759,1,.s),(13,2,.s)]),(6350899,1,.n 2 [(46021,1,.n 2 [(59,1,.s),(13,1,.s)])])])]),
  (6,.n 2 [(3792596167,1,.n 2 [(2045629,1,.n 2 [(47,1,.s),(31,1,.s)])])]),
  (1,.n 2 [(5197963217,1,.n 2 [(324872701,1,.n 2 [(239,1,.s),(197,1,.s)])])]),
  (24,.n 2 [(380568047044622611,1,.n 2 [(25929679,1,.n 2 [(4321613,1,.n 2 [(4483,1,.s)])]),(1201,1,.s)])]),
  (21,.n 2 [(9049493,1,.n 2 [(20021,1,.n 2 [(13,1,.s),(11,1,.s)])]),(5347,1,.s)]),
  (30,.n 2 [(703979484007,1,.n 2 [(69383,1,.n 2 [(307,1,.s)]),(10771,1,.n 2 [(359,1,.s)])])]),
  (28,.n 2 [(3635957867,1,.n 2 [(7517,1,.s),(3313,1,.s)])]),
  (71,.n 2 [(90301776165586009,1,.n 2 [(66010070296481,1,.n 2 [(412562939353,1,.n 2 [(4261,1,.s),(229,1,.s)])])])]),
  (17,.n 2 [(65355373,1,.n 2 [(1815427,1,.n 2 [(33619,1,.n 2 [(431,1,.s)])])]),(486907,1,.n 2 [(11593,1,.n 2 [(23,1,.s),(3,2,.s)])])]),
  (17,.n 2 [(219320483,1,.n 2 [(109660241,1,.n 2 [(499,1,.s),(67,1,.s)])]),(4957781,1,.n 2 [(247889,1,.n 2 [(15493,1,.n 2 [(1291,1,.s)])])])]),
  (9,.n 2 [(21897521,1,.n 2 [(273719,1,.n 2 [(136859,1,.n 2 [(1669,1,.s)])])]),(3203,1,.s)]),
  (33,.n 2 [(86851085533,1,.n 2 [(195610553,1,.n 2 [(228517,1,.n 2 [(139,1,.s),(137,1,.s)])])])]),
  (51,.n 2 [(1946461435031,1,.n 2 [(192883,1,.n 2 [(61,1,.s),(31,1,.s)]),(144163,1,.n 2 [(8009,1,.s)])])]),
  (1,.n 2 [(746659,1,.n 5 [(419,1,.s),(3,4,.s)]),(14107,1,.n 2 [(2351,1,.s)])]),
  (61,.n 2 [(58417483,1,.n 2 [(9736247,1,.n 2 [(19709,1,.n 2 [(379,1,.s)])])]),(55807,1,.n 2 [(131,1,.s),(71,1,.s)])]),
  (10,.n 2 [(4627602797,1,.n 2 [(1156900699,1,.n 2 [(21424087,1,.n 2 [(51749,1,.n 2 [(761,1,.s)])])])])]),
  (40,.n 2 [(3907529,1,.n 2 [(488441,1,.n 2 [(12211,1,.n 2 [(37,1,.s),(11,1,.s)])])]),(1006651,1,.n 2 [(2237,1,.s)])]),
  (31,.n 2 [(2128649,1,.n 2 [(266081,1,.n 2 [(1663,1,.s)])]),(385127,1,.n 2 [(27509,1,.n 2 [(23,2,.s)])])]),
  (68,.n 2 [(400441,1,.n 2 [(71,1,.s),(47,1,.s)]),(204439,1,.n 2 [(2621,1,.s)])]),
  (2,.n 2 [(16908786067,1,.n 2 [(711829,1,.n 2 [(13,3,.s)])])]),
  (44,.n 2 [(33606135696193,1,.n 2 [(89491,1,.n 2 [(157,1,.s),(19,1,.s)]),(4517,1,.s)])]),
  (74,.n 2 [(6936105633833,1,.n 2 [(5522377097,1,.n 2 [(30012919,1,.n 2 [(5743,1,.s)])])])]),
  (31,.n 2 [(110748714269,1,.n 2 [(469274213,1,.n 2 [(97847,1,.n 2 [(241,1,.s),(29,1,.s)])])])]),
  (33,.n 2 [(135708745007417,1,.n 2 [(14054309,1,.n 2 [(71,2,.s)])])]),
  (16,.n 2 [(31977092211433,1,.n 2 [(24902881,1,.n 7 [(1789,1,.s),(2,5,.s)])])]),
  (2,.n 2 [(4378183226959,1,.n 2 [(33091343,1,.n 2 [(719377,1,.n 2 [(2141,1,.s)])])])]),
  (16,.n 2 [(3723354553,1,.n 2 [(136207,1,.n 2 [(47,1,.s),(23,1,.s)])])]),
  (10,.n 2 [(2330306572331,1,.n 2 [(21184605203,1,.n 2 [(3393881,1,.n 2 [(31,1,.s),(23,1,.s),(17,1,.s)])])])]),
  (18,.n 2 [(47700899715011,1,.n 2 [(16811897,1,.n 2 [(91369,1,.n 2 [(3,5,.s),(47,1,.s)])])])]),
  (78,.n 2 [(125117562497611909,1,.n 2 [(990228509,1,.n 2 [(247557127,1,.n 2 [(2309,1,.s),(167,1,.s)])])])]),
  (54,.n 2 [(1449340971173,1,.n 2 [(17231,1,.n 2 [(1723,1,.s)]),(11887,1,.n 2 [(283,1,.s)])])]),
  (30,.n 2 [(34546583,1,.n 2 [(2467613,1,.n 2 [(88129,1,.n 11 [(3,4,.s),(2,6,.s)])])]),(9697003,1,.n 2 [(32983,1,.n 2 [(239,1,.s)])])]),
  (95,.n 2 [(7394105501697757,1,.n 2 [(240475889,1,.n 2 [(1871,1,.s),(277,1,.s)])])]),
  (9,.n 2 [(56319763,1,.n 2 [(1823,1,.s),(271,1,.s)]),(38069,1,.n 2 [(307,1,.s)])]),
  (8,.n 2 [(1561661924531437,1,.n 2 [(24329,1,.n 2 [(3041,1,.s)]),(1187,1,.s),(971,1,.s)])]),
  (22,.n 2 [(140160370139,1,.n 2 [(306023,1,.n 2 [(2887,1,.s)]),(229003,1,.n 2 [(38167,1,.n 2 [(6361,1,.s)])])])]),
  (16,.n 2 [(267217,1,.n 2 [(293,1,.s),(19,1,.s)]),(113117,1,.n 2 [(28279,1,.n 2 [(1571,1,.s)])])]),
  (43,.n 2 [(10490675529977,1,.n 2 [(37739501,1,.n 2 [(75479,1,.n 2 [(2903,1,.s)])])])]),
  (14,.n 2 [(33701483,1,.n 2 [(479,1,.s),(277,1,.s)]),(20573401,1,.n 3 [(2017,1,.s),(5,2,.s)])])
]

private def chunk8 : List (ℕ × PockCert) := [
  (37,.n 2 [(265113562230823441,1,.n 2 [(7278716437,1,.n 2 [(26993,1,.n 2 [(241,1,.s)]),(977,1,.s)])])]),
  (2,.n 2 [(3085301576285174321,1,.n 2 [(18413819,1,.n 2 [(9206909,1,.n 2 [(2301727,1,.n 2 [(7829,1,.s)])])]),(25097,1,.n 2 [(3137,1,.s)])])]),
  (4,.n 2 [(140741813872193771,1,.n 2 [(11602787623429,1,.n 2 [(312205027,1,.n 2 [(172871,1,.n 2 [(293,1,.s),(59,1,.s)])])])])]),
  (29,.n 2 [(16667559439,1,.n 2 [(8647,1,.s),(2843,1,.s)])]),
  (76,.n 2 [(18842655531114439,1,.n 2 [(18382468807,1,.n 2 [(26185853,1,.n 2 [(131,1,.s),(11,2,.s)])])])]),
  (3,.n 2 [(2192486918796961,1,.n 2 [(12258973,1,.n 2 [(607,1,.s),(3,3,.s)]),(911,1,.s)])]),
  (24,.n 2 [(6249637566301,1,.n 2 [(233599,1,.n 2 [(38933,1,.n 2 [(9733,1,.s)])]),(347,1,.s)])]),
  (7,.n 2 [(7249423991,1,.n 2 [(72227,1,.n 2 [(67,1,.s),(7,2,.s)]),(10037,1,.n 2 [(193,1,.s)])])]),
  (42,.n 2 [(505159,1,.n 2 [(1427,1,.s)]),(167173,1,.n 2 [(13931,1,.n 2 [(199,1,.s)])])]),
  (27,.n 2 [(7252173176557895171,1,.n 2 [(6875149663,1,.n 2 [(70199,1,.n 2 [(35099,1,.n 2 [(109,1,.s),(23,1,.s)])]),(5441,1,.s)])])]),
  (119,.n 2 [(5154746655731309007829,1,.n 2 [(152968277113,1,.n 2 [(1493,1,.s),(191,1,.s),(103,1,.s)])])]),
  (18,.n 2 [(717851971,1,.n 2 [(80567,1,.n 2 [(40283,1,.n 2 [(1831,1,.s)])])]),(56140009,1,.n 2 [(1237,1,.s),(61,1,.s)])]),
  (34,.n 2 [(404399651,1,.n 2 [(1877,1,.s),(139,1,.s)]),(1463911,1,.n 2 [(6971,1,.s)])]),
  (40,.n 2 [(184296157,1,.n 2 [(1396183,1,.n 2 [(4951,1,.s)])]),(1483,1,.s)]),
  (42,.n 2 [(236880841334177,1,.n 2 [(55461683,1,.n 2 [(27730841,1,.n 2 [(911,1,.s),(761,1,.s)])])])]),
  (15,.n 2 [(58900872509,1,.n 2 [(137618861,1,.n 2 [(6880943,1,.n 2 [(3923,1,.s)])])])]),
  (26,.n 2 [(46218720343,1,.n 2 [(100957,1,.n 2 [(179,1,.s),(47,1,.s)]),(1861,1,.s)])]),
  (27,.n 2 [(480803,1,.n 2 [(563,1,.s),(61,1,.s)]),(260983,1,.n 2 [(3,6,.s)])]),
  (20,.n 2 [(1342456660901,1,.n 2 [(3093931,1,.n 2 [(1637,1,.s),(3,3,.s)])])]),
  (76,.n 2 [(181351836205358261,1,.n 2 [(895387756519,1,.n 2 [(455333,1,.n 2 [(1699,1,.s)]),(1021,1,.s)])])]),
  (54,.n 2 [(1349613762940627,1,.n 2 [(2183841040357,1,.n 2 [(187808827,1,.n 2 [(7001,1,.s),(263,1,.s)])])])]),
  (49,.n 2 [(5068782247093,1,.n 2 [(1276128461,1,.n 2 [(3049,1,.s),(1231,1,.s)])])]),
  (4,.n 2 [(2525730399187,1,.n 2 [(1077943,1,.n 2 [(179657,1,.n 2 [(1321,1,.s)])]),(16979,1,.n 2 [(653,1,.s)])])]),
  (30,.n 2 [(52951894201,1,.n 2 [(36007,1,.n 2 [(353,1,.s)]),(43,1,.s)])]),
  (2,.n 2 [(4965305354963,1,.n 2 [(147391,1,.n 2 [(17,3,.s)]),(439,1,.s)])]),
  (52,.n 2 [(37163031198505573,1,.n 2 [(211813095311,1,.n 2 [(5881,1,.s),(4441,1,.s)])])]),
  (19,.n 2 [(178885409,1,.n 2 [(430013,1,.n 2 [(337,1,.s),(29,1,.s)])]),(43996453,1,.n 2 [(3666371,1,.n 2 [(11827,1,.n 2 [(3,4,.s),(73,1,.s)])])])]),
  (5,.n 2 [(12559044752629213687,1,.n 2 [(156767029,1,.n 2 [(1187629,1,.n 2 [(331,1,.s),(23,1,.s)])]),(17362981,1,.n 2 [(96461,1,.n 2 [(53,1,.s),(13,1,.s)])])])]),
  (22,.n 2 [(50134153,1,.n 2 [(2293,1,.s),(911,1,.s)]),(2335231,1,.n 3 [(31,2,.s),(3,5,.s)])]),
  (61,.n 2 [(42629148151,1,.n 2 [(315421,1,.n 2 [(751,1,.s)])])]),
  (5,.n 2 [(17753213941427,1,.n 2 [(8876606970713,1,.n 2 [(314951993,1,.n 2 [(15881,1,.n 2 [(397,1,.s)]),(67,1,.s)])])])]),
  (14,.n 2 [(4308067819850791939,1,.n 2 [(212241000091181,1,.n 2 [(93911946943,1,.n 2 [(49065803,1,.n 2 [(24532901,1,.n 2 [(347,1,.s),(101,1,.s)])])])])])]),
  (21,.n 2 [(94544851,1,.n 2 [(630299,1,.n 2 [(3541,1,.s)])]),(10501,1,.n 2 [(5,3,.s)])]),
  (21,.n 2 [(76613170579406171,1,.n 2 [(1846643,1,.n 2 [(7759,1,.s)]),(332461,1,.n 2 [(1847,1,.s)])])]),
  (10,.n 2 [(392049304253,1,.n 2 [(4231783,1,.n 2 [(235099,1,.n 2 [(353,1,.s),(37,1,.s)])])])]),
  (1,.n 2 [(335988573587,1,.n 2 [(536722961,1,.n 2 [(8293,1,.s),(809,1,.s)])])]),
  (27,.n 2 [(5073644028675619,1,.n 2 [(253707572191,1,.n 2 [(5282273,1,.n 2 [(7177,1,.s)])])])]),
  (3,.n 2 [(3177256028719,1,.n 2 [(1354329083,1,.n 2 [(35640239,1,.n 2 [(937901,1,.n 2 [(113,1,.s),(83,1,.s)])])])])]),
  (13,.n 2 [(83702194765173511,1,.n 2 [(75486949997,1,.n 2 [(18871737499,1,.n 2 [(104311,1,.n 2 [(61,1,.s),(19,1,.s)]),(23,2,.s)])])])]),
  (54,.n 2 [(48567863,1,.n 2 [(443,1,.s),(191,1,.s)]),(304663,1,.n 2 [(50777,1,.n 2 [(577,1,.s)])])]),
  (31,.n 2 [(857141861,1,.n 2 [(42857093,1,.n 2 [(6709,1,.s)])]),(5209387,1,.n 2 [(7,2,.s),(47,1,.s)])]),
  (2,.n 2 [(265477596061451759,1,.n 2 [(3916221083,1,.n 2 [(398557,1,.n 2 [(11071,1,.n 2 [(41,1,.s),(3,3,.s)])])])])]),
  (35,.n 2 [(110204401,1,.n 2 [(91837,1,.n 2 [(2551,1,.s)])]),(65357,1,.n 2 [(16339,1,.n 2 [(389,1,.s)])])]),
  (17,.n 2 [(66512507,1,.n 2 [(33256253,1,.n 2 [(361481,1,.n 2 [(1291,1,.s)])])]),(71333,1,.n 2 [(1049,1,.s)])]),
  (53,.n 2 [(309815169541543,1,.n 2 [(7335101,1,.n 2 [(73351,1,.n 2 [(163,1,.s),(5,2,.s)])]),(5881,1,.s)])]),
  (77,.n 2 [(6573726269409373,1,.n 2 [(547810522450781,1,.n 2 [(27390526122539,1,.n 2 [(125644615241,1,.n 2 [(184771493,1,.n 2 [(106681,1,.n 17 [(127,1,.s),(2,3,.s)])])])])])])]),
  (2,.n 2 [(273749257723583,1,.n 2 [(118619,1,.n 2 [(467,1,.s)]),(118361,1,.n 2 [(269,1,.s),(11,1,.s)])])]),
  (18,.n 2 [(16969787971,1,.n 2 [(1085719,1,.n 2 [(3067,1,.s)])])]),
  (76,.n 2 [(23808583865374503653,1,.n 2 [(7131059924047,1,.n 2 [(73259,1,.n 2 [(36629,1,.n 2 [(9157,1,.s)])]),(14843,1,.n 2 [(181,1,.s)])])])]),
  (53,.n 2 [(1022274811385002141,1,.n 2 [(5809039728293,1,.n 2 [(583859,1,.n 2 [(26539,1,.n 2 [(4423,1,.s)])]),(103,1,.s)])])]),
  (25,.n 2 [(874028694504677,1,.n 2 [(1921177,1,.n 2 [(26683,1,.n 2 [(4447,1,.s)])]),(270157,1,.n 2 [(479,1,.s),(47,1,.s)])])]),
  (5,.n 2 [(800033794342507,1,.n 2 [(44446321907917,1,.n 2 [(11108459,1,.n 2 [(135469,1,.n 2 [(71,1,.s),(53,1,.s)])])])])]),
  (11,.n 2 [(397073,1,.n 2 [(83,1,.s),(23,1,.s)]),(72889,1,.n 2 [(3037,1,.s)])]),
  (21,.n 2 [(84594453182803,1,.n 2 [(1864363,1,.n 2 [(310727,1,.n 2 [(37,1,.s),(19,1,.s)])]),(61483,1,.n 2 [(10247,1,.n 2 [(109,1,.s)])])])]),
  (30,.n 2 [(3465138639451,1,.n 2 [(20943721,1,.n 2 [(8311,1,.s)])])]),
  (20,.n 2 [(1334821318910012861,1,.n 2 [(5501927989,1,.n 2 [(4930043,1,.n 2 [(189617,1,.n 2 [(1693,1,.s)])])])])]),
  (59,.n 2 [(16392165999113,1,.n 2 [(2049020749889,1,.n 2 [(16061,1,.n 3 [(73,1,.s),(11,1,.s)]),(1277,1,.s)])])]),
  (5,.n 2 [(719135810184212173,1,.n 2 [(6197118019,1,.n 2 [(667649,1,.n 3 [(2,12,.s)])])])]),
  (29,.n 2 [(8094474955017601,1,.n 2 [(843174474481,1,.n 3 [(68713,1,.n 2 [(409,1,.s)]),(3,3,.s)])])]),
  (95,.n 2 [(196109313194765249839790509,1,.n 2 [(237401769766901,1,.n 2 [(18424519,1,.n 2 [(19073,1,.n 2 [(149,1,.s)])])])])]),
  (12,.n 2 [(213814829,1,.n 2 [(2813353,1,.n 2 [(117223,1,.n 2 [(2791,1,.s)])])]),(1004401,1,.n 2 [(3,4,.s),(31,1,.s)])]),
  (59,.n 2 [(4506012273467,1,.n 2 [(3163,1,.s),(367,1,.s),(107,1,.s)])]),
  (38,.n 2 [(224428615490983129,1,.n 2 [(159526867,1,.n 2 [(396833,1,.n 2 [(12401,1,.n 2 [(31,1,.s),(5,2,.s)])])]),(26041,1,.n 13 [(31,1,.s),(2,3,.s)])])]),
  (8,.n 2 [(68484148131374636159,1,.n 2 [(120055172759,1,.n 2 [(60027586379,1,.n 2 [(30013793189,1,.n 2 [(6863,1,.s),(3947,1,.s)])])])])]),
  (58,.n 2 [(1476642682643,1,.n 2 [(274889,1,.n 2 [(34361,1,.n 2 [(859,1,.s)])]),(36793,1,.n 3 [(73,1,.s),(3,2,.s)])])]),
  (18,.n 2 [(1677394866529,1,.n 2 [(5824287731,1,.n 2 [(582428773,1,.n 2 [(317227,1,.n 2 [(83,1,.s),(7,2,.s)])])])])]),
  (27,.n 2 [(2460181915007,1,.n 2 [(1230090957503,1,.n 2 [(47748271,1,.n 2 [(1997,1,.s),(797,1,.s)])])])]),
  (11,.n 2 [(230643078986823301,1,.n 2 [(36610012537591,1,.n 2 [(1527326347,1,.n 2 [(2011,1,.s),(13,2,.s)])])])]),
  (29,.n 2 [(37971056051,1,.n 2 [(16453,1,.n 2 [(457,1,.s)]),(457,1,.s)])]),
  (49,.n 2 [(4936735448607247,1,.n 2 [(477532931767,1,.n 2 [(7235347451,1,.n 2 [(144706949,1,.n 2 [(189407,1,.n 2 [(163,1,.s),(83,1,.s)])])])])])]),
  (17,.n 2 [(122120986942080431,1,.n 2 [(1312257017,1,.n 2 [(23433161,1,.n 2 [(20201,1,.n 2 [(101,1,.s),(5,2,.s)])])])])]),
  (29,.n 2 [(2909107,1,.n 2 [(5573,1,.s)]),(307267,1,.n 2 [(617,1,.s)])]),
  (8,.n 2 [(29912297098966494671,1,.n 2 [(27589025280127,1,.n 2 [(4598170880021,1,.n 2 [(953977361,1,.n 2 [(229,1,.s),(173,1,.s)])])])])]),
  (4,.n 2 [(6130244679264868759,1,.n 2 [(56252130515011,1,.n 2 [(625023672389,1,.n 2 [(519587,1,.n 2 [(1087,1,.s)]),(109,1,.s)])])])]),
  (6,.n 2 [(8639263152691,1,.n 2 [(287975438423,1,.n 2 [(20569674173,1,.n 2 [(21017,1,.n 2 [(71,1,.s),(37,1,.s)]),(797,1,.s)])])])]),
  (5,.n 2 [(6652618057282289,1,.n 2 [(9854623,1,.n 3 [(3,8,.s)]),(5869,1,.s)])]),
  (14,.n 2 [(821219161358677,1,.n 2 [(114663833,1,.n 2 [(13259,1,.n 2 [(947,1,.s)])])])]),
  (6,.n 2 [(457554887,1,.n 2 [(2895917,1,.n 2 [(1151,1,.s),(37,1,.s)])]),(1423231,1,.n 2 [(47441,1,.n 2 [(593,1,.s)])])]),
  (19,.n 2 [(4692137,1,.n 2 [(34501,1,.n 2 [(5,3,.s),(23,1,.s)])]),(69763,1,.n 2 [(151,1,.s),(11,1,.s)])]),
  (77,.n 2 [(624139196039531,1,.n 2 [(62413919603953,1,.n 2 [(7404461,1,.n 2 [(52889,1,.n 2 [(601,1,.s)])]),(25087,1,.n 2 [(113,1,.s),(37,1,.s)])])])]),
  (43,.n 2 [(442904850187,1,.n 2 [(73817475031,1,.n 2 [(239893,1,.n 2 [(19991,1,.n 2 [(1999,1,.s)])]),(263,1,.s)])])]),
  (42,.n 2 [(2611510511,1,.n 2 [(632327,1,.n 2 [(73,1,.s),(71,1,.s)])]),(23917,1,.n 2 [(1993,1,.s)])]),
  (17,.n 2 [(1532718977,1,.n 2 [(11974367,1,.n 2 [(5987183,1,.n 2 [(2993591,1,.n 2 [(299359,1,.n 2 [(16631,1,.n 2 [(1663,1,.s)])])])])])]),(76801,1,.n 11 [(2,10,.s)])]),
  (4,.n 2 [(13418052161321,1,.n 2 [(2524297,1,.n 2 [(269,1,.s),(23,1,.s)]),(7817,1,.s)])]),
  (74,.n 2 [(1241941717153547,1,.n 2 [(90958086799,1,.n 2 [(38771563,1,.n 2 [(6379,1,.s)])])])]),
  (7,.n 2 [(27272164901,1,.n 2 [(103,1,.s),(83,1,.s),(73,1,.s)])]),
  (1,.n 2 [(236519,1,.n 2 [(118259,1,.n 2 [(8447,1,.s)])]),(23029,1,.n 2 [(101,1,.s),(19,1,.s)]),(16141,1,.n 2 [(269,1,.s)])]),
  (15,.n 2 [(145178795369,1,.n 2 [(119809,1,.n 11 [(2,10,.s)]),(907,1,.s)])]),
  (13,.n 2 [(5164017206464577,1,.n 2 [(551194907,1,.n 2 [(4007,1,.s),(631,1,.s)])])]),
  (21,.n 2 [(7863795139,1,.n 2 [(18459613,1,.n 2 [(512767,1,.n 2 [(467,1,.s),(61,1,.s)])])]),(461891,1,.n 2 [(19,1,.s),(17,1,.s),(13,1,.s)])]),
  (5,.n 2 [(611648208959419,1,.n 2 [(64897367,1,.n 2 [(32448683,1,.n 2 [(19477,1,.n 2 [(541,1,.s)])])])])]),
  (21,.n 2 [(460368511,1,.n 2 [(3049,1,.s),(719,1,.s)]),(157,2,.s)]),
  (26,.n 2 [(8160523429,1,.n 2 [(680043619,1,.n 2 [(769,1,.s),(673,1,.s)])]),(557519,1,.n 2 [(523,1,.s),(41,1,.s)])]),
  (11,.n 2 [(119310500252171,1,.n 2 [(57943,1,.n 2 [(37,1,.s),(29,1,.s)]),(1549,1,.s)])]),
  (3,.n 2 [(729919,1,.n 2 [(1931,1,.s)]),(471253,1,.n 2 [(227,1,.s),(173,1,.s)])]),
  (16,.n 2 [(107855569498399,1,.n 2 [(17975928249733,1,.n 2 [(70206403,1,.n 2 [(1671581,1,.n 2 [(83579,1,.n 2 [(131,1,.s),(29,1,.s)])])])])])]),
  (11,.n 2 [(4262335896373,1,.n 2 [(4865680247,1,.n 2 [(18292031,1,.n 2 [(1829203,1,.n 2 [(304867,1,.n 2 [(16937,1,.n 2 [(73,1,.s),(29,1,.s)])])])])])])]),
  (58,.n 2 [(437842051,1,.n 2 [(2213,1,.s),(1319,1,.s)]),(182176871,1,.n 2 [(59341,1,.n 2 [(43,1,.s),(23,1,.s)])])]),
  (21,.n 2 [(1903494949,1,.n 2 [(2234149,1,.n 2 [(26597,1,.n 2 [(109,1,.s),(61,1,.s)])])]),(14561,1,.n 6 [(2,5,.s),(13,1,.s)])]),
  (70,.n 2 [(1999831073719,1,.n 2 [(234227111,1,.n 2 [(1801747,1,.n 2 [(503,1,.s),(199,1,.s)])])])])
]

private def chunk9 : List (ℕ × PockCert) := [
  (15,.n 2 [(879410847197,1,.n 2 [(378403979,1,.n 2 [(189201989,1,.n 2 [(317453,1,.n 2 [(4177,1,.s)])])])])]),
  (81,.n 2 [(26865543146939461859387,1,.n 2 [(60657868013,1,.n 2 [(59357,1,.n 2 [(71,1,.s),(19,1,.s)]),(36497,1,.n 2 [(2281,1,.s)])]),(14463551,1,.n 2 [(12577,1,.n 2 [(131,1,.s)])])])]),
  (14,.n 2 [(330014080577,1,.n 2 [(33533,1,.n 2 [(101,1,.s),(83,1,.s)]),(419,1,.s)])]),
  (13,.n 2 [(539937033737,1,.n 2 [(51877117,1,.n 2 [(1441031,1,.n 2 [(144103,1,.n 2 [(73,1,.s),(47,1,.s)])])])])]),
  (11,.n 2 [(97474054243,1,.n 2 [(40512907,1,.n 2 [(251,1,.s),(61,1,.s)])])]),
  (16,.n 2 [(62926676308533553493,1,.n 2 [(20672364096101693,1,.n 2 [(26153,1,.n 2 [(467,1,.s)]),(5987,1,.s)])])]),
  (21,.n 2 [(42194919043457,1,.n 2 [(329647805027,1,.n 2 [(7166256631,1,.n 2 [(20857,1,.n 3 [(79,1,.s),(11,1,.s)]),(881,1,.s)])])])]),
  (5,.n 2 [(23675624281,1,.n 2 [(854099,1,.n 2 [(61007,1,.n 2 [(59,1,.s),(47,1,.s)])])])]),
  (23,.n 2 [(2920225168117,1,.n 2 [(628816789,1,.n 2 [(17467133,1,.n 2 [(4366783,1,.n 2 [(4951,1,.s)])])])])]),
  (27,.n 2 [(428633303512278857,1,.n 2 [(46519987,1,.n 2 [(5647,1,.s),(1373,1,.s)]),(10781,1,.n 2 [(7,2,.s),(11,1,.s)])])]),
  (1,.n 2 [(93717773,1,.n 2 [(24229,1,.n 2 [(673,1,.s)])]),(2142923,1,.n 2 [(15091,1,.n 2 [(503,1,.s)])])]),
  (11,.n 2 [(4993771613,1,.n 2 [(198197,1,.n 2 [(49549,1,.n 2 [(4129,1,.s)])])]),(13183,1,.n 2 [(13,3,.s)])]),
  (32,.n 2 [(150948672112823357,1,.n 2 [(851105528501,1,.n 2 [(58696933,1,.n 2 [(698773,1,.n 2 [(58231,1,.n 2 [(647,1,.s)])])])])])]),
  (15,.n 2 [(268512769531,1,.n 2 [(173347,1,.n 2 [(173,1,.s),(167,1,.s)]),(5737,1,.s)])]),
  (11,.n 2 [(32892760997,1,.n 2 [(52223,1,.n 2 [(26111,1,.n 2 [(373,1,.s)])]),(2971,1,.s)])]),
  (8,.n 2 [(17803857272495577473,1,.n 2 [(19870376420195957,1,.n 2 [(45303682639,1,.n 2 [(84838357,1,.n 2 [(2356621,1,.n 2 [(181,1,.s),(31,1,.s)])])])])])]),
  (6,.n 2 [(773318051191421,1,.n 2 [(53524747,1,.n 2 [(359,1,.s),(251,1,.s)])])]),
  (8,.n 2 [(85708451,1,.n 2 [(41809,1,.n 7 [(67,1,.s),(2,4,.s)])]),(286687,1,.n 2 [(5309,1,.s)])]),
  (9,.n 2 [(18141547,1,.n 2 [(2927,1,.s),(1033,1,.s)]),(146891,1,.n 2 [(397,1,.s)])]),
  (17,.n 2 [(474860613589,1,.n 2 [(1291,1,.s),(463,1,.s),(277,1,.s)])]),
  (21,.n 2 [(72943891,1,.n 2 [(22307,1,.n 2 [(587,1,.s)])]),(71167897,1,.n 2 [(12203,1,.n 2 [(6101,1,.s)])])]),
  (16,.n 2 [(97499747,1,.n 2 [(617087,1,.n 2 [(269,1,.s),(37,1,.s)])]),(7735303,1,.n 2 [(3803,1,.s)])]),
  (22,.n 2 [(6214753457725316143,1,.n 2 [(1280336517866773,1,.n 2 [(2912213,1,.n 2 [(1559,1,.s),(467,1,.s)]),(5387,1,.s)])])]),
  (17,.n 2 [(1433436607,1,.n 2 [(11376481,1,.n 2 [(173,1,.s),(137,1,.s)])]),(666707,1,.n 2 [(19609,1,.n 2 [(43,1,.s),(19,1,.s)])])]),
  (14,.n 2 [(963427,1,.n 2 [(761,1,.s),(211,1,.s)]),(121283,1,.n 2 [(8663,1,.s)])]),
  (19,.n 2 [(574994163834371,1,.n 2 [(167636782459,1,.n 2 [(25376443,1,.n 2 [(46477,1,.n 2 [(1291,1,.s)])])])])]),
  (17,.n 2 [(2745246904380163,1,.n 2 [(36071173,1,.n 2 [(1001977,1,.n 2 [(503,1,.s),(83,1,.s)])]),(479,1,.s)])]),
  (20,.n 2 [(228340351493,1,.n 2 [(5189553443,1,.n 2 [(1783,1,.s),(199,1,.s)])])]),
  (23,.n 2 [(655711113308737,1,.n 2 [(110166517693,1,.n 2 [(13247537,1,.n 2 [(1223,1,.s),(677,1,.s)])])])]),
  (5,.n 2 [(108302155746592013,1,.n 2 [(10416036467,1,.n 2 [(43041473,1,.n 3 [(349,1,.s),(2,6,.s)])])])]),
  (10,.n 2 [(15201495599,1,.n 2 [(113443997,1,.n 2 [(49669,1,.n 2 [(4139,1,.s)])])]),(47527093,1,.n 2 [(1151,1,.s),(37,1,.s)])]),
  (3,.n 2 [(11449453487,1,.n 2 [(5724726743,1,.n 2 [(58415579,1,.n 2 [(12413,1,.n 2 [(107,1,.s),(29,1,.s)])])])]),(59729,1,.n 2 [(3733,1,.s)])]),
  (117,.n 2 [(412919160843701,1,.n 2 [(15942824743,1,.n 2 [(3856513,1,.n 5 [(2,7,.s),(11,2,.s)])])]),(16686335279,1,.n 2 [(6607,1,.s),(1259,1,.s)])]),
  (12,.n 2 [(822996747954481,1,.n 2 [(10056167497,1,.n 2 [(40519,1,.n 2 [(2251,1,.s)]),(383,1,.s)])])]),
  (5,.n 2 [(20663060051,1,.n 2 [(413261201,1,.n 2 [(93923,1,.n 2 [(311,1,.s)])])]),(898189,1,.n 2 [(29,2,.s),(89,1,.s)])]),
  (48,.n 2 [(33167384086866083,1,.n 2 [(143804615321,1,.n 2 [(3595115383,1,.n 2 [(599185897,1,.n 2 [(24966079,1,.n 2 [(4161013,1,.n 2 [(346751,1,.n 3 [(5,3,.s),(73,1,.s)])])])])])])])]),
  (31,.n 2 [(5702744296281862387,1,.n 2 [(15161110213,1,.n 2 [(299603,1,.n 2 [(2539,1,.s)])])])]),
  (20,.n 2 [(197167485439,1,.n 2 [(142256483,1,.n 2 [(16553,1,.n 2 [(2069,1,.s)])])])]),
  (4,.n 2 [(5240289431262341,1,.n 2 [(23422681,1,.n 2 [(65063,1,.n 2 [(32531,1,.n 2 [(3253,1,.s)])])]),(1033,1,.s)])]),
  (3,.n 2 [(4721772985250491,1,.n 2 [(51084853243,1,.n 2 [(8514142207,1,.n 2 [(37057,1,.n 2 [(193,1,.s)]),(257,1,.s)])])])]),
  (44,.n 2 [(44835992674043,1,.n 2 [(156487,1,.n 2 [(2371,1,.s)]),(10313,1,.n 2 [(1289,1,.s)])])]),
  (6,.n 2 [(4275324001693,1,.n 2 [(3735617,1,.n 2 [(58369,1,.n 7 [(2,10,.s)])])])]),
  (13,.n 2 [(643095626539274543,1,.n 2 [(321547813269637271,1,.n 2 [(38529438377,1,.n 2 [(79999,1,.n 2 [(199,1,.s),(67,1,.s)]),(421,1,.s)])])])]),
  (47,.n 2 [(518668540758149,1,.n 2 [(693407140051,1,.n 2 [(19181387,1,.n 2 [(1370099,1,.n 2 [(683,1,.s),(59,1,.s)])])])])]),
  (28,.n 2 [(1302053258523571,1,.n 2 [(41077,1,.n 2 [(163,1,.s),(3,2,.s)]),(25111,1,.n 2 [(3,4,.s),(31,1,.s)])])]),
  (14,.n 2 [(855725041621,1,.n 2 [(8296733,1,.n 2 [(919,1,.s),(61,1,.s)])])]),
  (5,.n 2 [(59775232079,1,.n 2 [(151713787,1,.n 2 [(3612233,1,.n 2 [(739,1,.s),(47,1,.s)])])])]),
  (19,.n 2 [(1876331980912033,1,.n 2 [(190787,1,.n 2 [(95393,1,.n 3 [(271,1,.s),(2,5,.s)])]),(997,1,.s)])]),
  (8,.n 2 [(1327311568883,1,.n 2 [(4299709,1,.n 2 [(3011,1,.s)])])]),
  (18,.n 2 [(14480572341764693,1,.n 2 [(3339827983,1,.n 2 [(245107,1,.n 3 [(89,1,.s),(3,4,.s)])])])]),
  (6,.n 2 [(4658992157,1,.n 2 [(5641,1,.s),(2269,1,.s)]),(3407,1,.s)]),
  (2,.n 2 [(89727709693163,1,.n 2 [(2639050285093,1,.n 2 [(2203,1,.s),(1669,1,.s)])])]),
  (16,.n 2 [(9487939,1,.n 2 [(557,1,.s),(167,1,.s)]),(5690203,1,.n 2 [(2221,1,.s),(61,1,.s)])]),
  (12,.n 2 [(17627080027,1,.n 2 [(58151,1,.n 2 [(1163,1,.s)]),(2659,1,.s)]),(919267,1,.n 2 [(439,1,.s),(349,1,.s)])]),
  (1,.n 2 [(175253963939107,1,.n 2 [(161807,1,.n 2 [(4759,1,.s)]),(353,1,.s)])]),
  (3,.n 2 [(56405183,1,.n 2 [(909761,1,.n 2 [(2843,1,.s)])]),(5681933,1,.n 2 [(1420483,1,.n 2 [(1091,1,.s),(31,1,.s)])])]),
  (23,.n 2 [(12348797573313809,1,.n 2 [(185100631,1,.n 2 [(3319,1,.s),(13,2,.s)])])]),
  (1,.n 2 [(840717622909,1,.n 2 [(23353267303,1,.n 2 [(11027,1,.n 2 [(149,1,.s)]),(769,1,.s)])])]),
  (19,.n 2 [(73720132195679325931,1,.n 2 [(277853531,1,.n 2 [(479,1,.s),(71,1,.s)]),(11807749,1,.n 2 [(109331,1,.n 2 [(29,2,.s)])])])]),
  (118,.n 2 [(9591324573847631,1,.n 2 [(959132457384763,1,.n 2 [(18388980739,1,.n 2 [(3583,1,.s),(1193,1,.s)])])]),(738672965081,1,.n 2 [(16895539,1,.n 2 [(85331,1,.n 2 [(53,1,.s),(23,1,.s)])])])]),
  (2,.n 2 [(3822473389499,1,.n 2 [(203258183,1,.n 2 [(101629091,1,.n 2 [(569,1,.s),(337,1,.s)])])])]),
  (25,.n 2 [(655949740944767,1,.n 2 [(327974870472383,1,.n 2 [(2284757,1,.n 2 [(3191,1,.s)]),(1464787,1,.n 2 [(4283,1,.s)])])])]),
  (9,.n 2 [(1261842232077503143,1,.n 2 [(659269713729103,1,.n 2 [(408656321,1,.n 2 [(2909,1,.s),(439,1,.s)])])])]),
  (4,.n 2 [(4658554272527,1,.n 2 [(798647,1,.n 2 [(21017,1,.n 2 [(71,1,.s),(37,1,.s)])]),(773,1,.s)])]),
  (4,.n 2 [(598536920459,1,.n 2 [(10051673,1,.n 2 [(2297,1,.s),(547,1,.s)])])]),
  (9,.n 2 [(42491408303,1,.n 2 [(120877,1,.n 2 [(1439,1,.s)]),(211,1,.s)]),(1109186509,1,.n 2 [(92432209,1,.n 2 [(175061,1,.n 2 [(8753,1,.s)])])])]),
  (17,.n 2 [(186650857,1,.n 2 [(1861,1,.s),(199,1,.s)]),(711691,1,.n 2 [(3389,1,.s)])]),
  (1,.n 2 [(2125042585417,1,.n 2 [(29514480353,1,.n 2 [(11923,1,.n 2 [(1987,1,.s)]),(257,1,.s)])])]),
  (12,.n 2 [(81323659,1,.n 2 [(1531,1,.s),(227,1,.s)]),(54896957,1,.n 2 [(937,1,.s),(151,1,.s)])]),
  (58,.n 2 [(7809897559,1,.n 2 [(1301649593,1,.n 2 [(587387,1,.n 2 [(577,1,.s),(509,1,.s)])])]),(2386399,1,.n 2 [(8117,1,.s)])]),
  (67,.n 2 [(53836998804403,1,.n 2 [(815712103097,1,.n 2 [(381569,1,.n 3 [(271,1,.s),(2,7,.s)]),(1429,1,.s)])])]),
  (12,.n 2 [(760961392510219231,1,.n 2 [(209631237606121,1,.n 2 [(204301,1,.n 2 [(227,1,.s),(5,2,.s)]),(7547,1,.s)])])]),
  (1,.n 2 [(47730697501,1,.n 2 [(3491,1,.s),(1823,1,.s)]),(984670487,1,.n 2 [(492335243,1,.n 2 [(162059,1,.n 2 [(271,1,.s),(23,1,.s)])])])]),
  (12,.n 2 [(91947066147667,1,.n 2 [(305419,1,.n 2 [(467,1,.s),(109,1,.s)]),(206483,1,.n 2 [(6073,1,.s)])])]),
  (4,.n 2 [(191974191135203,1,.n 2 [(375083,1,.n 2 [(1123,1,.s)]),(9029,1,.s)])]),
  (36,.n 2 [(2522744359621,1,.n 2 [(70271,1,.n 2 [(7027,1,.s)]),(1009,1,.s)])]),
  (2,.n 2 [(3311632787,1,.n 2 [(67411,1,.n 2 [(107,1,.s),(3,2,.s)])]),(115090739,1,.n 2 [(8220767,1,.n 2 [(1979,1,.s),(67,1,.s)])])]),
  (30,.n 2 [(3477550237473107,1,.n 2 [(1738775118736553,1,.n 2 [(9552001,1,.n 11 [(199,1,.s),(2,7,.s)]),(1327,1,.s)])])]),
  (6,.n 2 [(41506730669213,1,.n 2 [(1375879,1,.n 3 [(47,1,.s),(41,1,.s)]),(123637,1,.n 2 [(10303,1,.n 2 [(101,1,.s),(17,1,.s)])])])]),
  (14,.n 2 [(11160081363341,1,.n 2 [(506393,1,.n 2 [(63299,1,.n 2 [(31649,1,.n 3 [(43,1,.s),(2,5,.s)])])]),(12109,1,.n 2 [(1009,1,.s)])])]),
  (6,.n 2 [(7671801504403,1,.n 2 [(60887313527,1,.n 2 [(576377,1,.n 2 [(72047,1,.n 2 [(163,1,.s),(17,1,.s)])])])])]),
  (42,.n 2 [(38615307445309313269,1,.n 2 [(31457479,1,.n 2 [(403301,1,.n 2 [(109,1,.s),(37,1,.s)])]),(14975111,1,.n 2 [(1497511,1,.n 2 [(2377,1,.s)])])])]),
  (24,.n 2 [(355040963,1,.n 2 [(110881,1,.n 17 [(2,5,.s),(11,1,.s)])]),(105239,1,.n 2 [(7517,1,.s)])]),
  (9,.n 2 [(2198736480053,1,.n 2 [(78526302859,1,.n 2 [(44974973,1,.n 2 [(1606249,1,.n 2 [(3187,1,.s)])])])])]),
  (57,.n 2 [(96476377433,1,.n 2 [(12059547179,1,.n 2 [(57839,1,.n 2 [(239,1,.s),(11,2,.s)]),(281,1,.s)])])]),
  (17,.n 2 [(155790203,1,.n 2 [(2105273,1,.n 2 [(653,1,.s),(31,1,.s)])]),(4993907,1,.n 2 [(31607,1,.n 2 [(15803,1,.n 2 [(7901,1,.s)])])])]),
  (15,.n 2 [(451913549549609167,1,.n 2 [(1054321,1,.n 2 [(191,1,.s),(23,1,.s)]),(114713,1,.n 2 [(1103,1,.s)])])]),
  (10,.n 2 [(117999636836307913,1,.n 2 [(1494881,1,.n 2 [(9343,1,.s)]),(617,1,.s)])]),
  (5,.n 2 [(2417029229,1,.n 2 [(2593379,1,.n 2 [(1296689,1,.n 2 [(81043,1,.n 2 [(1039,1,.s)])])])]),(1040947421,1,.n 2 [(52047371,1,.n 2 [(1451,1,.s),(211,1,.s)])])]),
  (16,.n 2 [(310781109262649,1,.n 2 [(523,2,.s),(4447,1,.s)])]),
  (7,.n 2 [(656347064573,1,.n 2 [(164086766143,1,.n 2 [(2103676489,1,.n 2 [(9739243,1,.n 2 [(12583,1,.n 2 [(233,1,.s)])])])])])]),
  (2,.n 2 [(483212339,1,.n 2 [(26489,1,.n 2 [(43,1,.s),(11,1,.s)])]),(455417849,1,.n 2 [(2475097,1,.n 2 [(7933,1,.s)])])]),
  (18,.n 2 [(8526860713764329077,1,.n 2 [(125676907,1,.n 2 [(1102429,1,.n 2 [(271,1,.s),(113,1,.s)])]),(47543,1,.n 2 [(2161,1,.s)])])]),
  (25,.n 2 [(178972608502243,1,.n 2 [(20788177,1,.n 2 [(433087,1,.n 3 [(131,1,.s),(29,1,.s)])])])]),
  (4,.n 2 [(3451654796082169978709,1,.n 2 [(1814090139697949,1,.n 2 [(887519637817,1,.n 2 [(57709,1,.n 2 [(229,1,.s),(3,2,.s)]),(2953,1,.s)])])])]),
  (7,.n 2 [(66067978243,1,.n 2 [(3152399,1,.n 2 [(1777,1,.s)])]),(108318733,1,.n 2 [(9026561,1,.n 3 [(2,10,.s),(43,1,.s)])])]),
  (43,.n 2 [(6309211183294007959,1,.n 2 [(27175771457,1,.n 2 [(424621429,1,.n 2 [(41777,1,.n 2 [(373,1,.s)])])])])]),
  (23,.n 2 [(1064457067997,1,.n 2 [(9795497,1,.n 2 [(1224437,1,.n 2 [(16111,1,.n 2 [(179,1,.s)])])])])]),
  (3,.n 2 [(23516871627121,1,.n 2 [(19104497,1,.n 2 [(1194031,1,.n 2 [(13267,1,.n 2 [(67,1,.s),(11,1,.s)])])])])])
]

private def checkChunk (qVal : ℕ) : ℕ → List (ℕ × PockCert) → Bool
  | _, [] => true
  | n, (k, cert) :: rest =>
    Nat.blt 0 k && Nat.blt k n && Nat.ble n 1000 &&
    checkCert 12 (pow2 k - 1 + lane 450 qVal (n - k)) cert &&
    checkChunk qVal (n + 1) rest

private lemma checkChunk_sound (qVal : ℕ)
    (hq : Packed 450 1001 (fun m => (qSet 1000 m).card) qVal) :
    ∀ (start : ℕ) (xs : List (ℕ × PockCert)),
      checkChunk qVal start xs = true →
      ∀ n : ℕ, start ≤ n → n < start + xs.length →
        0 < OMA.S_oeis_a233390.a n
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | start, (k, cert) :: rest, h, n, h1, h2 => by
    unfold checkChunk at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hk0, hkn⟩, hn1000⟩, hcert⟩, hrest⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hpr := checkCert_sound 12 _ cert hcert
      have h25 : 2 ^ 25 = 33554432 := by decide
      rw [pow2_eq k (by omega),
          packed_lane 450 1001 _ qVal hq (start - k) (by omega) (by omega) (by omega),
          qSet_eq_distincts 1000 (start - k) (by omega)] at hpr
      unfold OMA.S_oeis_a233390.a OMA.S_oeis_a233390.q
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk0, hkn⟩, hpr⟩⟩
    · exact checkChunk_sound qVal hq (start + 1) rest hrest n (by omega) (by simp at h2; omega)

private def allChunks : List (ℕ × List (ℕ × PockCert)) := [(2, chunk0), (102, chunk1), (202, chunk2), (302, chunk3), (402, chunk4), (502, chunk5), (602, chunk6), (702, chunk7), (802, chunk8), (902, chunk9)]

private def qValComp : ℕ :=
  runQBlocks (pow2 (450 * 1001)) (pow2 450) (pow2 (450 * 100)) 10 (pow2 450) 1

private def checkAll : Bool :=
  allChunks.all (fun (start, xs) => checkChunk qValComp start xs)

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

end OMA_oeis_a233390_R1_H1

theorem OMA.solution : OMA.R_oeis_a233390_R1.H1 := by
  have hok := OMA_oeis_a233390_R1_H1.checkAll_ok
  unfold OMA_oeis_a233390_R1_H1.checkAll at hok
  simp only [List.all_eq_true] at hok
  have hQ0 := OMA_oeis_a233390_R1_H1.packed_init 450 1001 (by decide) (by decide)
    (fun n => (OMA_oeis_a233390_R1_H1.qSet 0 n).card) OMA_oeis_a233390_R1_H1.qSet_zero
  have hQ := OMA_oeis_a233390_R1_H1.runQBlocks_sound
    (OMA_oeis_a233390_R1_H1.pow2 (450 * 1001)) (OMA_oeis_a233390_R1_H1.pow2 450)
    (OMA_oeis_a233390_R1_H1.pow2 (450 * 100))
    (OMA_oeis_a233390_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a233390_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a233390_R1_H1.pow2_eq _ (by decide))
    10 0 (OMA_oeis_a233390_R1_H1.pow2 450) 1
    (OMA_oeis_a233390_R1_H1.pow2_eq _ (by decide)) hQ0
  intro n hn1 hn1000
  obtain ⟨⟨start, xs⟩, hmem, hlo, hhi⟩ := OMA_oeis_a233390_R1_H1.mem_allChunks_cover n hn1 hn1000
  exact OMA_oeis_a233390_R1_H1.checkChunk_sound
    OMA_oeis_a233390_R1_H1.qValComp hQ
    start xs (hok _ hmem) n hlo hhi
