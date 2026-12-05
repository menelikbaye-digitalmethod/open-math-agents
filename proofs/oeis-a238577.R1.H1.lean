import OMAReductions.R_oeis_a238577_R1

-- Step oeis-a238577.R1.H1: hypothesis H1 of reduction oeis-a238577.R1
-- Credit: @pankajarm (maha1)
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 300 → 0 < a n ∧ (a n = 1 → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 20)

namespace OMA_oeis_a238577_R1_H1

open Finset OMA.S_oeis_a238577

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
        · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
        · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
        · intro n hn; simp only [Finset.mem_Ico] at hn; omega
        · intro i _; omega
        · intro n hn; simp only [Finset.mem_Ico] at hn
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
    · rintro rfl; simp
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

private lemma qSet_card_lt (M n : ℕ) (hn : n < 301) : (qSet M n).card < 2 ^ 302 := by
  have hle1 : (qSet M n).card ≤ Fintype.card (Nat.Partition n) := by
    calc (qSet M n).card ≤ (Finset.univ : Finset (Nat.Partition n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Nat.Partition n) := Finset.card_univ
  have hle2 : Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
    Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
  rw [composition_card] at hle2
  have hlt : 2 ^ (n - 1) < 2 ^ 302 := Nat.pow_lt_pow_right (by decide) (by omega)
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

private lemma pCap_card_lt (M c n : ℕ) (hn : n < 301) : (pCap M c n).card < 2 ^ 302 := by
  have hle1 : (pCap M c n).card ≤ Fintype.card (Nat.Partition n) := by
    calc (pCap M c n).card ≤ (Finset.univ : Finset (Nat.Partition n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Nat.Partition n) := Finset.card_univ
  have hle2 : Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
    Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
  rw [composition_card] at hle2
  have hlt : 2 ^ (n - 1) < 2 ^ 302 := Nat.pow_lt_pow_right (by decide) (by omega)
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

/-! ### Part 3: Pure-GMP DP runners for `q(0..300)` and `p(0..300)` -/

private def runQGo (modQ stepMul : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, V => V
  | len + 1, sh, V =>
    let V' := (V + V * sh) % modQ
    runQGo modQ stepMul len (sh * stepMul) V'

private def runQBlocks (modQ stepMul step30 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, V => V
  | b + 1, sh, V =>
    let V' := runQGo modQ stepMul 30 sh V
    runQBlocks modQ stepMul step30 b (sh * step30) V'

private lemma runQGo_sound (modQ stepMul : ℕ) (hmod : modQ = 2 ^ (302 * 301))
    (hstep : stepMul = 2 ^ 302) :
    ∀ len M sh V : ℕ,
      sh = 2 ^ (302 * (M + 1)) →
      Packed 302 301 (fun n => (qSet M n).card) V →
      Packed 302 301 (fun n => (qSet (M + len) n).card) (runQGo modQ stepMul len sh V)
  | 0, M, _, V, _, hP => hP
  | len + 1, M, sh, V, hsh, hP => by
    unfold runQGo
    have hbnd : ∀ n < 301, (qSet M n).card + (if M + 1 ≤ n then (qSet M (n - (M + 1))).card else 0) < 2 ^ 302 := by
      intro n hn
      rw [← qSet_succ M n]
      exact qSet_card_lt (M + 1) n hn
    have hP1 := packed_add_shift 302 301 (M + 1) (fun n => (qSet M n).card) V hP (by omega) hbnd
    have hfun : (fun n => (qSet M n).card + if M + 1 ≤ n then (qSet M (n - (M + 1))).card else 0) =
        (fun n => (qSet (M + 1) n).card) := by
      funext n; exact (qSet_succ M n).symm
    rw [hfun, ← hsh, ← hmod] at hP1
    have hsh' : sh * stepMul = 2 ^ (302 * (M + 1 + 1)) := by
      rw [hsh, hstep, ← pow_add, show 302 * (M + 1) + 302 = 302 * (M + 1 + 1) by ring]
    have hres := runQGo_sound modQ stepMul hmod hstep len (M + 1) (sh * stepMul) _ hsh' hP1
    rwa [show M + 1 + len = M + (len + 1) by omega] at hres

private lemma runQBlocks_sound (modQ stepMul step30 : ℕ) (hmod : modQ = 2 ^ (302 * 301))
    (hstep : stepMul = 2 ^ 302) (h30 : step30 = 2 ^ (302 * 30)) :
    ∀ b M sh V : ℕ,
      sh = 2 ^ (302 * (M + 1)) →
      Packed 302 301 (fun n => (qSet M n).card) V →
      Packed 302 301 (fun n => (qSet (M + b * 30) n).card) (runQBlocks modQ stepMul step30 b sh V)
  | 0, M, _, V, _, hP => by simpa [runQBlocks] using hP
  | b + 1, M, sh, V, hsh, hP => by
    unfold runQBlocks
    have hP1 := runQGo_sound modQ stepMul hmod hstep 30 M sh V hsh hP
    have hsh' : sh * step30 = 2 ^ (302 * (M + 30 + 1)) := by
      rw [hsh, h30, ← pow_add, show 302 * (M + 1) + 302 * 30 = 302 * (M + 30 + 1) by ring]
    have hres := runQBlocks_sound modQ stepMul step30 hmod hstep h30 b (M + 30) (sh * step30) _ hsh' hP1
    rwa [show M + 30 + b * 30 = M + (b + 1) * 30 by omega] at hres

private def runPCap (modP M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, V => V
  | steps + 1, c, sh, V =>
    if Nat.blt 300 (c * M) then V
    else
      let V' := (V + V * sh) % modP
      runPCap modP M steps (2 * c) (sh * sh) V'

private def runPRange (modP stepP : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, V => V
  | len + 1, M, sh, V =>
    let V' := runPCap modP (M + 1) 9 1 sh V
    runPRange modP stepP len (M + 1) (sh * stepP) V'

private def runPBlocks (modP stepP step30 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, V => V
  | b + 1, M, sh, V =>
    let V' := runPRange modP stepP 30 M sh V
    runPBlocks modP stepP step30 b (M + 30) (sh * step30) V'

private lemma runPCap_sound (modP M : ℕ) (hmod : modP = 2 ^ (302 * 301)) (hM : 1 ≤ M) :
    ∀ steps c sh V : ℕ,
      1 ≤ c →
      300 < 2 ^ steps * c * M →
      sh = 2 ^ (302 * (c * M)) →
      Packed 302 301 (fun n => (pCap M c n).card) V →
      Packed 302 301 (fun n => (pSet M n).card) (runPCap modP M steps c sh V)
  | 0, c, _, V, _, hlt, _, hP => by
    have hlt' : 300 < c * M := by simpa using hlt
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
    · have hlt' : 300 < c * M := Nat.blt_eq.mp hstop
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
    · have hbnd : ∀ n < 301, (pCap M c n).card + (if c * M ≤ n then (pCap M c (n - c * M)).card else 0) < 2 ^ 302 := by
        intro n hn
        rw [← pCap_double M c n hM hc]
        exact pCap_card_lt M (2 * c) n hn
      have hP1 := packed_add_shift 302 301 (c * M) (fun n => (pCap M c n).card) V hP (by nlinarith) hbnd
      have hfun : (fun n => (pCap M c n).card + if c * M ≤ n then (pCap M c (n - c * M)).card else 0) =
          (fun n => (pCap M (2 * c) n).card) := by
        funext n; exact (pCap_double M c n hM hc).symm
      rw [hfun, ← hsh, ← hmod] at hP1
      have hsh' : sh * sh = 2 ^ (302 * (2 * c * M)) := by
        rw [hsh, ← pow_add, show 302 * (c * M) + 302 * (c * M) = 302 * (2 * c * M) by ring]
      have hlt2 : 300 < 2 ^ steps * (2 * c) * M := by
        have : 2 ^ (steps + 1) * c * M = 2 ^ steps * (2 * c) * M := by ring
        omega
      exact runPCap_sound modP M hmod hM steps (2 * c) (sh * sh) _ (by omega) hlt2 hsh' hP1

private lemma runPRange_sound (modP stepP : ℕ) (hmod : modP = 2 ^ (302 * 301))
    (hstep : stepP = 2 ^ 302) :
    ∀ len M sh V : ℕ,
      sh = 2 ^ (302 * (M + 1)) →
      Packed 302 301 (fun n => (pSet M n).card) V →
      Packed 302 301 (fun n => (pSet (M + len) n).card) (runPRange modP stepP len M sh V)
  | 0, M, _, V, _, hP => hP
  | len + 1, M, sh, V, hsh, hP => by
    unfold runPRange
    have hP0 : Packed 302 301 (fun n => (pCap (M + 1) 1 n).card) V := by
      have hfun : (fun n => (pCap (M + 1) 1 n).card) = (fun n => (pSet M n).card) := by
        funext n; rw [pCap_one]
      rwa [hfun]
    have hlt512 : 300 < 2 ^ 9 * 1 * (M + 1) := by
      have : 2 ^ 9 = 512 := by decide
      omega
    have hP1 := runPCap_sound modP (M + 1) hmod (by omega) 9 1 sh V (by decide) hlt512 (by simpa using hsh) hP0
    have hsh' : sh * stepP = 2 ^ (302 * (M + 1 + 1)) := by
      rw [hsh, hstep, ← pow_add, show 302 * (M + 1) + 302 = 302 * (M + 1 + 1) by ring]
    have hres := runPRange_sound modP stepP hmod hstep len (M + 1) (sh * stepP) _ hsh' hP1
    rwa [show M + 1 + len = M + (len + 1) by omega] at hres

private lemma runPBlocks_sound (modP stepP step30 : ℕ) (hmod : modP = 2 ^ (302 * 301))
    (hstep : stepP = 2 ^ 302) (h30 : step30 = 2 ^ (302 * 30)) :
    ∀ b M sh V : ℕ,
      sh = 2 ^ (302 * (M + 1)) →
      Packed 302 301 (fun n => (pSet M n).card) V →
      Packed 302 301 (fun n => (pSet (M + b * 30) n).card) (runPBlocks modP stepP step30 b M sh V)
  | 0, M, _, V, _, hP => by simpa [runPBlocks] using hP
  | b + 1, M, sh, V, hsh, hP => by
    unfold runPBlocks
    have hP1 := runPRange_sound modP stepP hmod hstep 30 M sh V hsh hP
    have hsh' : sh * step30 = 2 ^ (302 * (M + 30 + 1)) := by
      rw [hsh, h30, ← pow_add, show 302 * (M + 1) + 302 * 30 = 302 * (M + 30 + 1) by ring]
    have hres := runPBlocks_sound modP stepP step30 hmod hstep h30 b (M + 30) (sh * step30) _ hsh' hP1
    rwa [show M + 30 + b * 30 = M + (b + 1) * 30 by omega] at hres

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
  powModGo m 60 (b % m) e (1 % m)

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

private lemma powMod_eq (b e m : ℕ) (he : e < 4 ^ 60) :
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
      exact hgo 60 _ _ _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hm))
  have hmod : powMod b e m % m = (b ^ e) % m := by
    unfold powMod
    rw [powModGo_eq m 60 (b % m) e (1 % m) he]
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
    exact Nat.le_of_dvd (by have := hqp.two_le; omega) (dvd_trans hF_dvd_d hd_dvd_qm1)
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
      if Nat.ble 2 P && Nat.blt P (F * F) && Nat.blt P (pow2 120) && Nat.beq ((P - 1) % F) 0 then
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
    (hPlt : P < 4 ^ 60) :
    powMod (powMod a ((P - 1) / F) P) (F / r) P = (a ^ ((P - 1) / r)) % P := by
  have h1 : (P - 1) / F < 4 ^ 60 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have h2 : F / r < 4 ^ 60 := by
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
      have h3' : P - 1 = r * (k * m) := by rw [hm, hk]; ring
      have h4' : (P - 1) / r = k * m := by
        rw [h3', Nat.mul_div_cancel_left (k * m) (Nat.pos_of_ne_zero hr0)]
      rw [h1', h2', h4', Nat.mul_comm]
  rw [hexp]

private lemma mem_dvd_prodF : ∀ (fs : List (ℕ × ℕ × PockCert)) (r e : ℕ) (c : PockCert),
    (r, e, c) ∈ fs → 1 ≤ e → r ∣ prodF fs
  | [], _, _, _, hmem, _ => by simp at hmem
  | (r', e', c') :: rest, r, e, c, hmem, he => by
    simp only [List.mem_cons] at hmem
    simp only [prodF]
    rcases hmem with hEq | hrest
    · cases hEq
      have hd : r' ∣ r' ^ e' := dvd_pow_self r' (by omega)
      exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_right (mem_dvd_prodF rest r e c hrest he) _

private lemma checkCert_sound : ∀ fuel P c, checkCert fuel P c = true → P.Prime
  | 0, _, _, h => by simp [checkCert] at h
  | _ + 1, P, .s, h => isPrime10000_sound P h
  | fuel + 1, P, .n a fs, h => by
    unfold checkCert at h
    cases fs with
    | nil => simp at h
    | cons hd rest =>
      rcases hd with ⟨r0, e0, c0⟩
      dsimp only at h
      split_ifs at h with hcond
      · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hcond
        obtain ⟨⟨⟨hP2, hFsq⟩, hPlt0⟩, hFdvd0⟩ := hcond
        have hPlt : P < 4 ^ 60 := by
          rw [pow2_eq 120 (by decide)] at hPlt0
          have : (4 : ℕ) ^ 60 = 2 ^ 120 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
          omega
        have hFdvd : prodF ((r0, e0, c0) :: rest) ∣ P - 1 := Nat.dvd_of_mod_eq_zero hFdvd0
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨he0, ht0_1⟩, ht0_gcd⟩, hfermat0⟩, hc0⟩, hrest⟩ := h
        have hr0_prime : r0.Prime := checkCert_sound fuel r0 c0 hc0
        have hall_prime : ∀ x ∈ (r0, e0, c0) :: rest, x.1.Prime := by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hxrest
          · exact hr0_prime
          · rcases x with ⟨r, e, c⟩
            exact checkCert_sound fuel r c (hrest (r, e, c) hxrest).2
        have hF1 : 1 ≤ prodF ((r0, e0, c0) :: rest) := prodF_pos _ hall_prime
        have hr0_dvd : r0 ∣ prodF ((r0, e0, c0) :: rest) :=
          mem_dvd_prodF ((r0, e0, c0) :: rest) r0 e0 c0 (by simp) he0
        have ht0_eq : powMod (powMod a ((P - 1) / prodF ((r0, e0, c0) :: rest)) P)
            (prodF ((r0, e0, c0) :: rest) / r0) P = (a ^ ((P - 1) / r0)) % P :=
          powMod_u_eq P _ a r0 hP2 hFdvd hr0_dvd hPlt
        have hfermat : (a ^ (P - 1)) % P = 1 := by
          have hr0_lt : r0 < 4 ^ 60 := by
            have h1 : r0 ≤ prodF ((r0, e0, c0) :: rest) := Nat.le_of_dvd (by omega) hr0_dvd
            have h2 : prodF ((r0, e0, c0) :: rest) ≤ P - 1 := Nat.le_of_dvd (by omega) hFdvd
            omega
          rw [ht0_eq, powMod_eq _ r0 P hr0_lt, ← Nat.pow_mod, ← pow_mul] at hfermat0
          have hmul : (P - 1) / r0 * r0 = P - 1 :=
            Nat.div_mul_cancel (dvd_trans hr0_dvd hFdvd)
          rwa [hmul] at hfermat0
        refine pocklington_prime P (prodF ((r0, e0, c0) :: rest)) a hP2 hF1 hFsq hFdvd hfermat ?_
        intro r hrp hrdvd
        obtain ⟨⟨r', e', c'⟩, hmem, hreq⟩ := prime_dvd_prodF ((r0, e0, c0) :: rest) r hrp hall_prime hrdvd
        dsimp only at hreq
        subst hreq
        simp only [List.mem_cons] at hmem
        rcases hmem with hEq | hmem_rest
        · cases hEq
          rw [ht0_eq] at ht0_gcd ht0_1
          exact ⟨ht0_gcd, ht0_1⟩
        · obtain ⟨⟨⟨he', ht1⟩, htgcd⟩, _⟩ := hrest (r', e', c') hmem_rest
          have hr'_dvd : r' ∣ prodF ((r0, e0, c0) :: rest) :=
            mem_dvd_prodF ((r0, e0, c0) :: rest) r' e' c' (by simp [hmem_rest]) he'
          have ht_eq := powMod_u_eq P (prodF ((r0, e0, c0) :: rest)) a r' hP2 hFdvd hr'_dvd hPlt
          rw [ht_eq] at htgcd ht1
          exact ⟨htgcd, ht1⟩

/-! ### Part 5: Per-`n` witness table and chunk checker -/

private abbrev Entry := ℕ × PockCert × Option (ℕ × PockCert)

private def checkEntry (pVal qVal n : ℕ) : Entry → Bool
  | (k1, c1, opt2) =>
    let pn := lane 302 pVal n
    let pk1 := lane 302 pVal k1
    let qk1 := lane 302 qVal k1
    let ok1 := Nat.ble 1 k1 && Nat.ble k1 n && checkCert 8 (pn * qk1 * (pk1 - qk1) + 1) c1
    match opt2 with
    | none =>
      ok1 && (Nat.beq n 2 || Nat.beq n 3 || Nat.beq n 5 || Nat.beq n 20)
    | some (k2, c2) =>
      let pk2 := lane 302 pVal k2
      let qk2 := lane 302 qVal k2
      ok1 && Nat.blt k1 k2 && Nat.ble k2 n && checkCert 8 (pn * qk2 * (pk2 - qk2) + 1) c2

private def checkChunk (pVal qVal : ℕ) : ℕ → List Entry → Bool
  | _, [] => true
  | n, e :: rest =>
    checkEntry pVal qVal n e && checkChunk pVal qVal (n + 1) rest

private lemma lane_p_eq (pVal : ℕ)
    (hp : Packed 302 301 (fun m => (pSet 300 m).card) pVal)
    (m : ℕ) (hm : m ≤ 300) :
    lane 302 pVal m = pt m := by
  have h1 := packed_lane 302 301 (fun x => (pSet 300 x).card) pVal hp m (by omega)
    (by decide) (by omega)
  rw [h1, pSet_eq_univ 300 m hm]
  rfl

private lemma lane_q_eq (qVal : ℕ)
    (hq : Packed 302 301 (fun m => (qSet 300 m).card) qVal)
    (m : ℕ) (hm : m ≤ 300) :
    lane 302 qVal m = q m := by
  have h1 := packed_lane 302 301 (fun x => (qSet 300 x).card) qVal hq m (by omega)
    (by decide) (by omega)
  rw [h1, qSet_eq_distincts 300 m hm]
  rfl

private lemma checkEntry_sound (pVal qVal : ℕ)
    (hp : Packed 302 301 (fun m => (pSet 300 m).card) pVal)
    (hq : Packed 302 301 (fun m => (qSet 300 m).card) qVal)
    (n : ℕ) (hn : n ≤ 300) (e : Entry) (h : checkEntry pVal qVal n e = true) :
    0 < a n ∧ (a n = 1 → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 20) := by
  rcases e with ⟨k1, c1, opt2⟩
  unfold checkEntry at h
  cases opt2 with
  | none =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨hk1_lo, hk1_hi⟩, hc1⟩, hspec⟩ := h
    have hp1 : (pt n * q k1 * r k1 + 1).Prime := by
      have hpr := checkCert_sound 8 _ c1 hc1
      rw [lane_p_eq pVal hp n hn, lane_p_eq pVal hp k1 (by omega),
          lane_q_eq qVal hq k1 (by omega)] at hpr
      exact hpr
    have hmem1 : k1 ∈ (Finset.Icc 1 n).filter (fun k => (pt n * q k * r k + 1).Prime) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1_lo, hk1_hi⟩, hp1⟩
    refine ⟨Finset.card_pos.mpr ⟨k1, hmem1⟩, fun _ => ?_⟩
    rcases hspec with ((h2 | h3) | h5) | h20
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h5))
    · exact Or.inr (Or.inr (Or.inr h20))
  | some p2 =>
    rcases p2 with ⟨k2, c2⟩
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨hk1_lo, hk1_hi⟩, hc1⟩, hk12⟩, hk2_hi⟩, hc2⟩ := h
    have hp1 : (pt n * q k1 * r k1 + 1).Prime := by
      have hpr := checkCert_sound 8 _ c1 hc1
      rw [lane_p_eq pVal hp n hn, lane_p_eq pVal hp k1 (by omega),
          lane_q_eq qVal hq k1 (by omega)] at hpr
      exact hpr
    have hp2 : (pt n * q k2 * r k2 + 1).Prime := by
      have hpr := checkCert_sound 8 _ c2 hc2
      rw [lane_p_eq pVal hp n hn, lane_p_eq pVal hp k2 (by omega),
          lane_q_eq qVal hq k2 (by omega)] at hpr
      exact hpr
    have hmem1 : k1 ∈ (Finset.Icc 1 n).filter (fun k => (pt n * q k * r k + 1).Prime) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1_lo, hk1_hi⟩, hp1⟩
    have hmem2 : k2 ∈ (Finset.Icc 1 n).filter (fun k => (pt n * q k * r k + 1).Prime) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk2_hi⟩, hp2⟩
    have hsub : ({k1, k2} : Finset ℕ) ⊆ (Finset.Icc 1 n).filter (fun k => (pt n * q k * r k + 1).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem1
      · exact hmem2
    have hcard : 2 ≤ a n := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair (by omega : k1 ≠ k2)] at hc
      exact hc
    exact ⟨by omega, fun h1 => by omega⟩

private lemma checkChunk_sound (pVal qVal : ℕ)
    (hp : Packed 302 301 (fun m => (pSet 300 m).card) pVal)
    (hq : Packed 302 301 (fun m => (qSet 300 m).card) qVal) :
    ∀ (start : ℕ) (xs : List Entry),
      checkChunk pVal qVal start xs = true →
      ∀ n : ℕ, start ≤ n → n < start + xs.length → n ≤ 300 →
      0 < a n ∧ (a n = 1 → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 20)
  | _, [], _, _, h1, h2, _ => by simp at h2; omega
  | start, e :: rest, h, n, h1, h2, hn => by
    unfold checkChunk at h
    rw [Bool.and_eq_true] at h
    obtain ⟨he, hrest⟩ := h
    by_cases heq : n = start
    · subst heq
      exact checkEntry_sound pVal qVal hp hq n hn e he
    · exact checkChunk_sound pVal qVal hp hq (start + 1) rest hrest n (by omega) (by simp at h2; omega) hn


private def chunk0 : List Entry := [
  (2, .s, none),
  (3, .s, none),
  (3, .s, some (4, .s)),
  (4, .s, none),
  (3, .s, some (4, .s)),
  (3, .s, some (5, .s)),
  (2, .s, some (6, .s)),
  (2, .s, some (3, .s)),
  (2, .s, some (9, .s)),
  (3, .s, some (4, .s)),
  (4, .s, some (7, .s)),
  (4, .s, some (5, .s)),
  (3, .s, some (4, .s)),
  (3, .s, some (5, .s)),
  (3, .s, some (6, .s)),
  (4, .s, some (6, .s)),
  (4, .s, some (5, .s)),
  (2, .s, some (5, .s)),
  (13, .n 2 [(83, 1, .s), (3, 3, .s)], none),
  (9, .n 5 [(11, 2, .s), (2, 7, .s)], some (11, .n 5 [(11, 2, .s), (2, 7, .s)])),
  (6, .n 5 [(167, 1, .s), (2, 3, .s)], some (7, .n 2 [(167, 1, .s), (5, 2, .s)])),
  (5, .n 2 [(251, 1, .s)], some (6, .n 2 [(251, 1, .s)])),
  (6, .n 2 [(7, 2, .s), (5, 2, .s)], some (8, .n 11 [(3, 3, .s), (2, 5, .s)])),
  (3, .s, some (5, .n 2 [(89, 1, .s), (11, 1, .s)])),
  (2, .s, some (6, .n 2 [(29, 1, .s), (7, 2, .s)])),
  (2, .s, some (4, .n 2 [(43, 1, .s), (7, 1, .s)])),
  (2, .s, some (5, .n 2 [(13, 2, .s), (11, 1, .s)])),
  (7, .n 2 [(83, 1, .s), (5, 3, .s)], some (8, .n 7 [(83, 1, .s), (2, 5, .s)])),
  (6, .n 2 [(467, 1, .s)], some (11, .n 5 [(467, 1, .s), (2, 6, .s)])),
  (7, .n 2 [(311, 1, .s), (5, 2, .s)], some (8, .n 5 [(311, 1, .s), (2, 6, .s)])),
  (3, .n 2 [(23, 1, .s), (11, 2, .s)], some (5, .n 2 [(23, 1, .s), (11, 2, .s)])),
  (3, .n 2 [(23, 1, .s), (7, 2, .s)], some (4, .n 3 [(7, 2, .s), (3, 3, .s)])),
  (6, .n 2 [(1231, 1, .s)], some (11, .n 7 [(1231, 1, .s), (2, 5, .s)])),
  (5, .n 2 [(41, 1, .s), (11, 2, .s)], some (8, .n 2 [(41, 1, .s), (11, 2, .s)])),
  (11, .n 2 [(17977, 1, .n 5 [(107, 1, .s), (2, 3, .s)])], some (32, .n 2 [(17977, 1, .n 5 [(107, 1, .s), (2, 3, .s)]), (379, 1, .s)])),
  (6, .n 2 [(281, 1, .s), (7, 2, .s)], some (29, .n 3 [(281, 1, .s), (139, 1, .s), (2, 8, .s)])),
  (7, .n 2 [(11, 2, .s), (5, 3, .s)], some (10, .n 3 [(11, 2, .s), (2, 6, .s)])),
  (4, .n 5 [(11, 1, .s), (3, 5, .s)], some (14, .n 3 [(113, 1, .s), (11, 2, .s)])),
  (2, .n 3 [(127, 1, .s), (7, 2, .s)], some (5, .n 5 [(127, 1, .s), (7, 2, .s)])),
  (8, .n 13 [(193, 1, .s), (2, 5, .s)], some (10, .n 19 [(193, 1, .s), (2, 6, .s)])),
  (3, .n 2 [(2417, 1, .s)], some (7, .n 2 [(2417, 1, .s)])),
  (7, .n 2 [(71, 1, .s), (3, 4, .s)], some (8, .n 6 [(71, 1, .s), (3, 5, .s)])),
  (4, .n 2 [(97, 1, .s), (31, 1, .s)], some (6, .n 2 [(97, 1, .s), (31, 1, .s)])),
  (5, .n 2 [(1087, 1, .s)], some (18, .n 2 [(1087, 1, .s), (113, 1, .s)])),
  (7, .n 2 [(241, 1, .s), (73, 1, .s)], some (19, .n 2 [(241, 1, .s), (109, 1, .s), (3, 4, .s)])),
  (5, .n 2 [(67, 1, .s), (7, 2, .s)], some (7, .n 2 [(67, 1, .s), (7, 2, .s)])),
  (4, .n 2 [(7013, 1, .s)], some (10, .n 2 [(7013, 1, .s)])),
  (3, .n 2 [(631, 1, .s)], some (4, .n 2 [(631, 1, .s), (5, 2, .s)])),
  (5, .n 2 [(9283, 1, .s)], some (8, .n 2 [(9283, 1, .s)])),
  (9, .n 2 [(661, 1, .s), (11, 3, .s)], some (19, .n 2 [(661, 1, .s), (11, 2, .s)]))
]

private def chunk1 : List Entry := [
  (16, .n 5 [(199, 1, .s), (53, 1, .s), (2, 5, .s)], some (18, .n 2 [(113, 1, .s), (53, 1, .s), (23, 2, .s)])),
  (3, .n 2 [(5237, 1, .s)], some (6, .n 2 [(5237, 1, .s)])),
  (6, .n 2 [(59, 1, .s), (17, 1, .s), (7, 2, .s)], some (13, .n 2 [(83, 1, .s), (59, 1, .s), (17, 1, .s)])),
  (2, .n 2 [(227, 1, .s), (71, 1, .s)], some (4, .n 2 [(227, 1, .s), (71, 1, .s)])),
  (10, .n 3 [(1019, 1, .s), (2, 6, .s)], some (13, .n 2 [(1019, 1, .s), (83, 1, .s)])),
  (3, .n 2 [(102359, 1, .n 2 [(839, 1, .s)])], some (5, .n 2 [(102359, 1, .n 2 [(839, 1, .s)])])),
  (3, .n 2 [(3251, 1, .s)], some (5, .n 2 [(3251, 1, .s)])),
  (2, .n 2 [(199, 1, .s), (19, 1, .s)], some (13, .n 2 [(199, 1, .s), (83, 1, .s), (19, 1, .s)])),
  (4, .n 2 [(409, 1, .s), (139, 1, .s)], some (18, .n 2 [(409, 1, .s), (139, 1, .s), (113, 1, .s)])),
  (17, .n 2 [(971, 1, .s), (37, 1, .s), (7, 2, .s)], some (19, .n 2 [(971, 1, .s), (109, 1, .s), (3, 4, .s)])),
  (31, .n 2 [(3251, 1, .s), (2273, 1, .s)], some (45, .n 3 [(43543, 1, .n 2 [(59, 1, .s), (41, 1, .s)]), (2, 14, .s)])),
  (7, .n 2 [(4441, 1, .s), (113, 1, .s)], some (37, .n 2 [(6959, 1, .s), (4441, 1, .s)])),
  (8, .n 2 [(223, 1, .s), (71, 1, .s)], some (35, .n 2 [(2383, 1, .s), (223, 1, .s), (71, 1, .s)])),
  (5, .n 2 [(1006279, 1, .n 2 [(97, 1, .s), (19, 1, .s)])], some (9, .n 2 [(1006279, 1, .n 2 [(97, 1, .s), (19, 1, .s)])])),
  (9, .n 3 [(137, 1, .s), (2, 10, .s)], some (11, .n 7 [(137, 1, .s), (2, 10, .s)])),
  (3, .n 2 [(2269, 1, .s), (1181, 1, .s)], some (43, .n 2 [(61651, 1, .n 2 [(137, 1, .s), (5, 2, .s)]), (2269, 1, .s)])),
  (4, .n 2 [(4201, 1, .s), (7, 2, .s)], some (17, .n 2 [(4201, 1, .s), (7, 3, .s)])),
  (13, .n 2 [(1109, 1, .s), (641, 1, .s)], some (38, .n 2 [(3593, 1, .s), (1109, 1, .s), (641, 1, .s)])),
  (2, .n 2 [(439, 1, .s), (97, 1, .s)], some (4, .n 2 [(439, 1, .s), (97, 1, .s)])),
  (9, .n 2 [(313147, 1, .n 2 [(1933, 1, .s)])], some (14, .n 2 [(313147, 1, .n 2 [(1933, 1, .s)])])),
  (31, .n 2 [(3527, 1, .s), (3251, 1, .s)], some (34, .n 3 [(3527, 1, .s), (347, 1, .s), (2, 10, .s)])),
  (29, .n 3 [(2053, 1, .s), (139, 1, .s), (2, 8, .s)], some (73, .n 2 [(166099, 1, .n 2 [(47, 1, .s), (31, 1, .s)]), (2053, 1, .s), (953, 1, .s)])),
  (3, .n 2 [(1289, 1, .s), (5, 3, .s)], some (8, .n 7 [(1289, 1, .s), (2, 7, .s)])),
  (5, .n 17 [(191, 1, .s), (23, 1, .s), (2, 5, .s)], some (6, .n 5 [(191, 1, .s), (7, 2, .s), (2, 5, .s)])),
  (5, .n 2 [(1327013, 1, .n 2 [(331753, 1, .n 2 [(601, 1, .s)])])], some (30, .n 2 [(1327013, 1, .n 2 [(331753, 1, .n 2 [(601, 1, .s)])]), (1327, 1, .s)])),
  (5, .n 2 [(10619863, 1, .n 2 [(160907, 1, .n 2 [(1871, 1, .s)])])], some (12, .n 2 [(10619863, 1, .n 2 [(160907, 1, .n 2 [(1871, 1, .s)])])])),
  (5, .n 2 [(2677, 1, .s), (103, 1, .s)], some (15, .n 2 [(2677, 1, .s), (149, 1, .s)])),
  (12, .n 2 [(1601, 1, .s), (173, 1, .s)], some (13, .n 2 [(1601, 1, .s), (173, 1, .s)])),
  (4, .n 2 [(1933, 1, .s), (227, 1, .s)], some (8, .n 2 [(1933, 1, .s), (227, 1, .s)])),
  (6, .n 2 [(1636757, 1, .n 2 [(37199, 1, .n 2 [(2657, 1, .s)])])], some (11, .n 2 [(1636757, 1, .n 2 [(37199, 1, .n 2 [(2657, 1, .s)])])])),
  (8, .n 2 [(1087, 1, .s), (7, 3, .s)], some (32, .n 2 [(1087, 1, .s), (379, 1, .s), (7, 4, .s)])),
  (5, .n 2 [(303097, 1, .n 2 [(173, 1, .s), (73, 1, .s)])], some (10, .n 2 [(303097, 1, .n 2 [(173, 1, .s), (73, 1, .s)])])),
  (8, .n 19 [(9281, 1, .s), (2, 7, .s)], some (9, .n 2 [(9281, 1, .s), (11, 2, .s)])),
  (4, .n 2 [(249317, 1, .n 2 [(397, 1, .s), (157, 1, .s)])], some (9, .n 2 [(249317, 1, .n 2 [(397, 1, .s), (157, 1, .s)])])),
  (4, .n 2 [(491, 1, .s), (41, 1, .s)], some (11, .n 2 [(491, 1, .s), (41, 1, .s), (37, 1, .s)])),
  (5, .n 2 [(3535243, 1, .n 2 [(589207, 1, .n 2 [(347, 1, .s), (283, 1, .s)])])], some (12, .n 2 [(3535243, 1, .n 2 [(589207, 1, .n 2 [(347, 1, .s), (283, 1, .s)])])])),
  (7, .n 2 [(431, 1, .s), (137, 1, .s)], some (12, .n 2 [(431, 1, .s), (137, 1, .s), (83, 1, .s)])),
  (13, .n 2 [(40813, 1, .n 2 [(179, 1, .s), (19, 1, .s)]), (83, 1, .s)], some (58, .n 2 [(40813, 1, .n 2 [(179, 1, .s), (19, 1, .s)]), (25229, 1, .n 2 [(53, 1, .s), (17, 1, .s)])])),
  (5, .n 2 [(22901, 1, .n 2 [(229, 1, .s)]), (2473, 1, .s)], some (20, .n 2 [(22901, 1, .n 2 [(229, 1, .s)]), (2473, 1, .s)])),
  (6, .n 2 [(5927, 1, .s), (373, 1, .s)], some (12, .n 2 [(5927, 1, .s), (373, 1, .s)])),
  (7, .n 2 [(21517, 1, .n 2 [(163, 1, .s)]), (3371, 1, .s)], some (12, .n 2 [(21517, 1, .n 2 [(163, 1, .s)]), (3371, 1, .s)])),
  (11, .n 2 [(1390003, 1, .n 2 [(137, 1, .s), (89, 1, .s)])], some (12, .n 2 [(1390003, 1, .n 2 [(137, 1, .s), (89, 1, .s)])])),
  (4, .n 7 [(953, 1, .s), (17, 1, .s), (2, 4, .s)], some (7, .n 2 [(953, 1, .s), (5, 3, .s)])),
  (19, .n 2 [(369793, 1, .n 5 [(107, 1, .s), (2, 7, .s)]), (283, 1, .s)], some (28, .n 2 [(369793, 1, .n 5 [(107, 1, .s), (2, 7, .s)]), (283, 1, .s)])),
  (20, .n 3 [(563, 1, .s), (2, 17, .s)], some (28, .n 17 [(107, 1, .s), (7, 2, .s), (2, 15, .s)])),
  (2, .n 2 [(167, 1, .s), (131, 1, .s)], some (4, .n 2 [(167, 1, .s), (131, 1, .s), (29, 1, .s)])),
  (6, .n 2 [(1706797, 1, .n 3 [(521, 1, .s), (13, 1, .s)])], some (59, .n 2 [(1706797, 1, .n 3 [(521, 1, .s), (13, 1, .s)]), (205507, 1, .n 2 [(233, 1, .s), (7, 2, .s)])])),
  (45, .n 2 [(1353839, 1, .n 2 [(676919, 1, .n 2 [(1061, 1, .s)])]), (43543, 1, .n 2 [(59, 1, .s), (41, 1, .s)])], some (47, .n 2 [(1353839, 1, .n 2 [(676919, 1, .n 2 [(1061, 1, .s)])]), (4363, 1, .s)])),
  (13, .n 2 [(211, 1, .s), (89, 1, .s), (83, 1, .s)], some (34, .n 3 [(347, 1, .s), (211, 1, .s), (2, 12, .s)])),
  (3, .n 2 [(3459373, 1, .n 2 [(41183, 1, .n 2 [(349, 1, .s)])])], some (5, .n 2 [(3459373, 1, .n 2 [(41183, 1, .n 2 [(349, 1, .s)])])]))
]

private def chunk2 : List Entry := [
  (3, .n 2 [(33191, 1, .n 2 [(3319, 1, .s)])], some (5, .n 2 [(33191, 1, .n 2 [(3319, 1, .s)]), (2423, 1, .s)])),
  (8, .n 2 [(774997, 1, .n 2 [(131, 1, .s), (29, 1, .s)])], some (10, .n 2 [(774997, 1, .n 2 [(131, 1, .s), (29, 1, .s)])])),
  (5, .n 2 [(1847281, 1, .n 2 [(179, 1, .s), (43, 1, .s)])], some (11, .n 2 [(1847281, 1, .n 2 [(179, 1, .s), (43, 1, .s)])])),
  (48, .n 2 [(48121, 1, .n 2 [(401, 1, .s)]), (16831, 1, .n 3 [(17, 1, .s), (11, 1, .s)])], some (53, .n 2 [(324811, 1, .n 5 [(401, 1, .s), (3, 4, .s)]), (16831, 1, .n 3 [(17, 1, .s), (11, 1, .s)])])),
  (5, .n 2 [(8005757, 1, .n 2 [(3433, 1, .s)])], some (24, .n 2 [(8005757, 1, .n 2 [(3433, 1, .s)]), (1453, 1, .s)])),
  (3, .n 2 [(75521, 1, .n 3 [(59, 1, .s), (2, 8, .s)])], some (5, .n 2 [(75521, 1, .n 3 [(59, 1, .s), (2, 8, .s)])])),
  (13, .n 2 [(10988701, 1, .n 2 [(36629, 1, .n 2 [(9157, 1, .s)])])], some (19, .n 2 [(10988701, 1, .n 2 [(36629, 1, .n 2 [(9157, 1, .s)])])])),
  (4, .n 7 [(3347, 1, .s), (2, 8, .s)], some (9, .n 3 [(3347, 1, .s), (2, 11, .s)])),
  (26, .n 2 [(10711, 1, .n 2 [(17, 1, .s), (3, 2, .s)]), (4049, 1, .s)], some (28, .n 2 [(10711, 1, .n 2 [(17, 1, .s), (3, 2, .s)]), (4049, 1, .s)])),
  (13, .n 2 [(483229, 1, .n 2 [(433, 1, .s), (31, 1, .s)]), (83, 1, .s)], some (14, .n 2 [(483229, 1, .n 2 [(433, 1, .s), (31, 1, .s)]), (113, 1, .s)])),
  (2, .n 2 [(190250539, 1, .n 2 [(31708423, 1, .n 2 [(195731, 1, .n 3 [(23, 2, .s)])])])], some (6, .n 2 [(190250539, 1, .n 2 [(31708423, 1, .n 2 [(195731, 1, .n 3 [(23, 2, .s)])])])])),
  (2, .n 2 [(212844157, 1, .n 3 [(7019, 1, .s), (19, 2, .s)])], some (23, .n 2 [(212844157, 1, .n 3 [(7019, 1, .s), (19, 2, .s)])])),
  (4, .n 2 [(986581, 1, .n 3 [(29, 1, .s), (3, 5, .s)])], some (13, .n 2 [(986581, 1, .n 3 [(29, 1, .s), (3, 5, .s)]), (193, 1, .s)])),
  (8, .n 2 [(379, 1, .s), (229, 1, .s), (67, 1, .s)], some (16, .n 2 [(379, 1, .s), (229, 1, .s), (199, 1, .s)])),
  (4, .n 2 [(7823, 1, .s), (157, 1, .s)], some (13, .n 2 [(7823, 1, .s), (157, 1, .s), (11, 2, .s)])),
  (36, .n 2 [(615821, 1, .n 2 [(751, 1, .s), (41, 1, .s)]), (911, 1, .s)], some (46, .n 2 [(615821, 1, .n 2 [(751, 1, .s), (41, 1, .s)]), (17209, 1, .n 2 [(239, 1, .s)])])),
  (19, .n 2 [(827, 2, .s), (197, 1, .s)], some (28, .n 2 [(827, 2, .s), (197, 1, .s)])),
  (6, .n 2 [(30066703, 1, .n 2 [(2719, 1, .s), (97, 1, .s)])], some (8, .n 2 [(30066703, 1, .n 2 [(2719, 1, .s), (97, 1, .s)])])),
  (9, .n 2 [(981037, 1, .n 2 [(229, 1, .s), (17, 1, .s)])], some (30, .n 2 [(981037, 1, .n 2 [(229, 1, .s), (17, 1, .s)]), (1327, 1, .s)])),
  (51, .n 2 [(4460191, 1, .n 2 [(317, 1, .s), (67, 1, .s)]), (461, 1, .s)], some (103, .n 2 [(33834859, 1, .n 2 [(296797, 1, .n 2 [(24733, 1, .n 2 [(229, 1, .s)])])]), (4460191, 1, .n 2 [(317, 1, .s), (67, 1, .s)])])),
  (4, .n 2 [(15889, 1, .n 2 [(331, 1, .s)]), (9013, 1, .s)], some (42, .n 2 [(15889, 1, .n 2 [(331, 1, .s)]), (9013, 1, .s), (761, 1, .s)])),
  (10, .n 2 [(32308079, 1, .n 2 [(5419, 1, .s), (271, 1, .s)])], some (16, .n 2 [(32308079, 1, .n 2 [(5419, 1, .s), (271, 1, .s)])])),
  (4, .n 2 [(8731, 1, .s), (5, 3, .s)], some (34, .n 11 [(8731, 1, .s), (347, 1, .s), (2, 12, .s)])),
  (7, .n 2 [(433, 1, .s), (67, 1, .s), (59, 1, .s)], some (15, .n 3 [(433, 1, .s), (149, 1, .s), (3, 4, .s)])),
  (4, .n 2 [(26083, 1, .n 7 [(23, 1, .s), (3, 4, .s)]), (379, 1, .s)], some (21, .n 2 [(26083, 1, .n 7 [(23, 1, .s), (3, 4, .s)]), (379, 1, .s), (179, 1, .s)])),
  (7, .n 2 [(1062107, 1, .n 2 [(11299, 1, .n 2 [(269, 1, .s)])])], some (9, .n 2 [(1062107, 1, .n 2 [(11299, 1, .n 2 [(269, 1, .s)])])])),
  (8, .n 7 [(367, 1, .s), (317, 1, .s), (2, 8, .s)], some (27, .n 7 [(1409, 1, .s), (367, 1, .s), (2, 10, .s)])),
  (2, .n 2 [(2393, 1, .s), (157, 1, .s)], some (18, .n 2 [(2393, 1, .s), (157, 1, .s), (113, 1, .s)])),
  (9, .n 2 [(15551, 1, .n 2 [(311, 1, .s)]), (157, 1, .s)], some (16, .n 3 [(15551, 1, .n 2 [(311, 1, .s)]), (199, 1, .s), (2, 8, .s)])),
  (7, .n 3 [(3407, 1, .s), (7, 3, .s)], some (16, .n 3 [(3407, 1, .s), (7, 3, .s), (2, 9, .s)])),
  (10, .n 2 [(6620830889, 1, .n 2 [(11197, 1, .n 2 [(311, 1, .s)]), (10559, 1, .n 2 [(5279, 1, .s)])])], some (19, .n 2 [(6620830889, 1, .n 2 [(11197, 1, .n 2 [(311, 1, .s)]), (10559, 1, .n 2 [(5279, 1, .s)])])])),
  (2, .n 2 [(77359, 1, .n 2 [(12893, 1, .n 2 [(293, 1, .s)])]), (1319, 1, .s)], some (14, .n 2 [(77359, 1, .n 2 [(12893, 1, .n 2 [(293, 1, .s)])]), (1319, 1, .s)])),
  (5, .n 2 [(1077203, 1, .n 2 [(76943, 1, .n 2 [(73, 1, .s), (31, 1, .s)])])], some (6, .n 2 [(1077203, 1, .n 2 [(76943, 1, .n 2 [(73, 1, .s), (31, 1, .s)])])])),
  (27, .n 2 [(67289, 1, .n 2 [(647, 1, .s)]), (1409, 1, .s)], some (33, .n 2 [(67289, 1, .n 2 [(647, 1, .s)]), (569, 1, .s), (277, 1, .s)])),
  (12, .n 2 [(7577, 1, .s), (31, 2, .s)], some (20, .n 3 [(7577, 1, .s), (563, 1, .s), (2, 10, .s)])),
  (2, .n 2 [(59693, 1, .n 2 [(14923, 1, .n 2 [(829, 1, .s)])]), (1367, 1, .s)], some (8, .n 2 [(59693, 1, .n 2 [(14923, 1, .n 2 [(829, 1, .s)])]), (1367, 1, .s)])),
  (3, .n 2 [(3457, 1, .s), (733, 1, .s)], some (5, .n 2 [(3457, 1, .s), (733, 1, .s)])),
  (72, .n 2 [(34458101, 1, .n 2 [(139, 1, .s), (67, 1, .s)]), (595159, 1, .n 2 [(353, 1, .s), (281, 1, .s)])], some (94, .n 2 [(34458101, 1, .n 2 [(139, 1, .s), (67, 1, .s)]), (3850073, 1, .n 2 [(13007, 1, .n 2 [(929, 1, .s)])])])),
  (12, .n 2 [(39132151, 1, .n 2 [(6067, 1, .s), (43, 1, .s)])], some (23, .n 2 [(39132151, 1, .n 2 [(6067, 1, .s), (43, 1, .s)]), (1151, 1, .s)])),
  (5, .n 2 [(2339, 1, .s), (991, 1, .s)], some (20, .n 2 [(2339, 1, .s), (991, 1, .s), (563, 1, .s)])),
  (5, .n 2 [(403331, 1, .n 2 [(761, 1, .s)]), (127, 1, .s)], some (18, .n 2 [(403331, 1, .n 2 [(761, 1, .s)]), (127, 1, .s)])),
  (13, .n 2 [(2686913, 1, .n 2 [(41983, 1, .n 2 [(6997, 1, .s)])]), (7589, 1, .s)], some (47, .n 2 [(2686913, 1, .n 2 [(41983, 1, .n 2 [(6997, 1, .s)])]), (7589, 1, .s)])),
  (3, .n 2 [(776327, 1, .n 2 [(388163, 1, .n 2 [(461, 1, .s), (421, 1, .s)])])], some (46, .n 2 [(776327, 1, .n 2 [(388163, 1, .n 2 [(461, 1, .s), (421, 1, .s)])]), (17209, 1, .n 2 [(239, 1, .s)])])),
  (5, .n 2 [(1583, 1, .s), (83, 1, .s), (73, 1, .s)], some (7, .n 2 [(1583, 1, .s), (83, 1, .s), (73, 1, .s)])),
  (5, .n 2 [(517267, 1, .n 2 [(103, 1, .s), (3, 4, .s)]), (53197, 1, .n 2 [(31, 1, .s), (13, 1, .s)])], some (6, .n 2 [(517267, 1, .n 2 [(103, 1, .s), (3, 4, .s)]), (53197, 1, .n 2 [(31, 1, .s), (13, 1, .s)])])),
  (2, .n 2 [(29959, 1, .n 2 [(4993, 1, .s)]), (24151, 1, .n 2 [(23, 1, .s), (5, 2, .s)])], some (25, .n 2 [(29959, 1, .n 2 [(4993, 1, .s)]), (24151, 1, .n 2 [(23, 1, .s), (5, 2, .s)])])),
  (19, .n 2 [(41780099, 1, .n 2 [(11497, 1, .n 2 [(479, 1, .s)])])], some (42, .n 2 [(41780099, 1, .n 2 [(11497, 1, .n 2 [(479, 1, .s)])]), (761, 1, .s)])),
  (2, .n 3 [(17387, 1, .n 2 [(8693, 1, .s)]), (11, 3, .s)], some (8, .n 13 [(17387, 1, .n 2 [(8693, 1, .s)]), (2, 11, .s)])),
  (4, .n 2 [(1108967, 1, .n 2 [(5087, 1, .s)])], some (5, .n 2 [(1108967, 1, .n 2 [(5087, 1, .s)])])),
  (18, .n 2 [(7510104097, 1, .n 2 [(6277, 1, .s), (11, 2, .s)])], some (31, .n 2 [(7510104097, 1, .n 2 [(6277, 1, .s), (11, 2, .s)])]))
]

private def chunk3 : List Entry := [
  (4, .n 2 [(859223, 1, .n 2 [(4721, 1, .s)])], some (8, .n 2 [(859223, 1, .n 2 [(4721, 1, .s)]), (751, 1, .s)])),
  (17, .n 2 [(36067, 1, .n 2 [(6011, 1, .s)]), (34513, 1, .n 2 [(719, 1, .s)])], some (19, .n 2 [(36067, 1, .n 2 [(6011, 1, .s)]), (34513, 1, .n 2 [(719, 1, .s)])])),
  (2, .n 2 [(1274423, 1, .n 2 [(37483, 1, .n 2 [(6247, 1, .s)])])], some (18, .n 7 [(1274423, 1, .n 2 [(37483, 1, .n 2 [(6247, 1, .s)])]), (2, 9, .s)])),
  (8, .n 2 [(432749, 1, .n 2 [(108187, 1, .n 2 [(73, 1, .s), (19, 1, .s)])]), (8087, 1, .s)], some (19, .n 2 [(432749, 1, .n 2 [(108187, 1, .n 2 [(73, 1, .s), (19, 1, .s)])]), (8087, 1, .s)])),
  (10, .n 2 [(89009, 1, .n 2 [(5563, 1, .s)]), (1777, 1, .s)], some (18, .n 2 [(89009, 1, .n 2 [(5563, 1, .s)]), (1777, 1, .s)])),
  (19, .n 2 [(80630964769, 1, .n 2 [(757, 1, .s), (191, 1, .s), (157, 1, .s)])], some (41, .n 2 [(80630964769, 1, .n 2 [(757, 1, .s), (191, 1, .s), (157, 1, .s)])])),
  (13, .n 2 [(953, 1, .s), (853, 1, .s), (691, 1, .s)], some (26, .n 2 [(953, 1, .s), (853, 1, .s), (757, 1, .s)])),
  (11, .n 2 [(1436111, 1, .n 2 [(11047, 1, .n 2 [(263, 1, .s)])]), (67, 1, .s)], some (27, .n 2 [(1436111, 1, .n 2 [(11047, 1, .n 2 [(263, 1, .s)])]), (1409, 1, .s)])),
  (2, .n 2 [(1224869, 1, .n 2 [(2203, 1, .s)])], some (3, .n 2 [(1224869, 1, .n 2 [(2203, 1, .s)])])),
  (66, .n 2 [(148254791, 1, .n 2 [(1549, 1, .s), (563, 1, .s)]), (797, 1, .s)], some (79, .n 2 [(148254791, 1, .n 2 [(1549, 1, .s), (563, 1, .s)]), (6889081, 1, .n 2 [(307, 1, .s), (17, 1, .s)])])),
  (4, .n 2 [(10332769, 1, .n 2 [(2909, 1, .s), (37, 1, .s)])], some (18, .n 2 [(10332769, 1, .n 2 [(2909, 1, .s), (37, 1, .s)]), (127, 1, .s)])),
  (4, .n 2 [(4759966531, 1, .n 2 [(607, 1, .s), (89, 2, .s)])], some (9, .n 2 [(4759966531, 1, .n 2 [(607, 1, .s), (89, 2, .s)])])),
  (8, .n 2 [(21323, 1, .n 2 [(1523, 1, .s)]), (14867, 1, .n 2 [(7433, 1, .s)])], some (14, .n 2 [(21323, 1, .n 2 [(1523, 1, .s)]), (14867, 1, .n 2 [(7433, 1, .s)])])),
  (11, .n 2 [(71389, 1, .n 2 [(661, 1, .s)]), (1543, 1, .s)], some (16, .n 2 [(71389, 1, .n 2 [(661, 1, .s)]), (1543, 1, .s)])),
  (11, .n 2 [(1543, 1, .s), (1277, 1, .s), (53, 1, .s)], some (19, .n 2 [(1543, 1, .s), (1277, 1, .s), (109, 1, .s)])),
  (8, .n 2 [(148991, 1, .n 2 [(317, 1, .s), (47, 1, .s)]), (503, 1, .s)], some (10, .n 2 [(148991, 1, .n 2 [(317, 1, .s), (47, 1, .s)]), (503, 1, .s)])),
  (12, .n 2 [(228204732751, 1, .n 2 [(63377, 1, .n 2 [(233, 1, .s), (17, 1, .s)]), (4801, 1, .s)])], some (27, .n 2 [(228204732751, 1, .n 2 [(63377, 1, .n 2 [(233, 1, .s), (17, 1, .s)]), (4801, 1, .s)])])),
  (8, .n 2 [(1855103149, 1, .n 2 [(5725627, 1, .n 2 [(1381, 1, .s), (691, 1, .s)])])], some (17, .n 2 [(1855103149, 1, .n 2 [(5725627, 1, .n 2 [(1381, 1, .s), (691, 1, .s)])])])),
  (4, .n 2 [(83516297, 1, .n 2 [(421, 1, .s), (181, 1, .s)])], some (5, .n 2 [(83516297, 1, .n 2 [(421, 1, .s), (181, 1, .s)])])),
  (18, .n 5 [(6047, 1, .s), (1609, 1, .s), (2, 9, .s)], some (27, .n 7 [(6047, 1, .s), (1609, 1, .s), (2, 15, .s)])),
  (4, .n 2 [(1364821, 1, .n 2 [(43, 1, .s), (23, 2, .s)]), (2351, 1, .s)], some (43, .n 2 [(1364821, 1, .n 2 [(43, 1, .s), (23, 2, .s)]), (61651, 1, .n 2 [(137, 1, .s), (5, 2, .s)])])),
  (3, .n 2 [(652189, 1, .n 2 [(139, 1, .s), (23, 1, .s)]), (37, 1, .s)], some (4, .n 2 [(652189, 1, .n 2 [(139, 1, .s), (23, 1, .s)]), (37, 1, .s)])),
  (57, .n 2 [(11887, 1, .n 2 [(283, 1, .s)]), (9479, 1, .s), (1627, 1, .s)], some (112, .n 2 [(69163, 1, .n 2 [(11527, 1, .n 2 [(113, 1, .s)])]), (9479, 1, .s), (1831, 1, .s), (1627, 1, .s)])),
  (49, .n 2 [(43515769783, 1, .n 2 [(96703, 1, .n 2 [(227, 1, .s), (71, 1, .s)]), (2027, 1, .s)])], some (136, .n 2 [(43515769783, 1, .n 2 [(96703, 1, .n 2 [(227, 1, .s), (71, 1, .s)]), (2027, 1, .s)]), (85691, 1, .n 2 [(41, 1, .s), (19, 1, .s)])])),
  (26, .n 2 [(107610803, 1, .n 2 [(4138877, 1, .n 2 [(2789, 1, .s)])]), (757, 1, .s)], some (37, .n 2 [(107610803, 1, .n 2 [(4138877, 1, .n 2 [(2789, 1, .s)])]), (6959, 1, .s)])),
  (28, .n 2 [(153789641, 1, .n 2 [(457, 1, .s), (179, 1, .s)]), (97, 1, .s)], some (29, .n 3 [(153789641, 1, .n 2 [(457, 1, .s), (179, 1, .s)]), (2, 8, .s)])),
  (3, .n 2 [(2241967081, 1, .n 2 [(37441, 1, .n 11 [(13, 1, .s), (2, 6, .s)]), (499, 1, .s)])], some (27, .n 2 [(2241967081, 1, .n 2 [(37441, 1, .n 11 [(13, 1, .s), (2, 6, .s)]), (499, 1, .s)])])),
  (11, .n 13 [(4073, 1, .s), (3467, 1, .s), (2, 9, .s)], some (27, .n 7 [(4073, 1, .s), (3467, 1, .s), (2, 12, .s)])),
  (6, .n 3 [(1181, 1, .s), (643, 1, .s), (7, 3, .s)], some (8, .n 5 [(1181, 1, .s), (643, 1, .s), (2, 8, .s)])),
  (9, .n 2 [(249824803927, 1, .n 2 [(22111, 1, .n 3 [(67, 1, .s), (11, 1, .s)]), (6427, 1, .s)])], some (17, .n 2 [(249824803927, 1, .n 2 [(22111, 1, .n 3 [(67, 1, .s), (11, 1, .s)]), (6427, 1, .s)])])),
  (4, .n 2 [(115873, 1, .n 5 [(71, 1, .s), (2, 5, .s)]), (27967, 1, .n 2 [(79, 1, .s), (59, 1, .s)])], some (28, .n 2 [(115873, 1, .n 5 [(71, 1, .s), (2, 5, .s)]), (27967, 1, .n 2 [(79, 1, .s), (59, 1, .s)])])),
  (14, .n 2 [(50169799, 1, .n 2 [(907, 1, .s), (439, 1, .s)])], some (33, .n 2 [(50169799, 1, .n 2 [(907, 1, .s), (439, 1, .s)]), (293, 1, .s)])),
  (15, .n 2 [(83301859, 1, .n 2 [(171403, 1, .n 2 [(53, 1, .s), (7, 2, .s)])])], some (49, .n 2 [(83301859, 1, .n 2 [(171403, 1, .n 2 [(53, 1, .s), (7, 2, .s)])]), (1871, 1, .s)])),
  (27, .n 2 [(46441, 1, .n 5 [(43, 1, .s), (3, 3, .s)]), (6653, 1, .s), (3469, 1, .s)], some (37, .n 2 [(46441, 1, .n 5 [(43, 1, .s), (3, 3, .s)]), (6959, 1, .s), (6653, 1, .s)])),
  (5, .n 2 [(1171432692373, 1, .n 2 [(5693, 1, .s), (4943, 1, .s)])], some (38, .n 2 [(1171432692373, 1, .n 2 [(5693, 1, .s), (4943, 1, .s)])])),
  (7, .n 2 [(348991, 1, .n 2 [(11633, 1, .n 2 [(727, 1, .s)])]), (18713, 1, .n 2 [(2339, 1, .s)])], some (21, .n 2 [(348991, 1, .n 2 [(11633, 1, .n 2 [(727, 1, .s)])]), (18713, 1, .n 2 [(2339, 1, .s)])])),
  (6, .n 2 [(1398341745571, 1, .n 2 [(31013, 1, .n 2 [(7753, 1, .s)]), (149, 1, .s)])], some (41, .n 2 [(1398341745571, 1, .n 2 [(31013, 1, .n 2 [(7753, 1, .s)]), (149, 1, .s)])])),
  (6, .n 2 [(19471, 1, .n 2 [(59, 1, .s), (11, 1, .s)]), (127, 1, .s), (5, 3, .s)], some (9, .n 2 [(19471, 1, .n 2 [(59, 1, .s), (11, 1, .s)]), (127, 1, .s), (5, 3, .s)])),
  (9, .n 2 [(722363, 1, .n 2 [(191, 1, .s), (61, 1, .s)]), (7283, 1, .s)], some (17, .n 2 [(722363, 1, .n 2 [(191, 1, .s), (61, 1, .s)]), (7283, 1, .s)])),
  (11, .n 2 [(1940293, 1, .n 2 [(53897, 1, .n 2 [(6737, 1, .s)])]), (11171, 1, .n 2 [(1117, 1, .s)])], some (38, .n 2 [(1940293, 1, .n 2 [(53897, 1, .n 2 [(6737, 1, .s)])]), (11171, 1, .n 2 [(1117, 1, .s)])])),
  (5, .n 2 [(171776027, 1, .n 2 [(85888013, 1, .n 2 [(180437, 1, .n 2 [(571, 1, .s)])])])], some (7, .n 2 [(171776027, 1, .n 2 [(85888013, 1, .n 2 [(180437, 1, .n 2 [(571, 1, .s)])])])])),
  (43, .n 2 [(3440807, 1, .n 2 [(12377, 1, .n 2 [(17, 1, .s), (13, 1, .s)])]), (61651, 1, .n 2 [(137, 1, .s), (5, 2, .s)])], some (52, .n 2 [(3440807, 1, .n 2 [(12377, 1, .n 2 [(17, 1, .s), (13, 1, .s)])]), (277007, 1, .n 2 [(3221, 1, .s)])])),
  (3, .n 2 [(18535961, 1, .n 2 [(463399, 1, .n 2 [(457, 1, .s), (13, 2, .s)])])], some (5, .n 2 [(18535961, 1, .n 2 [(463399, 1, .n 2 [(457, 1, .s), (13, 2, .s)])])])),
  (3, .n 2 [(78207279181, 1, .n 2 [(1303454653, 1, .n 2 [(38669, 1, .n 2 [(1381, 1, .s)])])])], some (82, .n 2 [(78207279181, 1, .n 2 [(1303454653, 1, .n 2 [(38669, 1, .n 2 [(1381, 1, .s)])])]), (1074389, 1, .n 2 [(38371, 1, .n 2 [(1279, 1, .s)])])])),
  (11, .n 2 [(958314943, 1, .n 2 [(599, 1, .s), (53, 1, .s)])], some (12, .n 2 [(958314943, 1, .n 2 [(599, 1, .s), (53, 1, .s)])])),
  (2, .n 2 [(2136131, 1, .n 2 [(213613, 1, .n 2 [(2543, 1, .s)])])], some (27, .n 2 [(2136131, 1, .n 2 [(213613, 1, .n 2 [(2543, 1, .s)])]), (1409, 1, .s)])),
  (2, .n 2 [(185853665761, 1, .n 2 [(22367, 1, .n 2 [(211, 1, .s)]), (2473, 1, .s)])], some (7, .n 2 [(185853665761, 1, .n 2 [(22367, 1, .n 2 [(211, 1, .s)]), (2473, 1, .s)])])),
  (7, .n 2 [(3240953273, 1, .n 2 [(110477, 1, .n 2 [(389, 1, .s)])])], some (12, .n 2 [(3240953273, 1, .n 2 [(110477, 1, .n 2 [(389, 1, .s)])])])),
  (4, .n 2 [(331083252449, 1, .n 2 [(2216917, 1, .n 2 [(1579, 1, .s)])])], some (13, .n 2 [(331083252449, 1, .n 2 [(2216917, 1, .n 2 [(1579, 1, .s)])])])),
  (24, .n 2 [(6779, 1, .s), (4441, 1, .s), (1453, 1, .s)], some (54, .n 2 [(20023, 1, .n 2 [(71, 1, .s), (47, 1, .s)]), (6779, 1, .s), (4441, 1, .s)]))
]

private def chunk4 : List Entry := [
  (13, .n 2 [(1876057, 1, .n 2 [(859, 1, .s), (13, 1, .s)]), (837673, 1, .n 2 [(167, 1, .s), (19, 1, .s)])], some (29, .n 2 [(1876057, 1, .n 2 [(859, 1, .s), (13, 1, .s)]), (837673, 1, .n 2 [(167, 1, .s), (19, 1, .s)])])),
  (5, .n 2 [(34001359523, 1, .n 2 [(6053, 1, .s), (137, 1, .s)])], some (19, .n 2 [(34001359523, 1, .n 2 [(6053, 1, .s), (137, 1, .s)])])),
  (4, .n 2 [(5349366811, 1, .n 2 [(59437409, 1, .n 2 [(8111, 1, .s)])])], some (41, .n 2 [(5349366811, 1, .n 2 [(59437409, 1, .n 2 [(8111, 1, .s)])]), (2063, 1, .s)])),
  (24, .n 2 [(304262692963, 1, .n 2 [(1370552671, 1, .n 2 [(317, 1, .s), (239, 1, .s)])])], some (66, .n 2 [(304262692963, 1, .n 2 [(1370552671, 1, .n 2 [(317, 1, .s), (239, 1, .s)])]), (719, 1, .s)])),
  (32, .n 2 [(15052244791, 1, .n 2 [(35831, 1, .n 2 [(3583, 1, .s)]), (67, 1, .s)])], some (40, .n 2 [(15052244791, 1, .n 2 [(35831, 1, .n 2 [(3583, 1, .s)]), (67, 1, .s)]), (5, 3, .s)])),
  (6, .n 2 [(17891, 1, .n 2 [(1789, 1, .s)]), (5399, 1, .s)], some (11, .n 2 [(17891, 1, .n 2 [(1789, 1, .s)]), (5399, 1, .s)])),
  (10, .n 2 [(373364582197, 1, .n 2 [(3143117, 1, .n 2 [(785779, 1, .n 2 [(353, 1, .s), (53, 1, .s)])])])], some (33, .n 2 [(373364582197, 1, .n 2 [(3143117, 1, .n 2 [(785779, 1, .n 2 [(353, 1, .s), (53, 1, .s)])])])])),
  (7, .n 3 [(2917, 1, .s), (2083, 1, .s), (5, 5, .s)], some (23, .n 2 [(2917, 1, .s), (2083, 1, .s), (1151, 1, .s)])),
  (7, .n 2 [(3491363, 1, .n 2 [(249383, 1, .n 2 [(379, 1, .s), (47, 1, .s)])]), (1091, 1, .s)], some (9, .n 2 [(3491363, 1, .n 2 [(249383, 1, .n 2 [(379, 1, .s), (47, 1, .s)])]), (1091, 1, .s)])),
  (13, .n 2 [(14280811, 1, .n 2 [(476027, 1, .n 2 [(12527, 1, .n 2 [(6263, 1, .s)])])]), (227, 1, .s)], some (24, .n 2 [(14280811, 1, .n 2 [(476027, 1, .n 2 [(12527, 1, .n 2 [(6263, 1, .s)])])]), (61, 2, .s)])),
  (7, .n 2 [(10963707205259, 1, .n 2 [(369253, 1, .n 5 [(263, 1, .s), (3, 3, .s)]), (5153, 1, .s)])], some (35, .n 2 [(10963707205259, 1, .n 2 [(369253, 1, .n 5 [(263, 1, .s), (3, 3, .s)]), (5153, 1, .s)])])),
  (5, .n 2 [(499, 1, .s), (409, 1, .s), (131, 1, .s)], some (31, .n 2 [(3251, 1, .s), (499, 1, .s), (409, 1, .s), (131, 1, .s)])),
  (24, .n 2 [(48491, 1, .n 2 [(373, 1, .s)]), (7573, 1, .s), (2351, 1, .s)], some (38, .n 2 [(48491, 1, .n 2 [(373, 1, .s)]), (7573, 1, .s), (3593, 1, .s)])),
  (4, .n 2 [(100999, 1, .n 2 [(181, 1, .s), (31, 1, .s)]), (23497, 1, .n 2 [(89, 1, .s), (11, 1, .s)])], some (11, .n 2 [(100999, 1, .n 2 [(181, 1, .s), (31, 1, .s)]), (23497, 1, .n 2 [(89, 1, .s), (11, 1, .s)])])),
  (4, .n 2 [(15285151248481, 1, .n 2 [(311473, 1, .n 2 [(103, 1, .s), (3, 3, .s)]), (643, 1, .s)])], some (46, .n 2 [(15285151248481, 1, .n 2 [(311473, 1, .n 2 [(103, 1, .s), (3, 3, .s)]), (643, 1, .s)])])),
  (32, .n 2 [(3878753, 1, .n 2 [(2287, 1, .s)]), (2140069, 1, .n 2 [(349, 1, .s), (73, 1, .s)])], some (37, .n 2 [(3878753, 1, .n 2 [(2287, 1, .s)]), (2140069, 1, .n 2 [(349, 1, .s), (73, 1, .s)])])),
  (11, .n 2 [(340154387107, 1, .n 2 [(234721, 1, .n 13 [(163, 1, .s), (2, 5, .s)]), (137, 1, .s)])], some (20, .n 2 [(340154387107, 1, .n 2 [(234721, 1, .n 13 [(163, 1, .s), (2, 5, .s)]), (137, 1, .s)])])),
  (3, .n 2 [(87463331, 1, .n 2 [(4483, 1, .s), (1951, 1, .s)])], some (20, .n 2 [(87463331, 1, .n 2 [(4483, 1, .s), (1951, 1, .s)]), (563, 1, .s)])),
  (9, .n 2 [(7082759669789, 1, .n 2 [(8543, 1, .s), (7607, 1, .s)])], some (98, .n 2 [(7082759669789, 1, .n 2 [(8543, 1, .s), (7607, 1, .s)]), (5879, 1, .s)])),
  (42, .n 2 [(249287, 1, .n 2 [(124643, 1, .n 2 [(307, 1, .s), (29, 1, .s)])]), (138283, 1, .n 2 [(1213, 1, .s)]), (761, 1, .s)], some (108, .n 2 [(249287, 1, .n 2 [(124643, 1, .n 2 [(307, 1, .s), (29, 1, .s)])]), (138283, 1, .n 2 [(1213, 1, .s)]), (10867, 1, .n 2 [(1811, 1, .s)])])),
  (9, .n 2 [(55679497, 1, .n 2 [(331, 1, .s), (163, 1, .s)]), (1259, 1, .s)], some (27, .n 2 [(55679497, 1, .n 2 [(331, 1, .s), (163, 1, .s)]), (1409, 1, .s)])),
  (14, .n 2 [(46439, 1, .n 3 [(107, 1, .s), (31, 1, .s)]), (4801, 1, .s), (353, 1, .s)], some (38, .n 2 [(46439, 1, .n 3 [(107, 1, .s), (31, 1, .s)]), (4801, 1, .s), (3593, 1, .s)])),
  (17, .n 2 [(7227667, 1, .n 2 [(401537, 1, .n 2 [(3137, 1, .s)])]), (16301, 1, .n 2 [(163, 1, .s)])], some (39, .n 2 [(7227667, 1, .n 2 [(401537, 1, .n 2 [(3137, 1, .s)])]), (30203, 1, .n 2 [(15101, 1, .n 2 [(151, 1, .s)])])])),
  (8, .n 2 [(146819, 1, .n 2 [(10487, 1, .n 2 [(107, 1, .s)])]), (2887, 1, .s)], some (9, .n 2 [(146819, 1, .n 2 [(10487, 1, .n 2 [(107, 1, .s)])]), (2887, 1, .s)])),
  (23, .n 2 [(78630193, 1, .n 2 [(23741, 1, .n 2 [(1187, 1, .s)])]), (13, 3, .s)], some (49, .n 2 [(78630193, 1, .n 2 [(23741, 1, .n 2 [(1187, 1, .s)])]), (13, 3, .s)])),
  (4, .n 2 [(3719657, 1, .n 2 [(16033, 1, .n 2 [(167, 1, .s)])]), (449, 1, .s)], some (11, .n 2 [(3719657, 1, .n 2 [(16033, 1, .n 2 [(167, 1, .s)])]), (449, 1, .s)])),
  (2, .n 2 [(80470481477, 1, .n 2 [(8263, 1, .s), (4517, 1, .s)])], some (4, .n 2 [(80470481477, 1, .n 2 [(8263, 1, .s), (4517, 1, .s)])])),
  (11, .n 2 [(943112189, 1, .n 2 [(10079, 1, .n 2 [(5039, 1, .s)]), (157, 1, .s)])], some (32, .n 2 [(943112189, 1, .n 2 [(10079, 1, .n 2 [(5039, 1, .s)]), (157, 1, .s)]), (379, 1, .s)])),
  (11, .n 2 [(680321, 1, .n 2 [(1063, 1, .s)]), (109843, 1, .n 2 [(18307, 1, .n 11 [(113, 1, .s), (3, 4, .s)])])], some (18, .n 2 [(680321, 1, .n 2 [(1063, 1, .s)]), (109843, 1, .n 2 [(18307, 1, .n 11 [(113, 1, .s), (3, 4, .s)])])])),
  (4, .n 2 [(620272573, 1, .n 2 [(1109, 1, .s), (367, 1, .s)])], some (14, .n 2 [(620272573, 1, .n 2 [(1109, 1, .s), (367, 1, .s)])])),
  (56, .n 2 [(83515423, 1, .n 2 [(16831, 1, .n 3 [(17, 1, .s), (11, 1, .s)])]), (32009, 1, .n 2 [(4001, 1, .s)])], some (62, .n 2 [(83515423, 1, .n 2 [(16831, 1, .n 3 [(17, 1, .s), (11, 1, .s)])]), (32009, 1, .n 2 [(4001, 1, .s)])])),
  (5, .n 2 [(58549, 1, .n 2 [(41, 1, .s), (17, 1, .s)]), (9749, 1, .s)], some (6, .n 2 [(58549, 1, .n 2 [(41, 1, .s), (17, 1, .s)]), (9749, 1, .s)])),
  (35, .n 2 [(376294776973, 1, .n 2 [(717293, 1, .n 2 [(1741, 1, .s)])])], some (64, .n 2 [(376294776973, 1, .n 2 [(717293, 1, .n 2 [(1741, 1, .s)])]), (4111, 1, .s)])),
  (13, .n 2 [(10186312216417, 1, .n 2 [(1938637, 1, .n 2 [(157, 1, .s), (7, 3, .s)]), (1117, 1, .s)])], some (18, .n 2 [(10186312216417, 1, .n 2 [(1938637, 1, .n 2 [(157, 1, .s), (7, 3, .s)]), (1117, 1, .s)])])),
  (16, .n 2 [(748776797, 1, .n 2 [(187194199, 1, .n 2 [(8291, 1, .s), (71, 1, .s)])])], some (32, .n 2 [(748776797, 1, .n 2 [(187194199, 1, .n 2 [(8291, 1, .s), (71, 1, .s)])]), (379, 1, .s)])),
  (9, .n 2 [(4615703, 1, .n 2 [(3623, 1, .s)]), (11, 3, .s)], some (10, .n 2 [(4615703, 1, .n 2 [(3623, 1, .s)]), (677, 1, .s)])),
  (10, .n 2 [(3971230829, 1, .n 2 [(10235131, 1, .n 2 [(341171, 1, .n 2 [(313, 1, .s), (109, 1, .s)])])])], some (16, .n 2 [(3971230829, 1, .n 2 [(10235131, 1, .n 2 [(341171, 1, .n 2 [(313, 1, .s), (109, 1, .s)])])])])),
  (3, .n 2 [(5852887, 1, .n 2 [(75037, 1, .n 2 [(37, 1, .s), (13, 2, .s)])]), (1114697, 1, .n 2 [(239, 1, .s), (53, 1, .s)])], some (10, .n 2 [(5852887, 1, .n 2 [(75037, 1, .n 2 [(37, 1, .s), (13, 2, .s)])]), (1114697, 1, .n 2 [(239, 1, .s), (53, 1, .s)])])),
  (4, .n 2 [(2516153293, 1, .n 2 [(112913, 1, .n 2 [(7057, 1, .s)])])], some (10, .n 2 [(2516153293, 1, .n 2 [(112913, 1, .n 2 [(7057, 1, .s)])])])),
  (3, .n 2 [(57270442276519, 1, .n 2 [(9545073712753, 1, .n 2 [(726841, 1, .n 2 [(673, 1, .s), (3, 3, .s)]), (1997, 1, .s)])])], some (19, .n 2 [(57270442276519, 1, .n 2 [(9545073712753, 1, .n 2 [(726841, 1, .n 2 [(673, 1, .s), (3, 3, .s)]), (1997, 1, .s)])])])),
  (13, .n 2 [(570914484227, 1, .n 2 [(55396321, 1, .n 2 [(16487, 1, .n 2 [(8243, 1, .s)])])])], some (88, .n 2 [(570914484227, 1, .n 2 [(55396321, 1, .n 2 [(16487, 1, .n 2 [(8243, 1, .s)])])]), (11593, 1, .n 2 [(23, 1, .s), (3, 2, .s)])])),
  (8, .n 2 [(609289, 1, .n 2 [(479, 1, .s), (53, 1, .s)]), (5783, 1, .s)], some (28, .n 5 [(609289, 1, .n 2 [(479, 1, .s), (53, 1, .s)]), (5783, 1, .s), (2, 7, .s)])),
  (28, .n 2 [(1955953453, 1, .n 2 [(162996121, 1, .n 2 [(911, 1, .s), (71, 1, .s)])]), (14813, 1, .n 2 [(23, 2, .s)])], some (58, .n 2 [(1955953453, 1, .n 2 [(162996121, 1, .n 2 [(911, 1, .s), (71, 1, .s)])]), (25229, 1, .n 2 [(53, 1, .s), (17, 1, .s)])])),
  (26, .n 2 [(19543101139, 1, .n 2 [(5879, 1, .s), (163, 1, .s)])], some (48, .n 2 [(19543101139, 1, .n 2 [(5879, 1, .s), (163, 1, .s)]), (48121, 1, .n 2 [(401, 1, .s)])])),
  (7, .n 2 [(10654799, 1, .n 2 [(1609, 1, .s), (43, 1, .s)]), (18433, 1, .n 5 [(2, 11, .s)])], some (28, .n 2 [(10654799, 1, .n 2 [(1609, 1, .s), (43, 1, .s)]), (18433, 1, .n 5 [(2, 11, .s)])])),
  (5, .n 2 [(1174430287, 1, .n 2 [(410353, 1, .n 2 [(103, 1, .s), (83, 1, .s)])])], some (17, .n 2 [(1174430287, 1, .n 2 [(410353, 1, .n 2 [(103, 1, .s), (83, 1, .s)])]), (77899, 1, .n 2 [(12983, 1, .n 2 [(6491, 1, .s)])])])),
  (10, .n 2 [(28441673861, 1, .n 2 [(99259, 1, .n 2 [(233, 1, .s), (71, 1, .s)]), (14327, 1, .n 2 [(29, 1, .s), (19, 1, .s)])])], some (24, .n 2 [(28441673861, 1, .n 2 [(99259, 1, .n 2 [(233, 1, .s), (71, 1, .s)]), (14327, 1, .n 2 [(29, 1, .s), (19, 1, .s)])])])),
  (5, .n 3 [(6529121, 1, .n 2 [(73, 1, .s), (43, 1, .s)]), (5, 4, .s)], some (6, .n 2 [(6529121, 1, .n 2 [(73, 1, .s), (43, 1, .s)]), (5, 4, .s)])),
  (8, .n 2 [(99542323, 1, .n 2 [(8521, 1, .s), (59, 1, .s)]), (10037, 1, .n 2 [(193, 1, .s)])], some (14, .n 2 [(99542323, 1, .n 2 [(8521, 1, .s), (59, 1, .s)]), (10037, 1, .n 2 [(193, 1, .s)])])),
  (5, .n 2 [(281050114057, 1, .n 2 [(11710421419, 1, .n 2 [(20120999, 1, .n 2 [(437413, 1, .n 2 [(36451, 1, .n 2 [(3, 6, .s)])])])])])], some (33, .n 2 [(281050114057, 1, .n 2 [(11710421419, 1, .n 2 [(20120999, 1, .n 2 [(437413, 1, .n 2 [(36451, 1, .n 2 [(3, 6, .s)])])])])])]))
]

private def chunk5 : List Entry := [
  (10, .n 2 [(64455997427, 1, .n 2 [(309977, 1, .n 2 [(38747, 1, .n 2 [(19373, 1, .n 2 [(167, 1, .s)])])])])], some (18, .n 2 [(64455997427, 1, .n 2 [(309977, 1, .n 2 [(38747, 1, .n 2 [(19373, 1, .n 2 [(167, 1, .s)])])])])])),
  (11, .n 2 [(4696416353, 1, .n 2 [(911, 1, .s), (139, 1, .s)])], some (41, .n 2 [(4696416353, 1, .n 2 [(911, 1, .s), (139, 1, .s)]), (2063, 1, .s)])),
  (6, .n 2 [(595207, 1, .n 2 [(769, 1, .s), (43, 1, .s)]), (9649, 1, .s)], some (12, .n 2 [(595207, 1, .n 2 [(769, 1, .s), (43, 1, .s)]), (9649, 1, .s)])),
  (5, .n 2 [(10937, 1, .n 2 [(1367, 1, .s)]), (1429, 1, .s), (859, 1, .s)], some (10, .n 2 [(10937, 1, .n 2 [(1367, 1, .s)]), (1429, 1, .s), (859, 1, .s)])),
  (7, .n 2 [(2001234211, 1, .n 2 [(10487, 1, .n 2 [(107, 1, .s)]), (6361, 1, .s)])], some (12, .n 2 [(2001234211, 1, .n 2 [(10487, 1, .n 2 [(107, 1, .s)]), (6361, 1, .s)])])),
  (9, .n 2 [(18796365555017, 1, .n 2 [(336659363, 1, .n 2 [(563, 1, .s), (211, 1, .s)])])], some (74, .n 2 [(18796365555017, 1, .n 2 [(336659363, 1, .n 2 [(563, 1, .s), (211, 1, .s)])])])),
  (3, .n 2 [(195073253, 1, .n 2 [(2347, 1, .s), (1889, 1, .s)])], some (39, .n 2 [(195073253, 1, .n 2 [(2347, 1, .s), (1889, 1, .s)]), (545863, 1, .n 2 [(90977, 1, .n 2 [(2843, 1, .s)])])])),
  (8, .n 2 [(2378447, 1, .n 2 [(169889, 1, .n 2 [(5309, 1, .s)])]), (234197, 1, .n 2 [(58549, 1, .n 2 [(41, 1, .s), (17, 1, .s)])])], some (44, .n 2 [(2378447, 1, .n 2 [(169889, 1, .n 2 [(5309, 1, .s)])]), (234197, 1, .n 2 [(58549, 1, .n 2 [(41, 1, .s), (17, 1, .s)])])])),
  (9, .n 2 [(150864861461, 1, .n 2 [(2113, 1, .s), (349, 1, .s)])], some (22, .n 2 [(150864861461, 1, .n 2 [(2113, 1, .s), (349, 1, .s)])])),
  (44, .n 2 [(166619, 1, .n 2 [(367, 1, .s), (227, 1, .s)]), (20389, 1, .n 2 [(1699, 1, .s)]), (349, 1, .s)], some (87, .n 2 [(166619, 1, .n 2 [(367, 1, .s), (227, 1, .s)]), (20389, 1, .n 2 [(1699, 1, .s)]), (5101, 1, .s), (1277, 1, .s)])),
  (4, .n 2 [(2160534839, 1, .n 2 [(14029447, 1, .n 2 [(80629, 1, .n 2 [(6719, 1, .s)])])])], some (18, .n 2 [(2160534839, 1, .n 2 [(14029447, 1, .n 2 [(80629, 1, .n 2 [(6719, 1, .s)])])]), (439, 1, .s)])),
  (11, .n 2 [(9938051, 1, .n 2 [(198761, 1, .n 2 [(4969, 1, .s)])]), (29867, 1, .n 2 [(137, 1, .s), (109, 1, .s)])], some (28, .n 2 [(9938051, 1, .n 2 [(198761, 1, .n 2 [(4969, 1, .s)])]), (29867, 1, .n 2 [(137, 1, .s), (109, 1, .s)])])),
  (13, .n 2 [(1346143, 1, .n 2 [(32051, 1, .n 2 [(641, 1, .s)])]), (1907, 1, .s)], some (31, .n 2 [(1346143, 1, .n 2 [(32051, 1, .n 2 [(641, 1, .s)])]), (3251, 1, .s), (1907, 1, .s)])),
  (32, .n 2 [(52802941, 1, .n 2 [(461, 1, .s), (83, 1, .s)]), (8167, 1, .s)], some (33, .n 2 [(52802941, 1, .n 2 [(461, 1, .s), (83, 1, .s)]), (8167, 1, .s)])),
  (14, .n 2 [(28853727020821, 1, .n 2 [(640853, 1, .n 2 [(1223, 1, .s)]), (271, 1, .s)])], some (29, .n 2 [(28853727020821, 1, .n 2 [(640853, 1, .n 2 [(1223, 1, .s)]), (271, 1, .s)])])),
  (32, .n 2 [(385050089, 1, .n 2 [(908137, 1, .n 2 [(12613, 1, .n 2 [(1051, 1, .s)])])]), (6857, 1, .s)], some (37, .n 2 [(385050089, 1, .n 2 [(908137, 1, .n 2 [(12613, 1, .n 2 [(1051, 1, .s)])])]), (6959, 1, .s)])),
  (3, .n 2 [(2513222523101, 1, .n 2 [(13178933, 1, .n 2 [(13339, 1, .n 2 [(19, 1, .s), (3, 3, .s)])])])], some (7, .n 2 [(2513222523101, 1, .n 2 [(13178933, 1, .n 2 [(13339, 1, .n 2 [(19, 1, .s), (3, 3, .s)])])])])),
  (67, .n 2 [(45079046009, 1, .n 2 [(5634880751, 1, .n 2 [(22539523, 1, .n 2 [(70879, 1, .n 2 [(11813, 1, .n 2 [(2953, 1, .s)])])])])]), (295271, 1, .n 2 [(29527, 1, .n 2 [(37, 1, .s), (19, 1, .s)])])], some (79, .n 2 [(45079046009, 1, .n 2 [(5634880751, 1, .n 2 [(22539523, 1, .n 2 [(70879, 1, .n 2 [(11813, 1, .n 2 [(2953, 1, .s)])])])])]), (6889081, 1, .n 2 [(307, 1, .s), (17, 1, .s)])])),
  (7, .n 2 [(8104667, 1, .n 2 [(4052333, 1, .n 2 [(1669, 1, .s), (607, 1, .s)])]), (47309, 1, .n 2 [(11827, 1, .n 2 [(73, 1, .s), (3, 4, .s)])])], some (30, .n 2 [(8104667, 1, .n 2 [(4052333, 1, .n 2 [(1669, 1, .s), (607, 1, .s)])]), (47309, 1, .n 2 [(11827, 1, .n 2 [(73, 1, .s), (3, 4, .s)])])])),
  (7, .n 2 [(26571111569, 1, .n 2 [(23390063, 1, .n 2 [(3457, 1, .s), (199, 1, .s)])])], some (8, .n 2 [(26571111569, 1, .n 2 [(23390063, 1, .n 2 [(3457, 1, .s), (199, 1, .s)])])])),
  (13, .n 2 [(349038091, 1, .n 2 [(15451, 1, .n 3 [(103, 1, .s), (5, 2, .s)]), (251, 1, .s)]), (317333, 1, .n 2 [(79333, 1, .n 2 [(601, 1, .s)])])], some (37, .n 2 [(349038091, 1, .n 2 [(15451, 1, .n 3 [(103, 1, .s), (5, 2, .s)]), (251, 1, .s)]), (317333, 1, .n 2 [(79333, 1, .n 2 [(601, 1, .s)])])])),
  (12, .n 2 [(26711, 1, .n 2 [(2671, 1, .s)]), (9829, 1, .s), (2003, 1, .s)], some (32, .n 2 [(26711, 1, .n 2 [(2671, 1, .s)]), (9829, 1, .s), (2003, 1, .s)])),
  (31, .n 2 [(770311, 1, .n 2 [(317, 1, .s), (3, 5, .s)]), (4327, 1, .s), (3251, 1, .s)], some (38, .n 2 [(770311, 1, .n 2 [(317, 1, .s), (3, 5, .s)]), (4327, 1, .s), (3593, 1, .s)])),
  (65, .n 2 [(60839219714047, 1, .n 2 [(1776197, 1, .n 2 [(23371, 1, .n 2 [(41, 1, .s), (19, 1, .s)])]), (335809, 1, .n 7 [(53, 1, .s), (2, 6, .s)])])], some (132, .n 2 [(60839219714047, 1, .n 2 [(1776197, 1, .n 2 [(23371, 1, .n 2 [(41, 1, .s), (19, 1, .s)])]), (335809, 1, .n 7 [(53, 1, .s), (2, 6, .s)])]), (30207481, 1, .n 2 [(1811, 1, .s), (139, 1, .s)])])),
  (3, .n 2 [(2857199, 1, .n 2 [(347, 1, .s), (179, 1, .s)]), (1931, 1, .s)], some (8, .n 2 [(2857199, 1, .n 2 [(347, 1, .s), (179, 1, .s)]), (1931, 1, .s)])),
  (3, .n 2 [(6752024647729, 1, .n 2 [(140667180161, 1, .n 2 [(456949, 1, .n 2 [(4231, 1, .s)])])])], some (5, .n 2 [(6752024647729, 1, .n 2 [(140667180161, 1, .n 2 [(456949, 1, .n 2 [(4231, 1, .s)])])])])),
  (13, .n 2 [(2504230711, 1, .n 2 [(12457, 1, .n 2 [(173, 1, .s)]), (6701, 1, .s)])], some (32, .n 3 [(2504230711, 1, .n 2 [(12457, 1, .n 2 [(173, 1, .s)]), (6701, 1, .s)]), (7, 4, .s)])),
  (17, .n 2 [(218855319311, 1, .n 2 [(19080673, 1, .n 2 [(15289, 1, .n 2 [(13, 1, .s), (7, 2, .s)])])])], some (48, .n 2 [(218855319311, 1, .n 2 [(19080673, 1, .n 2 [(15289, 1, .n 2 [(13, 1, .s), (7, 2, .s)])])]), (48121, 1, .n 2 [(401, 1, .s)])])),
  (10, .n 2 [(52321891, 1, .n 2 [(1744063, 1, .n 2 [(290677, 1, .n 2 [(24223, 1, .n 2 [(367, 1, .s)])])])]), (3853, 1, .s)], some (66, .n 2 [(52321891, 1, .n 2 [(1744063, 1, .n 2 [(290677, 1, .n 2 [(24223, 1, .n 2 [(367, 1, .s)])])])]), (3853, 1, .s), (719, 1, .s)])),
  (3, .n 2 [(1966499, 1, .n 2 [(7177, 1, .s)]), (983809, 1, .n 11 [(61, 1, .s), (2, 8, .s)])], some (9, .n 2 [(1966499, 1, .n 2 [(7177, 1, .s)]), (983809, 1, .n 11 [(61, 1, .s), (2, 8, .s)])])),
  (5, .n 2 [(1199570861, 1, .n 2 [(59978543, 1, .n 2 [(2306867, 1, .n 2 [(3571, 1, .s)])])])], some (18, .n 2 [(1199570861, 1, .n 2 [(59978543, 1, .n 2 [(2306867, 1, .n 2 [(3571, 1, .s)])])]), (619, 1, .s)])),
  (11, .n 2 [(210463857031, 1, .n 2 [(1316963, 1, .n 2 [(3943, 1, .s)])])], some (18, .n 2 [(210463857031, 1, .n 2 [(1316963, 1, .n 2 [(3943, 1, .s)])])])),
  (29, .n 2 [(247951633, 1, .n 2 [(5165659, 1, .n 2 [(286981, 1, .n 2 [(4783, 1, .s)])])]), (790189, 1, .n 2 [(409, 1, .s), (23, 1, .s)])], some (43, .n 2 [(247951633, 1, .n 2 [(5165659, 1, .n 2 [(286981, 1, .n 2 [(4783, 1, .s)])])]), (790189, 1, .n 2 [(409, 1, .s), (23, 1, .s)])])),
  (9, .n 2 [(175433287, 1, .n 2 [(1487, 1, .s), (53, 2, .s)]), (52517, 1, .n 2 [(691, 1, .s)])], some (11, .n 2 [(175433287, 1, .n 2 [(1487, 1, .s), (53, 2, .s)]), (52517, 1, .n 2 [(691, 1, .s)])])),
  (4, .n 2 [(764280217, 1, .n 2 [(20773, 1, .n 2 [(577, 1, .s)]), (73, 1, .s)])], some (21, .n 2 [(764280217, 1, .n 2 [(20773, 1, .n 2 [(577, 1, .s)]), (73, 1, .s)]), (547, 1, .s)])),
  (24, .n 2 [(50033299124261, 1, .n 2 [(7423338149, 1, .n 2 [(742037, 1, .n 2 [(3947, 1, .s)])])])], some (41, .n 2 [(50033299124261, 1, .n 2 [(7423338149, 1, .n 2 [(742037, 1, .n 2 [(3947, 1, .s)])])])])),
  (6, .n 2 [(2937971, 1, .n 2 [(47, 2, .s)]), (2162249, 1, .n 2 [(24571, 1, .n 7 [(13, 1, .s), (3, 3, .s)])])], some (16, .n 2 [(2937971, 1, .n 2 [(47, 2, .s)]), (2162249, 1, .n 2 [(24571, 1, .n 7 [(13, 1, .s), (3, 3, .s)])])])),
  (8, .n 2 [(1069553492671, 1, .n 2 [(201517, 1, .n 2 [(2399, 1, .s)]), (439, 1, .s)])], some (9, .n 2 [(1069553492671, 1, .n 2 [(201517, 1, .n 2 [(2399, 1, .s)]), (439, 1, .s)])])),
  (3, .n 2 [(356093047, 1, .n 2 [(19782947, 1, .n 2 [(9891473, 1, .n 2 [(26879, 1, .n 2 [(151, 1, .s), (89, 1, .s)])])])])], some (7, .n 2 [(356093047, 1, .n 2 [(19782947, 1, .n 2 [(9891473, 1, .n 2 [(26879, 1, .n 2 [(151, 1, .s), (89, 1, .s)])])])]), (9349, 1, .s)])),
  (63, .n 2 [(1218009514118021, 1, .n 2 [(4684651977377, 1, .n 2 [(370133, 1, .n 2 [(13219, 1, .n 2 [(2203, 1, .s)])]), (56503, 1, .n 2 [(73, 1, .s), (43, 1, .s)])])])], some (156, .n 2 [(1218009514118021, 1, .n 2 [(4684651977377, 1, .n 2 [(370133, 1, .n 2 [(13219, 1, .n 2 [(2203, 1, .s)])]), (56503, 1, .n 2 [(73, 1, .s), (43, 1, .s)])])]), (903740479, 1, .n 2 [(150623413, 1, .n 2 [(28723, 1, .n 2 [(4787, 1, .s)])])])])),
  (8, .n 5 [(56118901, 1, .n 2 [(661, 1, .s), (283, 1, .s)]), (2, 8, .s)], some (54, .n 2 [(56118901, 1, .n 2 [(661, 1, .s), (283, 1, .s)]), (20023, 1, .n 2 [(71, 1, .s), (47, 1, .s)]), (953, 1, .s)])),
  (13, .n 2 [(158683747, 1, .n 2 [(119671, 1, .n 2 [(3989, 1, .s)])]), (7087043, 1, .n 2 [(2383, 1, .s), (1487, 1, .s)])], some (44, .n 2 [(158683747, 1, .n 2 [(119671, 1, .n 2 [(3989, 1, .s)])]), (7087043, 1, .n 2 [(2383, 1, .s), (1487, 1, .s)])])),
  (14, .n 2 [(13873, 1, .n 2 [(17, 2, .s)]), (7027, 1, .s), (1187, 1, .s)], some (49, .n 2 [(13873, 1, .n 2 [(17, 2, .s)]), (7027, 1, .s), (1871, 1, .s), (1187, 1, .s)])),
  (3, .n 2 [(851335711, 1, .n 2 [(46751, 1, .n 2 [(17, 1, .s), (5, 3, .s)])])], some (9, .n 2 [(851335711, 1, .n 2 [(46751, 1, .n 2 [(17, 1, .s), (5, 3, .s)])]), (1033, 1, .s)])),
  (11, .n 2 [(691072399, 1, .n 2 [(193, 1, .s), (31, 2, .s)]), (5783, 1, .s)], some (32, .n 2 [(691072399, 1, .n 2 [(193, 1, .s), (31, 2, .s)]), (5783, 1, .s)])),
  (23, .n 2 [(4366289, 1, .n 2 [(8803, 1, .s)]), (6971, 1, .s)], some (25, .n 2 [(4366289, 1, .n 2 [(8803, 1, .s)]), (6971, 1, .s), (3413, 1, .s)])),
  (17, .n 2 [(1742312449, 1, .n 7 [(1949, 1, .s), (2, 10, .s)]), (4801, 1, .s)], some (23, .n 2 [(1742312449, 1, .n 7 [(1949, 1, .s), (2, 10, .s)]), (4801, 1, .s)])),
  (17, .n 2 [(2897645806879, 1, .n 2 [(482940967813, 1, .n 2 [(40245080651, 1, .n 2 [(1251791, 1, .n 2 [(829, 1, .s), (151, 1, .s)])])])])], some (32, .n 2 [(2897645806879, 1, .n 2 [(482940967813, 1, .n 2 [(40245080651, 1, .n 2 [(1251791, 1, .n 2 [(829, 1, .s), (151, 1, .s)])])])])])),
  (13, .n 2 [(33075784213, 1, .n 2 [(33403, 1, .n 2 [(293, 1, .s)]), (101, 1, .s)])], some (58, .n 2 [(33075784213, 1, .n 2 [(33403, 1, .n 2 [(293, 1, .s)]), (101, 1, .s)]), (25229, 1, .n 2 [(53, 1, .s), (17, 1, .s)])]))
]

private def allChunks : List (ℕ × List Entry) := [(2, chunk0), (52, chunk1), (102, chunk2), (152, chunk3), (202, chunk4), (252, chunk5)]

private def pValComp : ℕ :=
  runPBlocks (pow2 (302 * 301)) (pow2 302) (pow2 (302 * 30)) 10 0 (pow2 302) 1

private def qValComp : ℕ :=
  runQBlocks (pow2 (302 * 301)) (pow2 302) (pow2 (302 * 30)) 10 (pow2 302) 1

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

private lemma mem_allChunks_cover (n : ℕ) (hn1 : 1 < n) (hn2 : n ≤ 300) :
    ∃ p ∈ allChunks, p.1 ≤ n ∧ n < p.1 + p.2.length := by
  by_cases h0 : n < 52
  · exact ⟨(2, chunk0), by simp [allChunks], by omega, by dsimp only; have : chunk0.length = 50 := rfl; omega⟩
  by_cases h1 : n < 102
  · exact ⟨(52, chunk1), by simp [allChunks], by omega, by dsimp only; have : chunk1.length = 50 := rfl; omega⟩
  by_cases h2 : n < 152
  · exact ⟨(102, chunk2), by simp [allChunks], by omega, by dsimp only; have : chunk2.length = 50 := rfl; omega⟩
  by_cases h3 : n < 202
  · exact ⟨(152, chunk3), by simp [allChunks], by omega, by dsimp only; have : chunk3.length = 50 := rfl; omega⟩
  by_cases h4 : n < 252
  · exact ⟨(202, chunk4), by simp [allChunks], by omega, by dsimp only; have : chunk4.length = 50 := rfl; omega⟩
  · exact ⟨(252, chunk5), by simp [allChunks], by omega, by dsimp only; have : chunk5.length = 49 := rfl; omega⟩

end OMA_oeis_a238577_R1_H1

theorem OMA.solution : OMA.R_oeis_a238577_R1.H1 := by
  have hok := OMA_oeis_a238577_R1_H1.checkAll_ok
  unfold OMA_oeis_a238577_R1_H1.checkAll at hok
  simp only [List.all_eq_true] at hok
  have hP0 := OMA_oeis_a238577_R1_H1.packed_init 302 301 (by decide) (by decide)
    (fun n => (OMA_oeis_a238577_R1_H1.pSet 0 n).card) OMA_oeis_a238577_R1_H1.pSet_zero
  have hQ0 := OMA_oeis_a238577_R1_H1.packed_init 302 301 (by decide) (by decide)
    (fun n => (OMA_oeis_a238577_R1_H1.qSet 0 n).card) OMA_oeis_a238577_R1_H1.qSet_zero
  have hP := OMA_oeis_a238577_R1_H1.runPBlocks_sound
    (OMA_oeis_a238577_R1_H1.pow2 (302 * 301)) (OMA_oeis_a238577_R1_H1.pow2 302)
    (OMA_oeis_a238577_R1_H1.pow2 (302 * 30))
    (OMA_oeis_a238577_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a238577_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a238577_R1_H1.pow2_eq _ (by decide))
    10 0 (OMA_oeis_a238577_R1_H1.pow2 302) 1
    (OMA_oeis_a238577_R1_H1.pow2_eq _ (by decide)) hP0
  have hQ := OMA_oeis_a238577_R1_H1.runQBlocks_sound
    (OMA_oeis_a238577_R1_H1.pow2 (302 * 301)) (OMA_oeis_a238577_R1_H1.pow2 302)
    (OMA_oeis_a238577_R1_H1.pow2 (302 * 30))
    (OMA_oeis_a238577_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a238577_R1_H1.pow2_eq _ (by decide))
    (OMA_oeis_a238577_R1_H1.pow2_eq _ (by decide))
    10 0 (OMA_oeis_a238577_R1_H1.pow2 302) 1
    (OMA_oeis_a238577_R1_H1.pow2_eq _ (by decide)) hQ0
  intro n hn1 hn300
  obtain ⟨⟨start, xs⟩, hmem, hlo, hhi⟩ := OMA_oeis_a238577_R1_H1.mem_allChunks_cover n hn1 hn300
  exact OMA_oeis_a238577_R1_H1.checkChunk_sound
    OMA_oeis_a238577_R1_H1.pValComp OMA_oeis_a238577_R1_H1.qValComp hP hQ
    start xs (hok _ hmem) n hlo hhi hn300
