import OMAStatements.S_oeis_a340530

namespace Sol

open OMA.S_oeis_a340530

private lemma count_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) (d : ℕ) :
    (∑ x ∈ s, f x).count d = ∑ x ∈ s, (f x).count d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

private lemma card_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ x ∈ s, f x).card = ∑ x ∈ s, (f x).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

private lemma list_flatMap_replicate_sum (L : List ℕ) (c : ℕ → ℕ) (g : ℕ → ℕ)
    (h : ℕ → Multiset ℕ) :
    ((L.flatMap fun k => List.replicate (c k) (g k)).map h).sum =
      (L.map fun k => c k • h (g k)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, List.map_cons, List.sum_cons, ih]

private lemma list_range_sum (n : ℕ) (F : ℕ → Multiset ℕ) :
    ((List.range n).map F).sum = ∑ k ∈ Finset.range n, F k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma list_map_card_sum (L : List ℕ) (f : ℕ → Multiset ℕ) :
    (L.map f).sum.card = (L.map fun r => (f r).card).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Multiset.card_add, ih]

private lemma divisorsUpTo_card (r : ℕ) : (divisorsUpTo r).card = A006218 r := by
  unfold divisorsUpTo A006218
  rw [card_finset_sum]
  rfl

private lemma allParts_card (n : ℕ) : (allParts n).card = A284870 n := by
  unfold allParts A284870
  rw [card_finset_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [card_finset_sum]

private lemma count_divisorsUpTo_zero (r : ℕ) : (divisorsUpTo r).count 0 = 0 := by
  unfold divisorsUpTo
  rw [count_finset_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact Multiset.count_eq_zero.mpr (by simp)

private lemma count_allParts_zero (n : ℕ) : (allParts n).count 0 = 0 := by
  unfold allParts
  rw [count_finset_sum]
  refine Finset.sum_eq_zero fun N _ => ?_
  rw [count_finset_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  exact Multiset.count_eq_zero.mpr fun h => by have := q.parts_pos h; omega

private lemma count_divisorsUpTo_pos {r n d : ℕ} (hd : 1 ≤ d) (hr : r ≤ n) :
    (divisorsUpTo r).count d = ∑ m ∈ Finset.Icc 1 n, if m * d ≤ r then 1 else 0 := by
  unfold divisorsUpTo
  rw [count_finset_sum]
  have hterm : ∀ i ∈ Finset.Icc 1 r,
      (Nat.divisors i).val.count d = ∑ m ∈ Finset.Icc 1 n, if m * d = i then 1 else 0 := by
    intro i hi
    have hi_bounds := Finset.mem_Icc.mp hi
    by_cases hdvd : d ∣ i
    · have hmem : d ∈ (Nat.divisors i).val := Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
      rw [Multiset.count_eq_one_of_mem (Nat.divisors i).nodup hmem]
      obtain ⟨m0, hm0⟩ := hdvd
      have hm0_eq : m0 * d = i := by linarith
      have hm0_mem : m0 ∈ Finset.Icc 1 n := by
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · by_contra hlt
          have : m0 = 0 := by omega
          rw [this, zero_mul] at hm0_eq
          omega
        · have : m0 ≤ m0 * d := Nat.le_mul_of_pos_right m0 hd
          omega
      rw [Finset.sum_eq_single m0]
      · simp [hm0_eq]
      · intro m _ hmne
        rw [if_neg]
        intro heq
        exact hmne (Nat.eq_of_mul_eq_mul_right hd (heq.trans hm0_eq.symm))
      · intro hnot
        exact absurd hm0_mem hnot
    · have hnmem : d ∉ (Nat.divisors i).val := by
        intro hmem
        exact hdvd (Nat.mem_divisors.mp hmem).1
      rw [Multiset.count_eq_zero.mpr hnmem]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [if_neg]
      intro heq
      exact hdvd ⟨m, by linarith⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_bounds := Finset.mem_Icc.mp hm
  have h1md : 1 ≤ m * d := Nat.mul_pos hm_bounds.1 hd
  by_cases hmr : m * d ≤ r
  · rw [if_pos hmr, Finset.sum_eq_single (m * d)]
    · simp
    · intro i _ hine
      rw [if_neg (Ne.symm hine)]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨h1md, hmr⟩) hnot
  · rw [if_neg hmr]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_bounds := Finset.mem_Icc.mp hi
    rw [if_neg (by omega)]

private lemma count_lhs_pos {n d : ℕ} (hd : 1 ≤ d) :
    ((rowA176206 n).map divisorsUpTo).sum.count d =
      ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ (Finset.range n).filter (fun k => k + m * d ≤ n), p k := by
  unfold rowA176206
  rw [list_flatMap_replicate_sum, list_range_sum, count_finset_sum]
  simp_rw [Multiset.count_nsmul]
  have hinner : ∀ k ∈ Finset.range n,
      p k * (divisorsUpTo (n - k)).count d =
        ∑ m ∈ Finset.Icc 1 n, if m * d ≤ n - k then p k else 0 := fun k _ => by
    rw [count_divisorsUpTo_pos hd (Nat.sub_le n k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 := (Finset.mem_Icc.mp hm).1
  have h1md : 1 ≤ m * d := Nat.mul_pos hm1 hd
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  by_cases hle : m * d ≤ n - k
  · rw [if_pos hle, if_pos (by omega)]
  · rw [if_neg hle, if_neg (by omega)]

private lemma nat_partition_count_mul_le {N d : ℕ} (q : Nat.Partition N) :
    q.parts.count d * d ≤ N := by
  have hle : Multiset.replicate (q.parts.count d) d ≤ q.parts := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x = d
    · subst hx; simp
    · simp [Multiset.count_replicate, Ne.symm hx]
  have hsum := congrArg Multiset.sum (tsub_add_cancel_of_le hle)
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum] at hsum
  omega

private lemma card_partition_count_ge {N m d : ℕ} (hd : 1 ≤ d) (hmd : m * d ≤ N) :
    (∑ q : Nat.Partition N, if m ≤ q.parts.count d then 1 else 0) = p (N - m * d) := by
  rw [← Finset.card_filter, ← Fintype.card_subtype]
  unfold p
  refine Fintype.card_congr ?_
  refine
    { toFun := fun q =>
        ⟨q.1.parts - Multiset.replicate m d, fun h =>
          q.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h), ?_⟩
      invFun := fun r =>
        ⟨⟨r.parts + Multiset.replicate m d, fun h => by
          rcases Multiset.mem_add.mp h with hr | hrep
          · exact r.parts_pos hr
          · rw [Multiset.mem_replicate] at hrep; omega, ?_⟩, ?_⟩
      left_inv := fun q => ?_
      right_inv := fun r => ?_ }
  · have hle : Multiset.replicate m d ≤ q.1.parts := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x = d
      · subst hx; simp [q.2]
      · simp [Multiset.count_replicate, Ne.symm hx]
    have hsum := congrArg Multiset.sum (tsub_add_cancel_of_le hle)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.1.parts_sum] at hsum
    omega
  · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, r.parts_sum]
    omega
  · simp
  · apply Subtype.ext
    apply Nat.Partition.ext
    have hle : Multiset.replicate m d ≤ q.1.parts := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x = d
      · subst hx; simp [q.2]
      · simp [Multiset.count_replicate, Ne.symm hx]
    exact tsub_add_cancel_of_le hle
  · apply Nat.Partition.ext
    simp

private lemma count_rhs_pos {n d : ℕ} (hd : 1 ≤ d) :
    (allParts n).count d =
      ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ (Finset.range n).filter (fun k => k + m * d ≤ n), p k := by
  unfold allParts
  rw [count_finset_sum]
  simp_rw [count_finset_sum]
  have hrewrite : ∀ N ∈ Finset.Icc 1 n, ∀ q : Nat.Partition N,
      q.parts.count d = ∑ m ∈ Finset.Icc 1 n, if m ≤ q.parts.count d then 1 else 0 := by
    intro N hN q
    have hN_le : N ≤ n := (Finset.mem_Icc.mp hN).2
    have hmul : q.parts.count d * d ≤ N := nat_partition_count_mul_le q
    have hc_le : q.parts.count d ≤ n := by
      calc q.parts.count d ≤ q.parts.count d * d := Nat.le_mul_of_pos_right _ hd
        _ ≤ N := hmul
        _ ≤ n := hN_le
    have hfilt : (Finset.Icc 1 n).filter (fun m => m ≤ q.parts.count d) =
        Finset.Icc 1 (q.parts.count d) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
    omega
  calc (∑ N ∈ Finset.Icc 1 n, ∑ q : Nat.Partition N, q.parts.count d)
      = ∑ N ∈ Finset.Icc 1 n, ∑ q : Nat.Partition N,
          ∑ m ∈ Finset.Icc 1 n, if m ≤ q.parts.count d then 1 else 0 := by
        refine Finset.sum_congr rfl fun N hN => Finset.sum_congr rfl fun q _ => hrewrite N hN q
    _ = ∑ m ∈ Finset.Icc 1 n, ∑ N ∈ Finset.Icc 1 n,
          ∑ q : Nat.Partition N, if m ≤ q.parts.count d then 1 else 0 := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Nat.Partition _))) (t := Finset.Icc 1 n)]
        exact Finset.sum_comm
    _ = ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ (Finset.range n).filter (fun k => k + m * d ≤ n), p k := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 := (Finset.mem_Icc.mp hm).1
        have h1md : 1 ≤ m * d := Nat.mul_pos hm1 hd
        have hN_split : ∀ N ∈ Finset.Icc 1 n,
            (∑ q : Nat.Partition N, if m ≤ q.parts.count d then 1 else 0) =
              if m * d ≤ N then p (N - m * d) else 0 := fun N _ => by
          by_cases hmd : m * d ≤ N
          · rw [if_pos hmd]
            exact card_partition_count_ge hd hmd
          · rw [if_neg hmd]
            refine Finset.sum_eq_zero fun q _ => ?_
            rw [if_neg]
            intro hmq
            have hmul1 : m * d ≤ q.parts.count d * d := Nat.mul_le_mul_right d hmq
            have hmul2 : q.parts.count d * d ≤ N := nat_partition_count_mul_le q
            omega
        rw [Finset.sum_congr rfl hN_split, ← Finset.sum_filter]
        refine Finset.sum_bij (fun N _ => N - m * d) ?_ ?_ ?_ ?_
        · intro N hN
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hN ⊢
          omega
        · intro N1 hN1 N2 hN2 heq
          simp only [Finset.mem_filter, Finset.mem_Icc] at hN1 hN2
          omega
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hk ⊢
          exact ⟨k + m * d, ⟨⟨by omega, hk.2⟩, by omega⟩, by omega⟩
        · intro N _
          rfl

private lemma multiset_eq_allParts (n : ℕ) :
    ((rowA176206 n).map divisorsUpTo).sum = allParts n := by
  ext d
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [count_allParts_zero]
    unfold rowA176206
    rw [list_flatMap_replicate_sum, list_range_sum, count_finset_sum]
    simp_rw [Multiset.count_nsmul, count_divisorsUpTo_zero, mul_zero, Finset.sum_const_zero]
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    rw [count_lhs_pos hd, count_rhs_pos hd]

theorem main_proof : type_of% @OMA.S_oeis_a340530.main := by
  intro n _
  have hms := multiset_eq_allParts n
  refine ⟨?_, hms⟩
  have hcard := congrArg Multiset.card hms
  rw [list_map_card_sum, allParts_card] at hcard
  have hmap : (rowA176206 n).map (fun r => (divisorsUpTo r).card) = row n := by
    unfold row
    refine List.map_congr_left fun r _ => divisorsUpTo_card r
  rw [hmap] at hcard
  exact hcard

end Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a340530.main :=
  Sol.main_proof
