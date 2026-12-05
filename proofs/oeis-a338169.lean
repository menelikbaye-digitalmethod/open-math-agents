import OMAStatements.S_oeis_a338169

-- Proof idea: the sequences with maximum n are the orderings of insert n t for the subsets t of
-- 1..n-1; each t gives (|t|+1)! lists, all with sum n + sum(t). The reflection x -> n - x maps
-- the subsets of 1..n-1 onto themselves and keeps their size, so the sum over t of
-- w(|t|) * sum(t) equals the sum of w(|t|) * n|t|/2. Grouping the subsets by size, the total is
-- Sum_j binomial(n-1,j) (j+1)! (n + n j/2), which agrees termwise with the formula of A281912.

namespace S07A338169

open OMA.S_oeis_a338169 Finset

def Rf (n : ℕ) (t : Finset ℕ) : Finset ℕ := t.image (n - ·)

theorem notMem_U {n t} (ht : t ⊆ Icc 1 (n - 1)) : n ∉ t := fun h => by
  have := mem_Icc.mp (ht h); omega

theorem mem_Fs (n : ℕ) (hn : 1 ≤ n) (l : List ℕ) :
    l ∈ (Icc 1 (n - 1)).powerset.biUnion (fun t => (insert n t).toList.permutations.toFinset) ↔ IsSeq n l := by
  simp only [mem_biUnion, mem_powerset, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨t, ht, hl⟩
    refine ⟨hl.nodup_iff.mpr (nodup_toList _), fun x hx => ?_, hl.symm.subset (by simp)⟩
    have := hl.subset hx
    simp at this
    rcases this with rfl | h
    · omega
    · have := mem_Icc.mp (ht h); omega
  · rintro ⟨hnd, hr, hmem⟩
    refine ⟨l.toFinset.erase n, fun x hx => ?_,
      List.perm_of_nodup_nodup_toFinset_eq hnd (nodup_toList _) (by simp [hmem])⟩
    simp at hx
    have := hr x hx.2
    simp; omega

theorem disj (n : ℕ) :
    ((Icc 1 (n - 1)).powerset : Set (Finset ℕ)).PairwiseDisjoint
      (fun t => (insert n t).toList.permutations.toFinset) := by
  intro t1 ht1 t2 ht2 hne
  simp only [Function.onFun, disjoint_left, List.mem_toFinset, List.mem_permutations]
  intro l h1 h2
  apply hne
  rw [mem_coe, mem_powerset] at ht1 ht2
  have e : insert n t1 = insert n t2 := by
    simpa using (List.toFinset_eq_of_perm _ _ h1).symm.trans (List.toFinset_eq_of_perm _ _ h2)
  rw [← erase_insert (notMem_U ht1), e, erase_insert (notMem_U ht2)]

theorem sum_Lp (n : ℕ) (t : Finset ℕ) (ht : t ⊆ Icc 1 (n - 1)) :
    ∑ l ∈ (insert n t).toList.permutations.toFinset, (l.sum : ℚ) = ((t.card + 1).factorial : ℚ) * ((n : ℚ) + ∑ x ∈ t, (x : ℚ)) := by
  have hnt := notMem_U ht
  rw [sum_congr rfl (g := fun _ => (n : ℚ) + ∑ x ∈ t, (x : ℚ)) fun l hl => by
      rw [(List.mem_permutations.mp (List.mem_toFinset.mp hl)).sum_eq, sum_toList, sum_insert hnt]; push_cast; rfl,
    sum_const, List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
    List.length_permutations, length_toList, card_insert_of_notMem hnt, nsmul_eq_mul]

theorem Rf_inj (n : ℕ) (t : Finset ℕ) (ht : t ⊆ Icc 1 (n - 1)) :
    Set.InjOn (n - ·) (t : Set ℕ) := fun x hx y hy (h : n - x = n - y) => by
  have := mem_Icc.mp (ht hx); have := mem_Icc.mp (ht hy); omega

theorem Rf_sub (n : ℕ) (t : Finset ℕ) (ht : t ⊆ Icc 1 (n - 1)) : Rf n t ⊆ Icc 1 (n - 1) := by
  intro y hy
  simp only [Rf, mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have := mem_Icc.mp (ht hx)
  simp; omega

theorem Rf_Rf (n : ℕ) (t : Finset ℕ) (ht : t ⊆ Icc 1 (n - 1)) : Rf n (Rf n t) = t := by
  rw [Rf, Rf, image_image]
  exact (image_congr fun x hx => by have := mem_Icc.mp (ht hx); simp; omega).trans image_id

theorem pair_sum (n : ℕ) (t : Finset ℕ) (ht : t ⊆ Icc 1 (n - 1)) :
    ∑ x ∈ t, (x : ℚ) + ∑ y ∈ Rf n t, (y : ℚ) = (n : ℚ) * (t.card : ℚ) := by
  rw [Rf, sum_image (Rf_inj n t ht), ← sum_add_distrib, sum_congr rfl fun x hx => by
    have := mem_Icc.mp (ht hx)
    rw [Nat.cast_sub (by omega : x ≤ n), add_sub_cancel], sum_const, nsmul_eq_mul, mul_comm]

theorem total_eq (n : ℕ) :
    ∑ t ∈ (Icc 1 (n - 1)).powerset, ((t.card + 1).factorial : ℚ) * ((n : ℚ) + ∑ x ∈ t, (x : ℚ)) =
      ∑ t ∈ (Icc 1 (n - 1)).powerset,
        ((t.card + 1).factorial : ℚ) * ((n : ℚ) + (n : ℚ) * (t.card : ℚ) / 2) := by
  have hsym : ∑ t ∈ (Icc 1 (n - 1)).powerset,
        ((t.card + 1).factorial : ℚ) * ∑ y ∈ Rf n t, (y : ℚ) =
      ∑ t ∈ (Icc 1 (n - 1)).powerset, ((t.card + 1).factorial : ℚ) * ∑ x ∈ t, (x : ℚ) := by
    apply sum_nbij' (Rf n) (Rf n) <;> intro t ht <;> have ht := mem_powerset.mp ht <;>
      first | exact mem_powerset.mpr (Rf_sub n t ht) | exact Rf_Rf n t ht | rw [Rf, card_image_of_injOn (Rf_inj n t ht)]
  have hpair := sum_congr rfl fun t ht => congrArg (((t.card + 1).factorial : ℚ) * ·)
    (pair_sum n t (mem_powerset.mp ht))
  simp only [mul_add, sum_add_distrib] at hpair ⊢
  rw [hsym] at hpair
  simp only [← mul_div_assoc, ← sum_div]
  linarith

theorem term_eq (m j : ℕ) (hj : j < m + 1) :
    (m.choose j : ℚ) * (((j + 1).factorial : ℚ) *
        (((m + 1 : ℕ) : ℚ) + ((m + 1 : ℕ) : ℚ) * (j : ℚ) / 2)) =
      ((m + 1).factorial : ℚ) * (((j + 2).choose 2 : ℚ) / ((m + 1 + 1 - (j + 2)).factorial : ℚ)) := by
  rw [Nat.cast_choose ℚ (by omega : j ≤ m), Nat.cast_choose_two,
    show m + 1 + 1 - (j + 2) = m - j by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp <;> ring

theorem value_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ l ∈ (Icc 1 (n - 1)).powerset.biUnion (fun t => (insert n t).toList.permutations.toFinset), (l.sum : ℚ) = A281912 n := by
  rw [sum_biUnion (disj n), sum_congr rfl fun t ht => sum_Lp n t (mem_powerset.mp ht), total_eq n]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_powerset_apply_card (fun j => ((j + 1).factorial : ℚ) * (((m + 1 : ℕ) : ℚ) + ((m + 1 : ℕ) : ℚ) * (j : ℚ) / 2)),
    Nat.card_Icc, A281912, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, mul_sum]
  simp only [nsmul_eq_mul, add_tsub_cancel_right]
  refine sum_congr (by simp) fun j hj => ?_
  rw [add_comm 2 j]
  exact term_eq m j (by simpa using hj)

end S07A338169

theorem OMA.solution : type_of% @OMA.S_oeis_a338169.main := fun n hn =>
  ⟨⟨_, S07A338169.mem_Fs n hn⟩, fun G hG => by
    rw [← S07A338169.value_eq n hn]; congr; ext l; rw [hG, S07A338169.mem_Fs n hn]⟩
