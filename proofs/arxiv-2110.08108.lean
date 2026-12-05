import OMAStatements.S_arxiv_2110_08108

open Finset OMA.S_arxiv_2110_08108

private theorem mem_covers {n m : ℕ} {p : Nat.Partition n} :
    p ∈ covers n m ↔ requiredParts m ≤ p.parts := by
  simp [covers]

private theorem required_pos {m i : ℕ} (h : i ∈ requiredParts m) : 0 < i := by
  exact (Finset.mem_Icc.mp (show i ∈ Icc 1 m from h)).1

private theorem covers_subset (n m : ℕ) : covers n (m + 1) ⊆ covers n m := by
  intro p hp
  apply mem_covers.mpr
  refine le_trans ?_ (mem_covers.mp hp)
  apply (Multiset.le_iff_subset (Icc 1 m).nodup).mpr
  intro i hi
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ m)⟩

private theorem card_covers (n m : ℕ) : (covers n m).card = shiftedPartitionCount n m := by
  classical
  let req := requiredParts m
  by_cases h : req.sum ≤ n
  · rw [shiftedPartitionCount, if_pos h]
    let forward (p : covers n m) : Nat.Partition (n - req.sum) :=
      let hle : req ≤ p.val.parts := mem_covers.mp p.property
      { parts := p.val.parts - req
        parts_pos := fun hi => p.val.parts_pos (Multiset.mem_of_le tsub_le_self hi)
        parts_sum := by
          have hs := congrArg Multiset.sum (tsub_add_cancel_of_le hle)
          simp only [Multiset.sum_add, p.val.parts_sum] at hs
          omega }
    let backward (p : Nat.Partition (n - req.sum)) : covers n m :=
      ⟨{ parts := p.parts + req
         parts_pos := fun hi => (Multiset.mem_add.mp hi).elim p.parts_pos required_pos
         parts_sum := by rw [Multiset.sum_add, p.parts_sum, Nat.sub_add_cancel h] },
       mem_covers.mpr (by simpa using le_add_self)⟩
    let e : covers n m ≃ Nat.Partition (n - req.sum) :=
      { toFun := forward
        invFun := backward
        left_inv := fun p => Subtype.ext (Nat.Partition.ext
          (tsub_add_cancel_of_le (mem_covers.mp p.property)))
        right_inv := fun p => Nat.Partition.ext (add_tsub_cancel_right _ _) }
    simpa using Fintype.card_congr e
  · rw [shiftedPartitionCount, if_neg h]
    apply Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr _)
    intro p hp
    have hs := congrArg Multiset.sum (tsub_add_cancel_of_le (mem_covers.mp hp))
    rw [Multiset.sum_add, p.parts_sum] at hs
    apply h
    change (requiredParts m).sum ≤ n
    omega

private theorem final_cover (n : ℕ) : covers n (n + 1) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hmem : n + 1 ∈ requiredParts (n + 1) := by
    change n + 1 ∈ Icc 1 (n + 1)
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), le_rfl⟩
  have hle := p.le_of_mem_parts (Multiset.mem_of_le (mem_covers.mp hp) hmem)
  omega

private theorem telescope (a b : ℕ → ℂ) (N : ℕ) :
    (∑ m ∈ range N, (a m - a (m + 1)) * b (m + 1)) =
      (∑ m ∈ range N, (b (m + 1) - b m) * a m) + a 0 * b 0 - a N * b N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [sum_range_succ]
    rw [ih]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_08108.main := by
  intro n k hk z
  let a (m : ℕ) : ℂ := (covers n m).card
  let b (m : ℕ) : ℂ := (m : ℂ) ^ k * z ^ m
  have hm (m : ℕ) : (mexCount n m : ℂ) = a m - a (m + 1) := by
    simp only [mexCount, card_sdiff_of_subset (covers_subset n m), a]
    exact Nat.cast_sub (card_le_card (covers_subset n m))
  have hb : b 0 = 0 := by simp [b, zero_pow hk.ne']
  have ha : a (n + 1) = 0 := by simp [a, final_cover]
  calc
    _ = ∑ m ∈ range (n + 1), (a m - a (m + 1)) * b (m + 1) := by
      simp_rw [hm, b, mul_assoc]
    _ = ∑ m ∈ range (n + 1), (b (m + 1) - b m) * a m := by
      simpa [hb, ha] using telescope a b (n + 1)
    _ = _ := by simp only [a, b, card_covers]
