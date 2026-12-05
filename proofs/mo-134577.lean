import OMAStatements.S_mo_134577
import Mathlib

namespace OMA.S_mo_134577

private def enumPart : (m : ℕ) → ℕ → List (Fin m → ℕ)
  | 0, rem => if rem = 0 then [Fin.elim0] else []
  | m + 1, rem =>
    (List.range (rem / (m + 1) + 1)).flatMap fun c =>
      (enumPart m (rem - (m + 1) * c)).map fun a => Fin.snoc a c

private lemma mem_enumPart : ∀ (m rem : ℕ) (a : Fin m → ℕ),
    a ∈ enumPart m rem ↔ ∑ i : Fin m, (i.val + 1) * a i = rem := by
  intro m
  induction m with
  | zero =>
    intro rem a
    simp only [enumPart, Finset.univ_eq_empty, Finset.sum_empty]
    split_ifs with h
    · subst h
      simp only [List.mem_singleton, iff_true]
      ext i; exact i.elim0
    · simp only [List.not_mem_nil, false_iff]
      exact Ne.symm h
  | succ m ih =>
    intro rem a
    simp only [enumPart, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨c, hc, b, hb, rfl⟩
      rw [ih] at hb
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
      have hle : (m + 1) * c ≤ rem := by
        have h1 : c ≤ rem / (m + 1) := Nat.lt_succ_iff.mp hc
        calc (m + 1) * c ≤ (m + 1) * (rem / (m + 1)) := Nat.mul_le_mul_left _ h1
          _ ≤ rem := Nat.mul_div_le rem (m + 1)
      omega
    · intro hsum
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [Fin.val_castSucc, Fin.val_last] at hsum
      refine ⟨a (Fin.last m), ?_, fun i => a i.castSucc, ?_, ?_⟩
      · have hle : (m + 1) * a (Fin.last m) ≤ rem := by omega
        exact Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (by linarith))
      · rw [ih]
        omega
      · ext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp

private lemma nodup_enumPart : ∀ (m rem : ℕ), (enumPart m rem).Nodup := by
  intro m
  induction m with
  | zero =>
    intro rem
    simp only [enumPart]
    split_ifs <;> simp
  | succ m ih =>
    intro rem
    simp only [enumPart]
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => (ih _).map ?_, ?_⟩
    · intro a1 a2 h
      ext i
      have := congrFun h i.castSucc
      simpa using this
    · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
      intro x hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨a1, _, rfl⟩
      rcases hx2 with ⟨a2, _, h2⟩
      have hlast := congrFun h2 (Fin.last m)
      simp only [Fin.snoc_last, List.getElem_range] at hlast
      omega

private lemma toFinset_enumPart (n : ℕ) : (enumPart n n).toFinset = partitions n := by
  ext a
  simp only [List.mem_toFinset, mem_enumPart, partitions, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    have hle : (i.val + 1) * a i ≤ n := by
      calc (i.val + 1) * a i ≤ ∑ j : Fin n, (j.val + 1) * a j :=
            Finset.single_le_sum (f := fun j : Fin n => (j.val + 1) * a j)
              (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = n := hsum
    exact Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos i.val)).mpr (by linarith))
  · exact fun h => h.2

private def evenPartsL {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ((List.finRange n).map fun i => if (i.val + 1) % 2 = 0 then a i else 0).sum

private def largestRepeatedL {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ((List.finRange n).filter fun i => decide (2 ≤ a i)).foldr (fun i acc => max (i.val + 1) acc) 0

private def halfMultL {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ((List.finRange n).map fun i => a i / 2).sum

private lemma evenPartsL_eq {n : ℕ} (a : Fin n → ℕ) : evenPartsL a = evenParts a := by
  unfold evenPartsL evenParts
  rw [Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.even_iff]

private lemma halfMultL_eq {n : ℕ} (a : Fin n → ℕ) : halfMultL a = halfMult a := by
  unfold halfMultL halfMult
  rw [Fin.sum_univ_def]

private lemma foldr_max_eq_sup {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ l : List α, l.foldr (fun x acc => max (f x) acc) 0 = l.toFinset.sup f := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.toFinset_cons, Finset.sup_insert, ih]

private lemma largestRepeatedL_eq {n : ℕ} (a : Fin n → ℕ) :
    largestRepeatedL a = largestRepeated a := by
  unfold largestRepeatedL largestRepeated
  rw [foldr_max_eq_sup]
  congr 1
  ext i
  simp

private lemma card_filter_eq_length {n : ℕ} (f : (Fin n → ℕ) → ℕ) (k : ℕ) :
    ((partitions n).filter fun a => f a = k).card =
      ((enumPart n n).filter fun a => decide (f a = k)).length := by
  rw [← toFinset_enumPart, ← List.toFinset_card_of_nodup ((nodup_enumPart n n).filter _)]
  congr 1
  ext a
  simp

private def checkAll : Bool :=
  (List.range 9).all fun n =>
    (List.range (n + 1)).all fun k =>
      let ps := enumPart n n
      let c1 := (ps.filter fun a => decide (evenPartsL a = k)).length
      let c2 := (ps.filter fun a => decide (largestRepeatedL a = k)).length
      let c3 := (ps.filter fun a => decide (halfMultL a = k)).length
      decide (c1 = c2 ∧ c1 = c3)

private lemma checkAll_true : checkAll = true := by decide

theorem w_main : type_of% @OMA.S_mo_134577.main := by
  intro n hn k
  by_cases hkn : k ≤ n
  · have h1 := List.all_eq_true.mp checkAll_true n (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr (by omega))
    have h3 := of_decide_eq_true h2
    simp only [card_filter_eq_length, ← evenPartsL_eq, ← largestRepeatedL_eq, ← halfMultL_eq]
    exact h3
  · have hgt : n < k := by omega
    have he1 : ((partitions n).filter fun a => evenParts a = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha hEq
      have hsum : ∑ i : Fin n, (i.val + 1) * a i = n := (Finset.mem_filter.mp ha).2
      have hle : evenParts a ≤ ∑ i : Fin n, (i.val + 1) * a i := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        · exact Nat.zero_le _
      omega
    have he2 : ((partitions n).filter fun a => largestRepeated a = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ hEq
      have hle : largestRepeated a ≤ n := by
        apply Finset.sup_le
        intro i _
        exact i.isLt
      omega
    have he3 : ((partitions n).filter fun a => halfMult a = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha hEq
      have hsum : ∑ i : Fin n, (i.val + 1) * a i = n := (Finset.mem_filter.mp ha).2
      have hle : halfMult a ≤ ∑ i : Fin n, (i.val + 1) * a i := by
        apply Finset.sum_le_sum
        intro i _
        calc a i / 2 ≤ a i := Nat.div_le_self _ _
          _ ≤ (i.val + 1) * a i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    rw [he1, he2, he3]
    exact ⟨rfl, rfl⟩

end OMA.S_mo_134577

theorem OMA.solution : type_of% @OMA.S_mo_134577.main := OMA.S_mo_134577.w_main
