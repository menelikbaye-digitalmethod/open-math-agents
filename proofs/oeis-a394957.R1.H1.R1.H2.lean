import OMAReductions.R_oeis_a394957_R1_H1_R1
import Mathlib

/-!
For each nonexceptional Pascal row, form the upper-triangular list of
pair sums. Each list obtained by fixing the first coefficient is already
increasing. Merge these lists and check consecutive strict inequalities
in the kernel. The merge need only preserve the multiset of sums.
-/

namespace OMA.PascalSumsetMiddle

open OMA.S_oeis_a394957

private def coefficients (n : ℕ) : List ℕ :=
  (List.range (n / 2 + 1)).map fun i => n.descFactorial i / i.factorial

private def pairRuns : List ℕ → List (List ℕ)
  | [] => []
  | a :: as => ((a :: as).map (a + ·)) :: pairRuns as

private def pairSums (l : List ℕ) : List ℕ := (pairRuns l).flatten

private lemma mem_pairSums {s : ℕ} {l : List ℕ} (hs : s ∈ pairSums l) :
    ∃ a ∈ l, ∃ b ∈ l, a + b = s := by
  induction l with
  | nil => simp [pairSums, pairRuns] at hs
  | cons a as ih =>
    rw [pairSums, pairRuns, List.flatten_cons, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨b, hb, hab⟩ := List.mem_map.mp hs
      exact ⟨a, List.mem_cons_self, b, hb, hab⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := ih hs
      exact ⟨x, List.mem_cons_of_mem a hx, y, List.mem_cons_of_mem a hy, hxy⟩

private lemma pairSums_subset (n : ℕ) :
    (pairSums (coefficients n)).toFinset ⊆ sumset n := by
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_pairSums (List.mem_toFinset.mp hs)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  rw [← Nat.choose_eq_descFactorial_div_factorial, ← Nat.choose_eq_descFactorial_div_factorial]
  apply Finset.mem_image.mpr
  by_cases hij : i ≤ j
  · exact ⟨(i, j), by simp [hi', hj', hij], rfl⟩
  · exact ⟨(j, i), by simp [hi', hj', Nat.le_of_lt (Nat.lt_of_not_ge hij)], Nat.add_comm _ _⟩

private def increasingFrom (a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs => decide (a < b) && increasingFrom b bs

private def increasing : List ℕ → Bool
  | [] => true
  | a :: as => increasingFrom a as

private lemma increasingFrom_chain (a : ℕ) (l : List ℕ) (h : increasingFrom a l = true) :
    (a :: l).IsChain (· < ·) := by
  induction l generalizing a with
  | nil => simp
  | cons b bs ih =>
    simp only [increasingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.isChain_cons_cons.mpr ⟨h.1, ih b h.2⟩

private lemma increasing_nodup (l : List ℕ) (h : increasing l = true) : l.Nodup := by
  cases l with
  | nil => simp
  | cons a l =>
    exact (List.isChain_iff_pairwise.mp (increasingFrom_chain a l h)).nodup

private def mergeFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l, r => l ++ r
  | _ + 1, [], r => r
  | _ + 1, l, [] => l
  | k + 1, a :: as, b :: bs =>
    if Nat.ble a b then a :: mergeFuel k as (b :: bs) else b :: mergeFuel k (a :: as) bs

private lemma mergeFuel_eq (k : ℕ) (l r : List ℕ) (h : l.length + r.length ≤ k) :
    mergeFuel k l r = List.merge l r Nat.ble := by
  induction k generalizing l r with
  | zero => cases l <;> cases r <;> simp_all [mergeFuel]
  | succ k ih =>
    cases l with
    | nil => simp [mergeFuel]
    | cons a as =>
      cases r with
      | nil => simp [mergeFuel]
      | cons b bs =>
        simp only [mergeFuel, List.merge]
        by_cases hab : Nat.ble a b
        · simp only [if_pos hab, ih as (b :: bs) (by simp at h ⊢; omega)]
        · simp only [if_neg hab, ih (a :: as) bs (by simp at h ⊢; omega)]

-- Merge whole runs rather than sorting individual pair sums. Explicit
-- fuel makes reduction independent of well-founded recursion.
private def mergeRuns : ℕ → List (List ℕ) → List ℕ
  | 0, l => l.flatten
  | _ + 1, [] => []
  | _ + 1, [a] => a
  | k + 1, a :: b :: bs =>
    let l := a :: b :: bs
    let middle := l.length / 2
    mergeFuel ((l.map List.length).sum) (mergeRuns k (l.take middle))
      (mergeRuns k (l.drop middle))

private lemma mergeRuns_perm (k : ℕ) (l : List (List ℕ)) : (mergeRuns k l).Perm l.flatten := by
  induction k generalizing l with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rcases l with _ | ⟨a, _ | ⟨b, bs⟩⟩
    · exact List.Perm.refl _
    · simp [mergeRuns]
    · let l := a :: b :: bs
      let m := l.length / 2
      have hflatten : (l.take m).flatten ++ (l.drop m).flatten = l.flatten := by
        rw [← List.flatten_append, List.take_append_drop]
      change (mergeFuel ((l.map List.length).sum) (mergeRuns k (l.take m))
        (mergeRuns k (l.drop m))).Perm l.flatten
      rw [mergeFuel_eq]
      · exact (List.merge_perm_append Nat.ble).trans
          (((ih _).append (ih _)).trans (List.Perm.of_eq hflatten))
      · rw [(ih (l.take m)).length_eq, (ih (l.drop m)).length_eq,
          ← List.length_append, hflatten, List.length_flatten]

private def root (n : ℕ) : ℕ := if n ≤ 300 then 17 else 18

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem middleRows (i : Fin 70) :
    let n := i.val + 281
    (n + 4 = root n ^ 2 ∨ n + 3 = root n ^ 2 ∨ n + 2 = root n ^ 2) ∨
      (increasing (mergeRuns 8 (pairRuns (coefficients n))) = true ∧
       (n / 2 + 2).choose 2 ≤ (pairSums (coefficients n)).length) := by
  fin_cases i <;> decide +kernel

end OMA.PascalSumsetMiddle

open OMA.PascalSumsetMiddle OMA.S_oeis_a394957 in
theorem OMA.solution : OMA.R_oeis_a394957_R1_H1_R1.H2 := by
  intro n hn hlo hsmall
  have h := middleRows ⟨n - 281, by omega⟩
  have hn' : n - 281 + 281 = n := by omega
  dsimp only at h
  rw [hn'] at h
  rcases h with h | ⟨hOrder, hCount⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨root n, ?_, h⟩)))
    unfold root
    split <;> decide
  · have hSorted := increasing_nodup _ hOrder
    have hDistinct : (pairSums (coefficients n)).Nodup :=
      (mergeRuns_perm 8 (pairRuns (coefficients n))).nodup_iff.mp hSorted
    have hLarge : (n / 2 + 2).choose 2 ≤ (sumset n).card := calc
      _ ≤ (pairSums (coefficients n)).length := hCount
      _ = (pairSums (coefficients n)).toFinset.card := (List.toFinset_card_of_nodup hDistinct).symm
      _ ≤ _ := Finset.card_le_card (pairSums_subset n)
    exact (not_lt_of_ge hLarge hsmall).elim
