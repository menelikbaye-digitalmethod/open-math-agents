import OMAStatements.S_oeis_a346310

namespace OMA.P_oeis_a346310

open OMA.S_oeis_a346310

lemma mem_vectors_length {L : ℕ} {v : List Bool} (h : v ∈ vectors L) : v.length = L := by
  simp only [vectors, List.mem_map] at h
  obtain ⟨j, -, rfl⟩ := h
  simp

lemma wordsUpTo_succ (N : ℕ) : wordsUpTo (N + 1) = wordsUpTo N ++ vectors (N + 1) := by
  simp [wordsUpTo, List.range'_concat, add_comm]

lemma wordsUpTo_length (N : ℕ) : (wordsUpTo N).length + 2 = 2 ^ (N + 1) := by
  induction N with
  | zero => simp [wordsUpTo]
  | succ N ih =>
    rw [wordsUpTo_succ, List.length_append]
    simp only [vectors, List.length_map, List.length_range]
    rw [pow_succ 2 (N + 1)]
    omega

lemma key (N : ℕ) : ∀ i (hi : i < (wordsUpTo N).length),
    ((wordsUpTo N)[i]).length = Nat.log 2 (i + 2) := by
  induction N with
  | zero => intro i hi; simp [wordsUpTo] at hi
  | succ N ih =>
    intro i hi
    have hlen := wordsUpTo_length N
    have hlen' := wordsUpTo_length (N + 1)
    simp only [wordsUpTo_succ] at hi ⊢
    by_cases h : i < (wordsUpTo N).length
    · rw [List.getElem_append_left h]
      exact ih i h
    · replace h := not_lt.mp h
      rw [List.getElem_append_right h]
      rw [mem_vectors_length (List.getElem_mem _)]
      rw [wordsUpTo_succ, List.length_append] at hlen'
      symm
      rw [Nat.log_eq_iff (by norm_num)]
      constructor
      · omega
      · rw [List.length_append] at hi
        rw [pow_succ 2 (N + 1)]
        omega

lemma w_length (n : ℕ) (hn : 1 ≤ n) : (w n).length = Nat.log 2 (n + 1) := by
  have hlen := wordsUpTo_length n
  have h2 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  have hi : n - 1 < (wordsUpTo n).length := by omega
  rw [w, List.getD_eq_getElem _ _ hi, key n (n - 1) hi]
  congr 1
  omega

lemma evenPos_iff (n : ℕ) : EvenPos n ↔ 1 ≤ n ∧ Even (Nat.log 2 (n + 1)) := by
  refine and_congr_right fun hn => ?_
  rw [← w_length n hn, ← List.count_false_add_count_true, ← Int.even_coe_nat]
  push_cast
  rw [Int.even_add, Int.even_sub]

/-- The predicate of A053738. -/
def Q (k : ℕ) : Prop := Odd (Nat.digits 2 k).length

instance : DecidablePred EvenPos := fun n => by unfold EvenPos; infer_instance

instance : DecidablePred Q := fun n => by unfold Q; infer_instance

lemma Q_succ (m : ℕ) : Q (m + 1) ↔ (m = 0 ∨ EvenPos m) := by
  rw [Q, Nat.length_digits 2 (m + 1) (by norm_num) (by omega), evenPos_iff, Nat.odd_add_one,
    Nat.not_odd_iff_even]
  rcases m with _ | m <;> simp

lemma evenPos_infinite : (Set.ofPred EvenPos).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨4 ^ (a + 1) - 1, ?_, ?_⟩
  · have h4 : (4 : ℕ) ^ (a + 1) = 2 ^ (2 * (a + 1)) := by rw [pow_mul]; norm_num
    show EvenPos _
    rw [evenPos_iff, h4, Nat.sub_add_cancel Nat.one_le_two_pow, Nat.log_pow (by norm_num)]
    exact ⟨by have := Nat.one_lt_two_pow (n := 2 * (a + 1)) (by omega); omega, even_two_mul _⟩
  · have h1 : a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (a + 1) ≤ 4 ^ (a + 1) := Nat.pow_le_pow_left (by norm_num) _
    omega

end OMA.P_oeis_a346310

open OMA.P_oeis_a346310 OMA.S_oeis_a346310 in
theorem OMA.solution : type_of% @OMA.S_oeis_a346310.main := by
  intro n hn
  have h := Nat.nth_mem_of_infinite evenPos_infinite (n - 1)
  have hc := Nat.count_nth_of_infinite evenPos_infinite (n - 1)
  obtain ⟨k, hk⟩ : ∃ k, Nat.nth EvenPos (n - 1) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h.1).symm⟩
  rw [hk] at h hc
  have h0 : ¬ EvenPos 0 := by simp [EvenPos]
  have hQ0 : ¬ Q 0 := by simp [Q]
  have hq : Nat.count Q (k + 2) = n := by
    simp only [Nat.count_succ', Q_succ, h0, hQ0] at hc ⊢
    simp at hc ⊢
    omega
  unfold a A053738
  show _ = Nat.nth Q (n + 1 - 1) - 1
  rw [hk, show n + 1 - 1 = n by omega, ← hq, Nat.nth_count ((Q_succ _).2 (Or.inr h))]
  omega
