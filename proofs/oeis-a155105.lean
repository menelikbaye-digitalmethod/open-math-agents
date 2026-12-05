import OMAStatements.S_oeis_a155105

namespace OMA.P_oeis_a155105

open OMA.S_oeis_a155105

def P (j : ℕ) : ℤ := ∏ k ∈ Finset.Icc 1 j, (1 + 3 * 2 ^ (k - 1))

lemma P_pos (j : ℕ) : 0 < P j := Finset.prod_pos fun i _ => by positivity

lemma B_three_of_not (n : ℕ) (h : ¬ (2 ∣ n ∧ 6 ≤ n)) : B n 3 = if n = 3 then 1 else 0 := by
  rw [B, Finset.sum_eq_zero, sub_zero]
  intro k _
  have := k.isLt
  simp only [T]
  split_ifs <;> simp_all <;> omega

lemma B_three_double (m : ℕ) (hm : 3 ≤ m) : B (2 * m) 3 = ((m : ℤ) + 1) * B m 3 := by
  rw [B, Finset.sum_eq_single (⟨m, by omega⟩ : Fin (2 * m)), if_neg (by omega)]
  · simp [T, hm]; rw [if_neg (by omega)]; ring
  · intro k _ hk
    have := k.isLt
    have : (k : ℕ) ≠ m := fun h => hk (Fin.ext h)
    simp only [T]
    split_ifs <;> simp_all <;> omega
  · simp

lemma B_three_pow (j : ℕ) : B (3 * 2 ^ j) 3 = P j := by
  induction j with
  | zero => simp [B_three_of_not, P]
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, mul_comm, B_three_double _ (by have := Nat.one_le_two_pow (n := j); omega),
      ih, P, P, Finset.prod_Icc_succ_top (by omega)]
    push_cast
    ring

lemma pos_iff (r : ℕ) : 0 < B r 3 ↔ r ∈ Set.range (fun j : ℕ => 3 * 2 ^ j) := by
  refine ⟨fun hr => ?_, by rintro ⟨j, rfl⟩; rw [B_three_pow]; exact P_pos j⟩
  induction r using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hc : 2 ∣ n ∧ 6 ≤ n
    · obtain ⟨⟨m, rfl⟩, h6⟩ := hc
      rw [B_three_double m (by omega)] at hr
      obtain ⟨j, hj⟩ := ih m (by omega) (pos_of_mul_pos_right hr (by positivity))
      exact ⟨j + 1, by simp only at hj ⊢; rw [pow_succ]; omega⟩
    · rw [B_three_of_not n hc] at hr
      split_ifs at hr with h3
      · exact ⟨0, h3.symm⟩
      · omega

lemma nth_eq (n : ℕ) : Nat.nth (fun r => 0 < B r 3) n = 3 * 2 ^ n := by
  have hf : StrictMono (fun j : ℕ => 3 * 2 ^ j) := fun x y h => by
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) h; simp only; omega
  rw [← Nat.nth_comp_of_strictMono hf (fun k hk => (pos_iff k).1 hk) fun hfi => absurd hfi (by
    rw [show Set.ofPred (fun r => 0 < B r 3) = Set.range _ from Set.ext pos_iff]
    exact Set.infinite_range_of_injective hf.injective)]
  simp [B_three_pow, P_pos]

end OMA.P_oeis_a155105

theorem OMA.solution : type_of% @OMA.S_oeis_a155105.main := by
  open OMA.S_oeis_a155105 OMA.P_oeis_a155105 in
  have a_eq (n : ℕ) : a n = P (n - 1) := by rw [a, nth_eq, B_three_pow]
  refine ⟨⟨by simp [a_eq, P], fun n hn => ?_⟩, fun n _ => a_eq n⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [a_eq, P, Finset.prod_Icc_succ_top]
