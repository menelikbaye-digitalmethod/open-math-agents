import OMAStatements.S_oeis_a337209

namespace OMA.S_oeis_a337209

open Finset

theorem C {d : ℕ} (hd : 0 < d) (n : ℕ) : ∑ p : Nat.Partition n, p.parts.count d =
    ∑ k ∈ range n, if d ∣ n - k then A000041 k else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h : d ≤ n
  · rw [← Fintype.sum_subtype_add_sum_subtype fun p : Nat.Partition n => d ∈ p.parts, add_comm, sum_eq_zero fun x _ => Multiset.count_eq_zero.2 x.2, zero_add,
      ← Fintype.sum_equiv (Nat.Partition.partitionWithPartEquiv hd h).symm (fun q => q.parts.count d + 1) _ fun q => by simp,
      sum_add_distrib, ih (n - d) (by omega), ← sum_range_add_sum_Ico _ (Nat.sub_le n d),
      sum_eq_single_of_mem (s := Ico (n - d) n) (n - d) (by simp; omega) fun k hk _ => if_neg fun h' => by
        simp at hk; have := Nat.le_of_dvd (by omega) h'; omega,
      Nat.sub_sub_self h, if_pos dvd_rfl, A000041]
    simp
    exact sum_congr rfl fun k hk => by simp at hk; simp [show n - k = n - d - k + d by omega]
  · rw [sum_eq_zero fun p _ => Multiset.count_eq_zero.2 fun h' => h (p.le_of_mem_parts h'),
      sum_eq_zero fun k hk => if_neg fun h' => h ((Nat.le_of_dvd (by simp at hk; omega) h').trans (Nat.sub_le n k))]

end OMA.S_oeis_a337209

open Finset OMA.S_oeis_a337209 in
theorem OMA.solution : type_of% @OMA.S_oeis_a337209.main := by
  intro n _
  calc (row n).sum = ∑ k ∈ range n, A000041 k * A000203 (n - k) := by
        simp [row, rowA176206, List.flatMap, List.sum_flatten, Function.comp_def]; rfl
    _ = ∑ d ∈ Icc 1 n, ∑ k ∈ range n, if d ∣ n - k then A000041 k * d else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun k hk => ?_
        rw [A000203, mul_sum, ← sum_filter]
        congr 1 with d
        simp [Nat.mem_divisors] at hk ⊢
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), (Nat.le_of_dvd (by omega) h.1).trans (by omega)⟩, h.1⟩, fun h => ⟨h.2, by omega⟩⟩
    _ = ∑ d ∈ Icc 1 n, ∑ p : Nat.Partition n, p.parts.count d * d := sum_congr rfl fun d hd => by
        rw [← sum_mul, C (mem_Icc.1 hd).1, sum_mul]; simp [ite_mul]
    _ = A066186 n := sum_comm.trans (sum_congr rfl fun p _ => (mem_finsuppAntidiag.1 p.toFinsuppAntidiag_mem_finsuppAntidiag).1.trans p.parts_sum.symm)
