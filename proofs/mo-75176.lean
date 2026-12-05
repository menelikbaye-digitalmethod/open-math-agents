import OMAStatements.S_mo_75176

open Finset OMA.S_mo_75176

private lemma sum_choose_mul_two_pow (m : ℕ) :
    ∑ k ∈ range (m + 1), m.choose k * 2 ^ k = 3 ^ m := by
  have h := add_pow (2 : ℕ) 1 m
  norm_num at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma choose_two_mul_le (k : ℕ) : (2 * k).choose k ≤ 2 ^ k * 2 ^ k := by
  have hmem : k ∈ range (2 * k + 1) := mem_range.mpr (by omega)
  have hle : (2 * k).choose k ≤ ∑ j ∈ range (2 * k + 1), (2 * k).choose j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  rw [Nat.sum_range_choose] at hle
  calc
    (2 * k).choose k ≤ 2 ^ (2 * k) := hle
    _ = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]

theorem OMA.solution : type_of% @OMA.S_mo_75176.main := by
  intro m n _ _
  unfold hyper3F2
  calc
    ∑ k ∈ range (min m n + 1), m.choose k * n.choose k * (2 * k).choose k
        ≤ ∑ k ∈ range (min m n + 1), (m.choose k * 2 ^ k) * (n.choose k * 2 ^ k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc
            m.choose k * n.choose k * (2 * k).choose k
                ≤ m.choose k * n.choose k * (2 ^ k * 2 ^ k) :=
                  Nat.mul_le_mul_left _ (choose_two_mul_le k)
            _ = (m.choose k * 2 ^ k) * (n.choose k * 2 ^ k) := by ring
    _ ≤ (∑ k ∈ range (min m n + 1), m.choose k * 2 ^ k) *
          (∑ k ∈ range (min m n + 1), n.choose k * 2 ^ k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk => ?_
          exact Nat.mul_le_mul_left _
            (Finset.single_le_sum (f := fun j => n.choose j * 2 ^ j) (fun _ _ => Nat.zero_le _) hk)
    _ ≤ (∑ k ∈ range (m + 1), m.choose k * 2 ^ k) *
          (∑ k ∈ range (n + 1), n.choose k * 2 ^ k) := by
          refine Nat.mul_le_mul ?_ ?_
          · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = 3 ^ m * 3 ^ n := by rw [sum_choose_mul_two_pow, sum_choose_mul_two_pow]
    _ = 3 ^ (m + n) := by rw [pow_add]
