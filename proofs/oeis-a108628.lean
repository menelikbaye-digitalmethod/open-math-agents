import OMAStatements.S_oeis_a108628
open Finset Nat

open OMA.S_oeis_a108628

theorem a108628_key (n k : ℕ) :
    choose (n + 1) (k + 1) ^ 2 * choose (n + k + 1) k
      + choose n (k + 1) ^ 2 * choose (n + k + 2) (k + 1)
    = choose n (k + 1) * choose (n + 1) (k + 1) * choose (n + k + 2) (k + 1)
      + choose n k ^ 2 * choose (n + k + 1) k := by
  have hA : choose (n + 1) (k + 1) * (k + 1) = (n + 1) * choose n k :=
    by have := add_one_mul_choose_eq n k; linarith
  have hB : choose n (k + 1) * (k + 1) = choose n k * (n - k) := choose_succ_right_eq n k
  have hC : choose (n + k + 2) (k + 1) * (k + 1) = (n + k + 2) * choose (n + k + 1) k :=
    by have := add_one_mul_choose_eq (n + k + 1) k; linarith
  apply eq_of_mul_eq_mul_right (show 0 < (k + 1) ^ 3 by positivity)
  set A := choose (n + 1) (k + 1)
  set B := choose n (k + 1)
  set C := choose (n + k + 2) (k + 1)
  set Xc := choose n k
  set Y := choose (n + k + 1) k
  calc (A ^ 2 * Y + B ^ 2 * C) * (k + 1) ^ 3
      = (A * (k + 1)) ^ 2 * Y * (k + 1) + (B * (k + 1)) ^ 2 * (C * (k + 1)) := by ring
    _ = ((n + 1) * Xc) ^ 2 * Y * (k + 1) + (Xc * (n - k)) ^ 2 * ((n + k + 2) * Y) := by
        rw [hA, hB, hC]
    _ = (Xc * (n - k)) * ((n + 1) * Xc) * ((n + k + 2) * Y) + Xc ^ 2 * Y * (k + 1) ^ 3 := by
        rcases lt_or_ge n k with h | h
        · have : Xc = 0 := choose_eq_zero_of_lt h
          rw [this]; ring
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [show k + m - k = m by omega]
          ring
    _ = (B * (k + 1)) * (A * (k + 1)) * (C * (k + 1)) + Xc ^ 2 * Y * (k + 1) ^ 3 := by
        rw [hA, hB, hC]
    _ = (B * A * C + Xc ^ 2 * Y) * (k + 1) ^ 3 := by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a108628.main := by
  intro n
  set u : ℕ → ℕ := fun j => choose n j ^ 2 * choose (n + j + 1) j with hu
  have tel : ∀ N : ℕ,
      (∑ j ∈ range N, choose (n + 1) (j + 1) ^ 2 * choose (n + j + 1) j) + u N
        = (∑ j ∈ range N,
            choose n (j + 1) * choose (n + 1) (j + 1) * choose (n + j + 2) (j + 1)) + u 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ]
      have hk := a108628_key n N
      simp only [hu] at ih ⊢
      rw [show n + (N + 1) + 1 = n + N + 2 by ring]
      linarith
  have h1 := tel (n + 1)
  have hu1 : u (n + 1) = 0 := by simp [hu]
  have hu0 : u 0 = 1 := by simp [hu]
  rw [hu1, hu0, add_zero] at h1
  unfold a
  rw [sum_range_succ' _ (n + 1)]
  rw [sum_range_succ' (fun k => choose n k * choose (n + 1) k * choose (n + k + 1) k) n]
  simp only [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, if_true, mul_zero, add_zero, Nat.choose_zero_right]
  simp only [← add_assoc] at h1 ⊢
  rw [h1, Finset.sum_range_succ]
  simp
