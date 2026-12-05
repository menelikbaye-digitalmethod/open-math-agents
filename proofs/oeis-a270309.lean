import OMAStatements.S_oeis_a270309
-- Credit: @LordMike. Shortened from the proof by @zarnab222-dev.
import Mathlib
open Finset


/-!
# A270309: the row sums

Row `n` is `t n 1 ^ 2, ..., t n n ^ 2` followed by its mirror image, so its sum is twice the sum
of `t n k ^ 2` over `k = 1, ..., n`.

* For odd `n`, the map `k ↦ t n k` is an involution of `{1, ..., n}` (even `k` are fixed, odd
  `k` go to `n + 1 - k`), so the sum is `1^2 + ... + n^2`.
* For `n = 2 m`, the even `k = 2 j` give `j^2` and the odd `k` give `(m - (k - 1) / 2)^2`, and
  both families run through `1^2, ..., m^2`.

With `6 (1^2 + ... + N^2) = N (N + 1) (2 N + 1)` this gives both formulas.
-/

open OMA.S_oeis_a270309

theorem OMA.sq270309 (N : ℕ) :
    6 * ∑ x ∈ Icc 1 N, x ^ 2 = N * (N + 1) * (2 * N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    ring

/-- The sum of row `n` is twice the sum of the squares `t n k ^ 2`, `k = 1, ..., n`. -/
theorem OMA.row270309 (n : ℕ) : rowSum n = 2 * ∑ x ∈ Icc 1 n, t n x ^ 2 := by
  unfold rowSum
  rw [← sum_filter_add_sum_filter_not (Icc 1 (2 * n)) (fun k => k ≤ n)]
  have hA : ∑ x ∈ (Icc 1 (2 * n)).filter (fun k => k ≤ n), T n x =
      ∑ x ∈ Icc 1 n, t n x ^ 2 := by
    apply sum_nbij' (fun k => k) (fun k => k)
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      omega
    · intro k _
      rfl
    · intro k _
      rfl
    · intro k hk
      have h := (mem_filter.mp hk).2
      simp only [T, if_pos h]
  have hB : ∑ x ∈ (Icc 1 (2 * n)).filter (fun k => ¬ k ≤ n), T n x =
      ∑ x ∈ Icc 1 n, t n x ^ 2 := by
    apply sum_nbij' (fun k => 2 * n + 1 - k) (fun k => 2 * n + 1 - k)
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk
      omega
    · intro k hk
      simp only [mem_Icc] at hk
      omega
    · intro k hk
      have h := (mem_filter.mp hk).2
      simp only [T, if_neg h]
  rw [hA, hB]
  ring

/-- For odd `n`, `k ↦ t n k` is an involution of `{1, ..., n}`. -/
theorem OMA.odd270309 (n : ℕ) (hn : n % 2 = 1) :
    ∑ x ∈ Icc 1 n, t n x ^ 2 = ∑ x ∈ Icc 1 n, x ^ 2 := by
  apply sum_nbij' (fun k => t n k) (fun k => t n k)
  · intro k hk
    simp only [mem_Icc] at hk ⊢
    simp only [t]
    split_ifs <;> omega
  · intro k hk
    simp only [mem_Icc] at hk ⊢
    simp only [t]
    split_ifs <;> omega
  · intro k hk
    simp only [mem_Icc] at hk
    simp only [t]
    split_ifs <;> omega
  · intro k hk
    simp only [mem_Icc] at hk
    simp only [t]
    split_ifs <;> omega
  · intro k _
    rfl

/-- For `n = 2 m`, the even and the odd `k` each give `1^2, ..., m^2`. -/
theorem OMA.even270309 (m : ℕ) :
    ∑ x ∈ Icc 1 (2 * m), t (2 * m) x ^ 2 = 2 * ∑ x ∈ Icc 1 m, x ^ 2 := by
  have h1 : (2 * m) % 2 = 0 := by omega
  rw [← sum_filter_add_sum_filter_not (Icc 1 (2 * m)) (fun k => k % 2 = 0)]
  have hA : ∑ x ∈ (Icc 1 (2 * m)).filter (fun k => k % 2 = 0), t (2 * m) x ^ 2 =
      ∑ x ∈ Icc 1 m, x ^ 2 := by
    apply sum_nbij' (fun k => k / 2) (fun x => 2 * x)
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      omega
    · intro x hx
      simp only [mem_filter, mem_Icc] at hx ⊢
      omega
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk
      omega
    · intro x hx
      omega
    · intro k hk
      have h2 := (mem_filter.mp hk).2
      simp only [t, if_pos h1, if_pos h2]
  have hB : ∑ x ∈ (Icc 1 (2 * m)).filter (fun k => ¬ k % 2 = 0), t (2 * m) x ^ 2 =
      ∑ x ∈ Icc 1 m, x ^ 2 := by
    apply sum_nbij' (fun k => m - (k - 1) / 2) (fun x => 2 * (m - x) + 1)
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      omega
    · intro x hx
      simp only [mem_filter, mem_Icc] at hx ⊢
      omega
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk
      omega
    · intro x hx
      simp only [mem_Icc] at hx
      omega
    · intro k hk
      have h2 := (mem_filter.mp hk).2
      simp only [t, if_pos h1, if_neg h2]
      rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
  rw [hA, hB]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a270309.main := by
  refine ⟨?_, ?_⟩
  · intro m _
    rw [OMA.row270309, OMA.even270309]
    have hs := OMA.sq270309 m
    unfold A002492
    symm
    apply Nat.div_eq_of_eq_mul_left (by norm_num : 0 < 3)
    have e : 2 * m * (m + 1) * (2 * m + 1) = 2 * (m * (m + 1) * (2 * m + 1)) := by ring
    rw [e, ← hs]
    ring
  · intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have e1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have e2 : 4 * (j + 1) - 1 = 4 * j + 3 := by omega
    rw [e1, OMA.row270309, OMA.odd270309 _ (by omega)]
    have hs := OMA.sq270309 (2 * j + 1)
    unfold A100157
    rw [e1, e2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    symm
    apply Nat.div_eq_of_eq_mul_left (by norm_num : 0 < 3)
    have e : (2 * j + 1) * (2 * j + 1 + 1) * (2 * (2 * j + 1) + 1) =
        2 * ((j + 1) * (2 * j + 1) * (4 * j + 3)) := by ring
    rw [e] at hs
    linarith
