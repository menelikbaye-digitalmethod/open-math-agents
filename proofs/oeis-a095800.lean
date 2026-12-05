import OMAStatements.S_oeis_a095800
import Mathlib

/-! Proof. The numerator `k ((2n+1)(-1)^(n+k) + 2k - 1)` is always divisible by `4`:
if `n + k = 2j` it equals `4kj`, and if `n + 1 = k + 2j` it equals `-4kj`; so `T n k = k j`.
Hence `T (n+2) k = T n k + k` for `1 ≤ k ≤ n`, while `T (n+2) (n+1) = n + 1` and
`T (n+2) (n+2) = (n+2)^2`, giving `rowSum (n+2) = rowSum n + n(n+1)/2 + (n+1) + (n+2)^2`.
The right-hand side satisfies the same recurrence, since
`(n+2)(n+4)(2n+5) = n(n+2)(2n+1) + 4(n+2)(3n+5)` with `(n+2)(3n+5)` even. -/

namespace OMA.P_a095800
open OMA.S_oeis_a095800

lemma T_even (n k j : ℕ) (h : n + k = 2 * j) : T n k = k * j := by
  have hs : (-1 : ℤ) ^ (n + k) = 1 := by rw [h, pow_mul]; norm_num
  have hj : (n : ℤ) + k = 2 * j := by exact_mod_cast h
  unfold T
  rw [hs, show (k : ℤ) * ((2 * n + 1) * 1 + 2 * k - 1) = 4 * (k * j) by
    linear_combination (2 * (k : ℤ)) * hj, Int.mul_ediv_cancel_left _ (by norm_num)]
  exact abs_of_nonneg (by positivity)

lemma T_odd (n k j : ℕ) (h : n + 1 = k + 2 * j) : T n k = k * j := by
  have hodd : Odd (n + k) := ⟨k + j - 1, by omega⟩
  have hs : (-1 : ℤ) ^ (n + k) = -1 := hodd.neg_one_pow
  have hj : (n : ℤ) + 1 = k + 2 * j := by exact_mod_cast h
  unfold T
  rw [hs, show (k : ℤ) * ((2 * n + 1) * (-1) + 2 * k - 1) = 4 * (-(k * j)) by
    linear_combination (-2 * (k : ℤ)) * hj, Int.mul_ediv_cancel_left _ (by norm_num), abs_neg]
  exact abs_of_nonneg (by positivity)

lemma T_step (n k : ℕ) (hk : k ≤ n) : T (n + 2) k = T n k + k := by
  rcases Nat.even_or_odd (n + k) with ⟨j, hj⟩ | ⟨i, hi⟩
  · rw [T_even (n + 2) k (j + 1) (by omega), T_even n k j (by omega)]
    push_cast; ring
  · rw [T_odd (n + 2) k (i + 1 - k + 1) (by omega), T_odd n k (i + 1 - k) (by omega)]
    push_cast; ring

lemma gauss (n : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast; ring

lemma rowSum_step (n : ℕ) :
    rowSum (n + 2) = rowSum n + ∑ k ∈ Finset.Icc 1 n, (k : ℤ) + (n + 1) + (n + 2) ^ 2 := by
  unfold rowSum
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  have h1 : ∑ k ∈ Finset.Icc 1 n, T (n + 2) k = ∑ k ∈ Finset.Icc 1 n, (T n k + k) :=
    Finset.sum_congr rfl fun k hk => T_step n k (Finset.mem_Icc.mp hk).2
  rw [h1, Finset.sum_add_distrib, T_odd (n + 2) (n + 1) 1 (by omega),
    T_even (n + 2) (n + 2) (n + 2) (by omega)]
  push_cast; ring

lemma A_step (n : ℕ) : (A002717 (n + 2) : ℤ) = A002717 n + (n + 2) * (3 * n + 5) / 2 := by
  obtain ⟨q, hq⟩ : ∃ q, (n + 2) * (3 * n + 5) = 2 * q := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + 1) * (6 * m + 5), by ring⟩
    · exact ⟨(2 * m + 3) * (3 * m + 4), by ring⟩
  have hid : (n + 2) * (n + 2 + 2) * (2 * (n + 2) + 1) = n * (n + 2) * (2 * n + 1) + q * 8 := by
    have : (n + 2) * (n + 2 + 2) * (2 * (n + 2) + 1) =
        n * (n + 2) * (2 * n + 1) + 4 * ((n + 2) * (3 * n + 5)) := by ring
    rw [this, hq]; ring
  have hq' : ((n + 2) * (3 * n + 5) : ℤ) / 2 = q := by
    have : ((n + 2) * (3 * n + 5) : ℤ) = 2 * q := by exact_mod_cast hq
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  unfold A002717
  rw [hid, Nat.add_mul_div_right _ _ (by norm_num), hq']
  push_cast; ring

theorem result : type_of% @OMA.S_oeis_a095800.main := by
  have key : ∀ m : ℕ, rowSum (m + 1) = A002717 (m + 1) ∧ rowSum (m + 2) = A002717 (m + 2) := by
    intro m
    induction m with
    | zero => exact ⟨by decide, by decide⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + 1 + 2 = (m + 1) + 2 by ring, rowSum_step, A_step, ih.1]
      have hg := gauss (m + 1)
      push_cast at hg ⊢
      have hdiv : ((m + 1 + 2 : ℤ) * (3 * (m + 1) + 5)) / 2 =
          ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℤ) + (m + 1 + 1) + (m + 1 + 2) ^ 2 := by
        rw [Int.ediv_eq_iff_eq_mul_left (by norm_num)]
        · linarith
        · exact ⟨∑ k ∈ Finset.Icc 1 (m + 1), (k : ℤ) + (m + 1 + 1) + (m + 1 + 2) ^ 2,
            by linarith⟩
      rw [hdiv]; ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (key m).1

end OMA.P_a095800

theorem OMA.solution : type_of% @OMA.S_oeis_a095800.main := OMA.P_a095800.result
