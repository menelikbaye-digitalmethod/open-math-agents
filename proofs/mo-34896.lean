import OMAStatements.S_mo_34896
import Mathlib

/-!
Proof for mo-34896. For a sorted tuple `y`, the sum of distances is `4 * ∑ u i * y i` with
`u i = i - (n - 1) / 2`, and the sum of squared distances is `2 * n * ∑ (y i - m) ^ 2` with `m` the
mean. Cauchy-Schwarz then gives `n * S1 ^ 2 ≤ 8 * U * S2` with `U = ∑ u i ^ 2`, with equality for
the progression `i ↦ i`. Both sums are invariant under reordering, so the bound holds for every `x`.
-/

namespace OMA.P_mo_34896

open Finset

noncomputable def sg {n : ℕ} (i j : Fin n) : ℝ := if j < i then 1 else if i < j then -1 else 0

lemma sg_anti {n : ℕ} (i j : Fin n) : sg i j = - sg j i := by
  unfold sg
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.2 h.le]
  · simp
  · simp [h, not_lt.2 h.le]

lemma sg_eq {n : ℕ} (i j : Fin n) :
    sg i j = (if j < i then (1 : ℝ) else 0) - (if i < j then (1 : ℝ) else 0) := by
  unfold sg
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.2 h.le]
  · simp
  · simp [h, not_lt.2 h.le]

lemma abs_eq_sg {n : ℕ} (y : Fin n → ℝ) (hy : Monotone y) (i j : Fin n) :
    |y i - y j| = sg i j * (y i - y j) := by
  unfold sg
  rcases lt_trichotomy i j with h | rfl | h
  · have := hy h.le
    rw [abs_of_nonpos (by linarith)]
    simp [h, not_lt.2 h.le]
  · simp
  · have := hy h.le
    rw [abs_of_nonneg (by linarith)]
    simp [h]

lemma sum_sg {n : ℕ} (i : Fin n) : ∑ j, sg i j = 2 * ((i : ℝ) - ((n : ℝ) - 1) / 2) := by
  simp only [sg_eq, sum_sub_distrib, sum_boole]
  rw [filter_gt_eq_Iio, filter_lt_eq_Ioi, Fin.card_Iio, Fin.card_Ioi]
  have hi : (i : ℕ) < n := i.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

lemma S1_mono {n : ℕ} (y : Fin n → ℝ) (hy : Monotone y) :
    ∑ i, ∑ j, |y i - y j| = 4 * ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) * y i := by
  simp only [abs_eq_sg y hy, mul_sub, sum_sub_distrib]
  have h1 : ∑ i, ∑ j, sg i j * y i = ∑ i : Fin n, 2 * ((i : ℝ) - ((n : ℝ) - 1) / 2) * y i := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, sum_sg]
  have h2 : ∑ i, ∑ j, sg i j * y j = - ∑ i : Fin n, 2 * ((i : ℝ) - ((n : ℝ) - 1) / 2) * y i := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, ← sum_sg j, ← neg_mul, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun i _ => sg_anti i j
  rw [h1, h2, sub_neg_eq_add, ← two_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma sum_u {n : ℕ} : ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) = 0 := by
  have h : ∑ i : Fin n, ∑ j : Fin n, sg i j = 0 := by
    have e : ∑ i : Fin n, ∑ j : Fin n, sg i j = - ∑ i : Fin n, ∑ j : Fin n, sg i j := by
      conv_rhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [sg_anti i j, neg_neg]
    linarith
  simp only [sum_sg, ← mul_sum] at h
  linarith

lemma S2_eq {n : ℕ} (z : Fin n → ℝ) :
    ∑ i, ∑ j, (z i - z j) ^ 2 = 2 * n * ∑ i, z i ^ 2 - 2 * (∑ i, z i) ^ 2 := by
  have e : ∀ i j, (z i - z j) ^ 2 = z i ^ 2 + z j ^ 2 - 2 * z i * z j := fun i j => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

lemma key {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (hy : Monotone y) :
    (n : ℝ) * (∑ i, ∑ j, |y i - y j|) ^ 2 ≤
      8 * (∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) ^ 2) * ∑ i, ∑ j, (y i - y j) ^ 2 := by
  set m : ℝ := (∑ i, y i) / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : ∑ i, (y i - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [m]
    field_simp
    ring
  have h2 : ∑ i, ∑ j, (y i - y j) ^ 2 = 2 * n * ∑ i, (y i - m) ^ 2 := by
    have := S2_eq (fun i => y i - m)
    simp only [hz] at this
    have e : ∑ i, ∑ j, (y i - y j) ^ 2 = ∑ i, ∑ j, ((y i - m) - (y j - m)) ^ 2 :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e, this]
    ring
  have hu : ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) * y i =
      ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) * (y i - m) := by
    have e : ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) * (y i - m) =
        ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) * y i -
          (∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2)) * m := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e, sum_u]
    ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i : Fin n => ((i : ℝ) - ((n : ℝ) - 1) / 2))
    (fun i => y i - m)
  rw [S1_mono y hy, hu, h2]
  have h16 := mul_le_mul_of_nonneg_left cs (by positivity : (0 : ℝ) ≤ 16 * n)
  calc (n : ℝ) * (4 * ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) * (y i - m)) ^ 2
      = 16 * n * (∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) * (y i - m)) ^ 2 := by ring
    _ ≤ 16 * n * ((∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) ^ 2) * ∑ i, (y i - m) ^ 2) := h16
    _ = _ := by ring

end OMA.P_mo_34896

open OMA.P_mo_34896 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_34896.main := by
  intro n hn x t h
  have hn0 : 0 < n := by omega
  set U : ℝ := ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 with hU
  have hUpos : 0 < U := by
    have h0 := single_le_sum (f := fun i : Fin n => ((i : ℝ) - ((n : ℝ) - 1) / 2) ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ (⟨0, hn0⟩ : Fin n))
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) < (((⟨0, hn0⟩ : Fin n) : ℕ) - ((n : ℝ) - 1) / 2) ^ 2 := by
      simp only [Fin.val_mk, Nat.cast_zero, zero_sub]
      have : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by linarith
      rw [neg_sq]
      positivity
    exact lt_of_lt_of_le this h0
  -- the progression `a i = i`
  have ha : Monotone (fun i : Fin n => (i : ℝ)) := fun i j hij => by
    dsimp only
    exact Nat.cast_le.2 hij
  have hS1a : ∑ i : Fin n, ∑ j : Fin n, |(i : ℝ) - (j : ℝ)| = 4 * U := by
    rw [S1_mono (fun i : Fin n => (i : ℝ)) ha, hU]
    have := @sum_u n
    have e : ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) * (i : ℝ) =
        ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 +
          ((n : ℝ) - 1) / 2 * ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e, this]
    ring
  have hS2a : ∑ i : Fin n, ∑ j : Fin n, ((i : ℝ) - (j : ℝ)) ^ 2 = 2 * n * U := by
    have := S2_eq (fun i : Fin n => ((i : ℝ) - ((n : ℝ) - 1) / 2))
    rw [sum_u] at this
    have e : ∑ i : Fin n, ∑ j : Fin n, ((i : ℝ) - (j : ℝ)) ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
        (((i : ℝ) - ((n : ℝ) - 1) / 2) - ((j : ℝ) - ((n : ℝ) - 1) / 2)) ^ 2 :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e, this, hU]
    ring
  have hS1t : ∑ i : Fin n, ∑ j : Fin n, |t * (i : ℝ) - t * (j : ℝ)| = |t| * (4 * U) := by
    rw [← hS1a, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [← mul_sub, abs_mul]
  have hS2t : ∑ i : Fin n, ∑ j : Fin n, (t * (i : ℝ) - t * (j : ℝ)) ^ 2 = t ^ 2 * (2 * n * U) := by
    rw [← hS2a, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  -- sort `x`
  have hk := key hn0 (x ∘ Tuple.sort x) (Tuple.monotone_sort x)
  have e1 : ∑ i, ∑ j, |(x ∘ Tuple.sort x) i - (x ∘ Tuple.sort x) j| = ∑ i, ∑ j, |x i - x j| :=
    Fintype.sum_equiv (Tuple.sort x) _ _ fun i =>
      Fintype.sum_equiv (Tuple.sort x) _ _ fun j => rfl
  have e2 : ∑ i, ∑ j, ((x ∘ Tuple.sort x) i - (x ∘ Tuple.sort x) j) ^ 2 =
      ∑ i, ∑ j, (x i - x j) ^ 2 :=
    Fintype.sum_equiv (Tuple.sort x) _ _ fun i =>
      Fintype.sum_equiv (Tuple.sort x) _ _ fun j => rfl
  rw [e1, e2, h, hS1t, ← hU] at hk
  rw [hS2t]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h3 : 8 * U * (t ^ 2 * (2 * n * U)) ≤ 8 * U * ∑ i, ∑ j, (x i - x j) ^ 2 := by
    have : (|t| * (4 * U)) ^ 2 = 16 * t ^ 2 * U ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [this] at hk
    calc 8 * U * (t ^ 2 * (2 * n * U)) = n * (16 * t ^ 2 * U ^ 2) := by ring
      _ ≤ _ := hk
  exact le_of_mul_le_mul_left h3 (by positivity)
