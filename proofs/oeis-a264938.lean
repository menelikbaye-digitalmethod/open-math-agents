import OMAStatements.S_oeis_a264938
import Mathlib

open Filter Topology OMA.S_oeis_a264938

private noncomputable def S (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, 1 / (i : ℝ) ^ 2
private noncomputable def G (x : ℝ) : ℝ := 1 / x - 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3)
private noncomputable def g (x : ℝ) : ℝ := G x - 1 / (30 * x ^ 5)

private lemma G_step {x : ℝ} (hx : 0 < x) : 1 / (x + 1) ^ 2 ≤ G x - G (x + 1) := by
  have : G x - G (x + 1) - 1 / (x + 1) ^ 2 = 1 / (6 * x ^ 3 * (x + 1) ^ 3) := by unfold G; field_simp; ring
  linarith [show (0 : ℝ) < 1 / (6 * x ^ 3 * (x + 1) ^ 3) by positivity]

private lemma g_step {x : ℝ} (hx : 0 < x) : g x - g (x + 1) ≤ 1 / (x + 1) ^ 2 := by
  have : 1 / (x + 1) ^ 2 - (g x - g (x + 1)) = (5 * x ^ 2 + 5 * x + 1) / (30 * x ^ 5 * (x + 1) ^ 5) := by unfold g G; field_simp; ring
  linarith [show (0 : ℝ) < (5 * x ^ 2 + 5 * x + 1) / (30 * x ^ 5 * (x + 1) ^ 5) by positivity]

private lemma tail_bounds {n : ℕ} (hn : 1 ≤ n) :
    g n ≤ Real.pi ^ 2 / 6 - S (n + 1) ∧ Real.pi ^ 2 / 6 - S (n + 1) ≤ G n := by
  have hS : Tendsto S atTop (𝓝 (Real.pi ^ 2 / 6)) := hasSum_zeta_two.tendsto_sum_nat
  have hS_succ (N : ℕ) : S (N + 1) = S N + 1 / (N : ℝ) ^ 2 := Finset.sum_range_succ _ N
  have hup (m : ℕ) : S (m + (n + 1)) - S (n + 1) ≤ G n - G ((m + n : ℕ) : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := G_step (by exact_mod_cast (by omega : 0 < m + n) : (0 : ℝ) < ((m + n : ℕ) : ℝ))
      rw [show m + 1 + (n + 1) = (m + (n + 1)) + 1 by ring, hS_succ,
          show ((m + 1 + n : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 by push_cast; ring,
          show ((m + (n + 1) : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 by push_cast; ring]
      linarith
  have hlo (m : ℕ) : g n - g ((m + n : ℕ) : ℝ) ≤ S (m + (n + 1)) - S (n + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := g_step (by exact_mod_cast (by omega : 0 < m + n) : (0 : ℝ) < ((m + n : ℕ) : ℝ))
      rw [show m + 1 + (n + 1) = (m + (n + 1)) + 1 by ring, hS_succ,
          show ((m + 1 + n : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 by push_cast; ring,
          show ((m + (n + 1) : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 by push_cast; ring]
      linarith
  have ht := ((tendsto_add_atTop_iff_nat (n + 1)).2 hS).sub_const (S (n + 1))
  refine ⟨?_, le_of_tendsto' ht fun m => ?_⟩
  · have h0 : Tendsto (fun m : ℕ => 1 / ((m + n : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat n).2 tendsto_one_div_atTop_nhds_zero_nat
    have ht' := ht.add h0; rw [add_zero] at ht'
    refine ge_of_tendsto' ht' fun m => ?_
    have hx : (1 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + n)
    have hgle : g ((m + n : ℕ) : ℝ) ≤ 1 / ((m + n : ℕ) : ℝ) := by
      have hx0 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by linarith
      have : 1 / ((m + n : ℕ) : ℝ) - g ((m + n : ℕ) : ℝ) = (15 * ((m + n : ℕ) : ℝ) ^ 3 - 5 * ((m + n : ℕ) : ℝ) ^ 2 + 1) / (30 * ((m + n : ℕ) : ℝ) ^ 5) := by unfold g G; field_simp; ring
      have : 0 ≤ (15 * ((m + n : ℕ) : ℝ) ^ 3 - 5 * ((m + n : ℕ) : ℝ) ^ 2 + 1) / (30 * ((m + n : ℕ) : ℝ) ^ 5) :=
        div_nonneg (by nlinarith [mul_nonneg (sq_nonneg ((m + n : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ ((m + n : ℕ) : ℝ) - 1)]) (by positivity)
      linarith
    linarith [hlo m]
  · have hx : (1 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + n)
    have hG0 : 0 ≤ G ((m + n : ℕ) : ℝ) := by
      have hx0 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by linarith
      rw [show G ((m + n : ℕ) : ℝ) = (6 * ((m + n : ℕ) : ℝ) * (((m + n : ℕ) : ℝ) - 1) + 3 * ((m + n : ℕ) : ℝ) + 1) / (6 * ((m + n : ℕ) : ℝ) ^ 3) by unfold G; field_simp; ring]
      exact div_nonneg (by nlinarith) (by positivity)
    linarith [hup m]

theorem OMA.solution : type_of% @OMA.S_oeis_a264938.main := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with h | hn2
  · obtain rfl : n = 1 := by omega
    unfold A248121 a
    have hp1 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hp2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
    simp only [one_ne_zero, if_false, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    have hD : 0 < 1 / (1 : ℝ) - Real.pi ^ 2 / 6 + 1 / (1 : ℝ) ^ 2 := by norm_num; linarith
    rw [Int.floor_eq_iff, le_div_iff₀ hD, div_lt_iff₀ hD]; constructor <;> (norm_num; linarith)
  · unfold A248121 a
    have hSeq : ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2 = S (n + 1) := by
      unfold S; rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]; simp; rfl
    rw [if_neg (by omega), hSeq]
    set q : ℤ := (-(n : ℤ)) / 3
    have hq1 : 3 * (q : ℝ) ≤ -(n : ℝ) := by exact_mod_cast (by omega : 3 * q ≤ -(n : ℤ))
    have hq2 : -(n : ℝ) - 2 ≤ 3 * (q : ℝ) := by exact_mod_cast (by omega : -(n : ℤ) - 2 ≤ 3 * q)
    set x : ℝ := (n : ℝ) with hxdef
    have hx : (2 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hn2
    have hx0 : 0 < x := by linarith
    obtain ⟨hL, hU⟩ := tail_bounds (show 1 ≤ n by omega)
    rw [← hxdef] at hL hU
    set D : ℝ := 1 / x - Real.pi ^ 2 / 6 + S (n + 1) with hD
    have hDlo : (3 * x - 1) / (6 * x ^ 3) ≤ D := by
      have : 1 / x - G x = (3 * x - 1) / (6 * x ^ 3) := by unfold G; field_simp; ring
      linarith
    have hDhi : D ≤ (15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5) := by
      have : 1 / x - g x = (15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5) := by unfold g G; field_simp; ring
      linarith
    have hDpos : 0 < D := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hDlo
    have hF : (((-(n : ℤ)) * (2 * (-(n : ℤ)) - 1) + q : ℤ) : ℝ) = x * (2 * x + 1) + q := by push_cast; ring
    rw [Int.floor_eq_iff, hF, le_div_iff₀ hDpos, div_lt_iff₀ hDpos]
    constructor
    · have hhi : (2 * x ^ 2 + 2 * x / 3) * ((15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one (by positivity)]; nlinarith [mul_pos hx0 hx0, mul_pos (mul_pos hx0 hx0) hx0]
      exact (mul_le_mul_of_nonneg_left hDhi (by nlinarith)).trans
        ((mul_le_mul_of_nonneg_right (by nlinarith) (hDpos.le.trans hDhi)).trans hhi)
    · have hlo : 1 < (2 * x ^ 2 + 2 * x / 3 + 1 / 3) * ((3 * x - 1) / (6 * x ^ 3)) := by
        rw [← mul_div_assoc, one_lt_div (by positivity)]; nlinarith
      exact hlo.trans_le ((mul_le_mul_of_nonneg_left hDlo (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) hDpos.le))
