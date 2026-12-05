import OMAStatements.S_arxiv_2602_22104
import Mathlib

-- Lemma 5.7 of arXiv:2602.22104. For d = 1, 2 the condition gives 1/S_(n-1) - 1/S_n ≥ C/n once
-- the partial sums S_n are positive, and the harmonic series diverges. For d ≥ 3 take
-- δ_n = a / n^(d-1) with a = 1 / (C (Z+1)^2), Z the sum of the convergent series of 1/n^(d-1).

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_22104.main := by
  intro C d hC hd
  constructor
  · rintro ⟨δ, h, m, hm, hne⟩
    by_contra hd3
    have hd2 : d = 1 ∨ d = 2 := by omega
    set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, δ k with hS
    have hSs : ∀ n, S (n + 1) = S n + δ (n + 1) := fun n =>
      Finset.sum_Icc_succ_top (by omega) _
    have hnn : ∀ n, 1 ≤ n → 0 ≤ δ n := fun n hn => le_trans (by positivity) (h n hn)
    have hm0 : 0 < δ m := lt_of_le_of_ne (hnn m hm) (Ne.symm hne)
    have hSm : 0 < S m := by
      apply Finset.sum_pos'
      · intro k hk
        exact hnn k (Finset.mem_Icc.mp hk).1
      · exact ⟨m, Finset.mem_Icc.mpr ⟨hm, le_refl m⟩, hm0⟩
    have hSpos : ∀ N, 0 < S (m + N) := by
      intro N
      induction N with
      | zero => simpa using hSm
      | succ N ih =>
        rw [← add_assoc, hSs]
        have := hnn (m + N + 1) (by omega)
        linarith
    set H : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) with hH
    have key : ∀ N, 1 / S (m + N) + C * (H (m + N) - H m) ≤ 1 / S m := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have hx := hSpos N
        have he := hnn (m + N + 1) (by omega)
        have hy : 0 < S (m + N) + δ (m + N + 1) := by linarith
        have hcond := h (m + N + 1) (by omega)
        have hSs2 : ∑ k ∈ Finset.Icc 1 (m + N + 1), δ k = S (m + N) + δ (m + N + 1) :=
          hSs (m + N)
        rw [hSs2] at hcond
        have hn1 : (0 : ℝ) < ((m + N : ℕ) : ℝ) + 1 := by positivity
        have hp : 1 / (((m + N : ℕ) : ℝ) + 1) ≤ (((m + N + 1 : ℕ) : ℝ)) ^ (1 - (d : ℤ)) := by
          rcases hd2 with rfl | rfl
          · have h0 : (1 : ℤ) - ((1 : ℕ) : ℤ) = 0 := by norm_num
            rw [h0, zpow_zero, div_le_one hn1]
            linarith
          · have h0 : (1 : ℤ) - ((2 : ℕ) : ℤ) = -1 := by norm_num
            rw [h0, zpow_neg_one]
            push_cast
            rw [one_div]
        have hstep : C / (((m + N : ℕ) : ℝ) + 1) ≤
            1 / S (m + N) - 1 / (S (m + N) + δ (m + N + 1)) := by
          have e1 : 1 / S (m + N) - 1 / (S (m + N) + δ (m + N + 1)) =
              δ (m + N + 1) / (S (m + N) * (S (m + N) + δ (m + N + 1))) := by
            field_simp
            ring
          rw [e1, le_div_iff₀ (mul_pos hx hy)]
          have h1 : C / (((m + N : ℕ) : ℝ) + 1) ≤ C * (((m + N + 1 : ℕ) : ℝ)) ^ (1 - (d : ℤ)) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left hp hC.le
          have h2 : S (m + N) * (S (m + N) + δ (m + N + 1)) ≤ (S (m + N) + δ (m + N + 1)) ^ 2 := by
            nlinarith
          have h3 : 0 ≤ C / (((m + N : ℕ) : ℝ) + 1) := by positivity
          calc C / (((m + N : ℕ) : ℝ) + 1) * (S (m + N) * (S (m + N) + δ (m + N + 1)))
              ≤ C / (((m + N : ℕ) : ℝ) + 1) * (S (m + N) + δ (m + N + 1)) ^ 2 :=
                mul_le_mul_of_nonneg_left h2 h3
            _ ≤ C * (((m + N + 1 : ℕ) : ℝ)) ^ (1 - (d : ℤ)) * (S (m + N) + δ (m + N + 1)) ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ ≤ δ (m + N + 1) := hcond
        have hHs : H (m + (N + 1)) = H (m + N) + 1 / (((m + N : ℕ) : ℝ) + 1) := by
          simp only [hH]
          rw [← add_assoc, Finset.sum_range_succ]
        rw [hHs, ← add_assoc m N 1, hSs]
        have h4 : C * (1 / (((m + N : ℕ) : ℝ) + 1)) = C / (((m + N : ℕ) : ℝ) + 1) := by ring
        linarith
    have hT := Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨N, hN1, hN2⟩ := ((hT.eventually_gt_atTop (H m + (1 / S m) / C)).and
      (Filter.eventually_ge_atTop m)).exists
    have hk := key (N - m)
    rw [Nat.add_sub_cancel' hN2] at hk
    have h1 : (1 / S m) / C < H N - H m := by
      have h5 : H m + (1 / S m) / C < H N := hN1
      linarith
    rw [div_lt_iff₀ hC] at h1
    have h2 : 0 < 1 / S N := by
      have h6 := hSpos (N - m)
      rw [Nat.add_sub_cancel' hN2] at h6
      positivity
    linarith
  · intro hd3
    have hsum : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (d - 1)) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    set Z : ℝ := ∑' k : ℕ, 1 / (k : ℝ) ^ (d - 1) with hZ
    have hZ0 : 0 ≤ Z := tsum_nonneg (fun k => by positivity)
    set a : ℝ := 1 / (C * (Z + 1) ^ 2) with ha
    have ha0 : 0 < a := by positivity
    refine ⟨fun n => a * (1 / (n : ℝ) ^ (d - 1)), ?_, 1, le_refl 1, ?_⟩
    · intro n hn
      have hpow : (n : ℝ) ^ (1 - (d : ℤ)) = 1 / (n : ℝ) ^ (d - 1) := by
        have h0 : (1 : ℤ) - (d : ℤ) = -((d - 1 : ℕ) : ℤ) := by omega
        rw [h0, zpow_neg, zpow_natCast, one_div]
      rw [hpow, ← Finset.mul_sum]
      set T : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ (d - 1) with hT
      have hT0 : 0 ≤ T := Finset.sum_nonneg (fun k _ => by positivity)
      have hTZ : T ≤ Z := hsum.sum_le_tsum _ (fun k _ => by positivity)
      have hq : 0 ≤ 1 / (n : ℝ) ^ (d - 1) := by positivity
      have hCa : C * a * T ^ 2 ≤ 1 := by
        have h0 : C * a * T ^ 2 = T ^ 2 / (Z + 1) ^ 2 := by
          rw [ha]
          field_simp
        rw [h0, div_le_one (by positivity)]
        nlinarith
      calc C * (1 / (n : ℝ) ^ (d - 1)) * (a * T) ^ 2
          = (C * a * T ^ 2) * (a * (1 / (n : ℝ) ^ (d - 1))) := by ring
        _ ≤ 1 * (a * (1 / (n : ℝ) ^ (d - 1))) :=
            mul_le_mul_of_nonneg_right hCa (by positivity)
        _ = a * (1 / (n : ℝ) ^ (d - 1)) := one_mul _
    · simp only [Nat.cast_one, one_pow, div_one, mul_one]
      exact ha0.ne'
