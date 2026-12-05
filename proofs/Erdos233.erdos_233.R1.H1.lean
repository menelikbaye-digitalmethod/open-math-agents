import OMAReductions.R_Erdos233_erdos_233_R1

/-! Summing the dyadic block bounds `C 2^k k^2` over `k ≤ log₂ N` gives `O(N (log N)^2)`. -/

namespace E233H1

open Filter Asymptotics

theorem aggregate (g : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hb : ∀ k : ℕ, 1 ≤ k → ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g n : ℕ) : ℝ) ≤
      C * (2 ^ k : ℝ) * (k : ℝ) ^ 2) :
    (fun N : ℕ => ((∑ n ∈ Finset.range N, g n : ℕ) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  set S : ℕ → ℕ := fun N => ∑ n ∈ Finset.range N, g n with hS
  set B : ℕ → ℕ := fun k => ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g n with hB
  have hstep : ∀ K, S (2 ^ (K + 2)) = S (2 ^ (K + 1)) + B (K + 1) := by
    intro K
    simp only [hS, hB]
    rw [Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (by omega))]
  -- real bound on the dyadic prefix
  have hpref : ∀ K : ℕ, (S (2 ^ (K + 1)) : ℝ) ≤ S 2 + C * (K : ℝ) ^ 2 * 2 ^ (K + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [hstep K]
      have h1 : (B (K + 1) : ℝ) ≤ C * (2 ^ (K + 1) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 :=
        hb (K + 1) (by omega)
      push_cast at h1 ih ⊢
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have h2 : (0 : ℝ) < 2 ^ (K + 1) := by positivity
      have e : (2 : ℝ) ^ (K + 1 + 1) = 2 * 2 ^ (K + 1) := by ring
      rw [e]
      nlinarith [mul_nonneg hC.le (mul_nonneg (sq_nonneg (K : ℝ)) h2.le),
        mul_nonneg hC.le (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * K + 1) h2.le)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound ((S 2 : ℝ) + 2 * C / Real.log 2 ^ 2) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  set K := Nat.log 2 N with hKdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlt : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hmono : S N ≤ S (2 ^ (K + 1)) := by
    simp only [hS]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hlt.le)
  have hpowR : (2 : ℝ) ^ K ≤ N := by exact_mod_cast hpow
  have hlogN : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hKlog : (K : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowR
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hKsq : (K : ℝ) ^ 2 ≤ Real.log N ^ 2 / Real.log 2 ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul hKlog hKlog (by positivity) (by linarith)
    nlinarith
  have hbound : (S N : ℝ) ≤ S 2 + 2 * C * (K : ℝ) ^ 2 * N := by
    have h1 : (S N : ℝ) ≤ S (2 ^ (K + 1)) := by exact_mod_cast hmono
    have h2 := hpref K
    have h3 : (2 : ℝ) ^ (K + 1) ≤ 2 * N := by rw [pow_succ]; linarith
    have h4 : 0 ≤ C * (K : ℝ) ^ 2 := by positivity
    nlinarith
  have hone : 1 ≤ (N : ℝ) * Real.log N ^ 2 := by
    have : (1 : ℝ) ≤ N := by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN]
    nlinarith
  have hS2 : (0 : ℝ) ≤ S 2 := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hfin : 2 * C * (K : ℝ) ^ 2 * N ≤ 2 * C / Real.log 2 ^ 2 * (N * Real.log N ^ 2) := by
    have : 2 * C / Real.log 2 ^ 2 * (N * Real.log N ^ 2) =
        2 * C * (Real.log N ^ 2 / Real.log 2 ^ 2) * N := by ring
    rw [this]
    have hc : 0 ≤ 2 * C := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKsq hc) hNpos.le
  nlinarith

end E233H1

theorem OMA.solution : OMA.R_Erdos233_erdos_233_R1.H1 := by
  intro C hC hb
  exact E233H1.aggregate (fun n => primeGap n ^ 2) C hC hb
