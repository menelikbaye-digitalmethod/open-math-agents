import OMAReductions.R_Erdos1095_erdos_1095_variants_log_equivalent_R2

open Real Filter
open scoped Asymptotics Topology

namespace A7E1095

lemma natlog_mul_le (m : ℕ) : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp
  · have hpow : ((2 : ℕ) ^ Nat.log 2 m : ℕ) ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hpowr : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast hpow
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowr

lemma log_le_natlog (m : ℕ) : Real.log m ≤ ((Nat.log 2 m : ℝ) + 1) * Real.log 2 := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp; exact (Real.log_pos (by norm_num)).le
  · have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hltr : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 m + 1) := by exact_mod_cast hlt.le
    have := Real.log_le_log (by exact_mod_cast hpos) hltr
    rw [Real.log_pow] at this
    push_cast at this
    exact this

end A7E1095

theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R2.H1 := by
  rintro ⟨C, K, h⟩
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  refine ⟨?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound (C : ℝ)
    filter_upwards [eventually_ge_atTop (max K 2)] with k hk
    have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
    obtain ⟨h1, -⟩ := h k (le_trans (le_max_left _ _) hk)
    set g : ℕ := Erdos1095.g k
    have h1r : ((Nat.log 2 g : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1) ≤ (C : ℝ) * k := by
      exact_mod_cast h1
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hlk : 0 < Real.log k := Real.log_pos (by linarith)
    have hlg : 0 ≤ Real.log g := Real.log_natCast_nonneg g
    have ag := A7E1095.log_le_natlog g
    have ak := A7E1095.log_le_natlog k
    have hLg : (0 : ℝ) ≤ Nat.log 2 g := Nat.cast_nonneg _
    have hLk : (0 : ℝ) ≤ Nat.log 2 k := Nat.cast_nonneg _
    have ag' : Real.log g ≤ (Nat.log 2 g : ℝ) + 1 := by nlinarith
    have ak' : Real.log k ≤ (Nat.log 2 k : ℝ) + 1 := by nlinarith
    have hprod : Real.log g * Real.log k ≤ (C : ℝ) * k := by
      calc Real.log g * Real.log k ≤ ((Nat.log 2 g : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1) :=
            mul_le_mul ag' ak' hlk.le (by linarith)
        _ ≤ (C : ℝ) * k := h1r
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlg,
      abs_of_nonneg (div_nonneg (by linarith) hlk.le), mul_div_assoc', le_div_iff₀ hlk]
    exact hprod
  · apply Asymptotics.IsBigO.of_bound (4 * (C : ℝ))
    filter_upwards [eventually_ge_atTop (max K 2)] with k hk
    have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
    obtain ⟨-, h2⟩ := h k (le_trans (le_max_left _ _) hk)
    set g : ℕ := Erdos1095.g k
    have h2r : (k : ℝ) ≤ (C : ℝ) * (Nat.log 2 g : ℝ) * (Nat.log 2 k : ℝ) := by
      exact_mod_cast h2
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hlk : 0 < Real.log k := Real.log_pos (by linarith)
    have hlg : 0 ≤ Real.log g := Real.log_natCast_nonneg g
    have bg := A7E1095.natlog_mul_le g
    have bk := A7E1095.natlog_mul_le k
    have hLg : (0 : ℝ) ≤ Nat.log 2 g := Nat.cast_nonneg _
    have hLk : (0 : ℝ) ≤ Nat.log 2 k := Nat.cast_nonneg _
    have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    have hprod : (Nat.log 2 g : ℝ) * (Nat.log 2 k : ℝ) * (Real.log 2) ^ 2 ≤
        Real.log g * Real.log k := by
      calc (Nat.log 2 g : ℝ) * (Nat.log 2 k : ℝ) * (Real.log 2) ^ 2
          = ((Nat.log 2 g : ℝ) * Real.log 2) * ((Nat.log 2 k : ℝ) * Real.log 2) := by ring
        _ ≤ Real.log g * Real.log k := mul_le_mul bg bk (by positivity) hlg
    have hmain : (k : ℝ) ≤ 4 * (C : ℝ) * (Real.log g * Real.log k) := by
      have hq : (1 : ℝ) / 4 ≤ (Real.log 2) ^ 2 := by nlinarith
      have hP : (0 : ℝ) ≤ (Nat.log 2 g : ℝ) * (Nat.log 2 k : ℝ) := by positivity
      nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlg,
      abs_of_nonneg (div_nonneg (by linarith) hlk.le), div_le_iff₀ hlk]
    linarith
