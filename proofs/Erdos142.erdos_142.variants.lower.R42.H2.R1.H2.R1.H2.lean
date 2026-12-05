import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1
import Mathlib

/-!
# A power of a binary logarithm is eventually below 2j

Step H2 of reduction R42.H2.R1.H2.R1 of Erdős 142 (reduction by @bennybuoy): for every C,
eventually in j, (log₂(4 j² (j + 1)) + 2)^C ≤ 2j (floor logarithm Nat.log). Elementary.

Proof. with l = log₂ j we have j < 2^(l+1), so 4 j² (j + 1) ≤ 8 j³ < 2^(3l+6) and the logarithm is
below 3l + 6. A polynomial in l is eventually at most 2^l (lemma gen, from m^C / 2^m → 0), and 2^l
≤ j.
-/

/-- A polynomial in `m` is eventually at most `2 ^ m`. -/
theorem OMAGen.gen (a b C : ℕ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, (a * m + b) ^ C ≤ 2 ^ m := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt C (one_lt_two : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / ((a : ℝ) + b + 1) ^ C := by positivity
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hpos))
  refine ⟨max m₁ 1, fun m hm => ?_⟩
  have h1 := hm₁ m (le_trans (le_max_left _ _) hm)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have h2 : (a * m + b) ^ C ≤ ((a + b + 1) * m) ^ C := Nat.pow_le_pow_left (by nlinarith) C
  have h3 : ((((a : ℝ) + b + 1) * m) ^ C : ℝ) ≤ 2 ^ m := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    rw [mul_pow]
    linarith
  exact h2.trans (by exact_mod_cast h3)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1.H2 := by
  intro C
  obtain ⟨m₀, hm₀⟩ := OMAGen.gen 3 (max C 7) (max C 7)
  filter_upwards [Filter.eventually_ge_atTop (2 ^ m₀), Filter.eventually_ge_atTop 1] with j hj hj1
  have hl : m₀ ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by norm_num) hj
  have hlt : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  obtain ⟨l, hldef⟩ : ∃ l, l = Nat.log 2 j := ⟨_, rfl⟩
  rw [← hldef] at hl hlt
  have hL : Nat.log 2 (4 * j ^ 2 * (j + 1)) < 3 * l + 6 := by
    apply Nat.log_lt_of_lt_pow (by positivity)
    have h8 : 4 * j ^ 2 * (j + 1) ≤ 8 * j ^ 3 := by nlinarith
    have h3 : j ^ 3 < (2 ^ (l + 1)) ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
    have e : 8 * (2 ^ (l + 1)) ^ 3 = 2 ^ (3 * l + 6) := by ring
    rw [← e]
    linarith
  have h7 : 7 ≤ max C 7 := le_max_right _ _
  have h1 := hm₀ l hl
  have hpl : 2 ^ l ≤ j := by rw [hldef]; exact Nat.pow_log_le_self 2 (by omega)
  calc (Nat.log 2 (4 * j ^ 2 * (j + 1)) + 2) ^ C
      ≤ (3 * l + max C 7) ^ C := Nat.pow_le_pow_left (by omega) C
    _ ≤ (3 * l + max C 7) ^ max C 7 := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    _ ≤ 2 ^ l := h1
    _ ≤ 2 * j := by omega
