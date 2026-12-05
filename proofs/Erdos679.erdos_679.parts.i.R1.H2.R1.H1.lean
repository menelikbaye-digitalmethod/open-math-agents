import OMAReductions.R_Erdos679_erdos_679_parts_i_R1_H2_R1
import Mathlib

/-!
# Erdos679.erdos_679.parts.i.R1.H2.R1.H1: take logarithms of the power comparison

With L = Nat.log 2 k + 1 we have k < 2^L, so log k < L and log (log k) ≤ log L. Taking logs of
L^(m w) < k^(m+1) gives m w log L < (m+1) log k, hence w log (log k) < (1 + 1/m) log k.
-/

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1.H1 := by
  intro h m hm
  obtain ⟨K, hK3, hK⟩ := h m hm
  refine ⟨K, hK3, fun N => ?_⟩
  obtain ⟨n, hNn, hn⟩ := hK N
  refine ⟨n, hNn, fun k hKk hkn => ?_⟩
  have hb := hn k hKk hkn
  set w := (n - k).primeFactors.card
  set L := Nat.log 2 k + 1 with hLdef
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- log k < L
  have hk2 : k < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) k
  have hlogk : Real.log k < L := by
    have h1 : Real.log k < Real.log ((2 : ℝ) ^ L) :=
      Real.log_lt_log hk0 (by exact_mod_cast hk2)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have : (L : ℝ) * Real.log 2 ≤ L := by nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    linarith
  have hlogkpos : 0 < Real.log k := Real.log_pos (by linarith)
  have hll : Real.log (Real.log k) ≤ Real.log L := Real.log_le_log hlogkpos hlogk.le
  -- logs of the power comparison
  have hR : (L : ℝ) ^ (m * w) < (k : ℝ) ^ (m + 1) := by exact_mod_cast hb
  have hlog := Real.log_lt_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have h1 : (w : ℝ) * Real.log (Real.log k) ≤ w * Real.log L := mul_le_mul_of_nonneg_left hll hw0
  have h2 : (w : ℝ) * Real.log L < (1 + 1 / (m : ℝ)) * Real.log k := by
    have e : (1 + 1 / (m : ℝ)) * Real.log k = ((m : ℝ) + 1) * Real.log k / m := by
      field_simp
    rw [e, lt_div_iff₀ hm0]
    linarith
  linarith
