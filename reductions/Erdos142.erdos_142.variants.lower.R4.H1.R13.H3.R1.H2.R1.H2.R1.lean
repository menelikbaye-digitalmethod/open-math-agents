import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1
import Mathlib

/-!
# Split `R4.H1.R13.H3.R1.H2.R1.H2` (`3 ≤ k`) into Kelley–Meka (`k = 3`) and `k ≥ 4` quasipolynomial density

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1.H2` (dyadic density bound
`r k (2 ^ j) / 2 ^ j ≤ C * j ^ (-(1 + 2 * ε))` for all `k ≥ 3`) to:
- `H1`: the `k = 3` logarithmic saving `r 3 N ≤ N / (log N) ^ 2` (proved by Kelley–Meka).
- `H2`: the `k ≥ 4` super-polylogarithmic saving `r k N ≤ N * exp (-c * (log (log N)) ^ A)` with
  `A > 1`, `c > 0`.

Evaluating `H1` at `N = 2 ^ j` gives `ε = 1 / 2`, `C = (log 2)⁻¹ ^ 2`, while for `k ≥ 4` and `A > 1`
we have `c * (log (j * log 2)) ^ A ≥ 3 * log j` eventually as `j → ∞`, giving `ε = 1`, `C = 1`.
-/
-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1_H2_R1

open Erdos142 Filter Real

/-- Kelley–Meka logarithmic saving for `3`-AP-free subsets: `r 3 N ≤ N / (log N) ^ 2` eventually. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r 3 N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ 2

/-- Super-polylogarithmic density saving for `k`-AP-free subsets (`k ≥ 4`, exponent `A > 1`). -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

lemma exp_superpoly_le_rpow_neg3 {A c : ℝ} (hA : 1 < A) (hc : 0 < c) :
    ∀ᶠ j : ℕ in Filter.atTop,
      Real.exp (-c * Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) ^ A) ≤ (j : ℝ) ^ (-(3 : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogj : Tendsto (fun j : ℕ => Real.log (j : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun j : ℕ => Real.log (j : ℝ) / 2) atTop atTop :=
    (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).comp hlogj
  have hpow : Tendsto (fun j : ℕ => (Real.log (j : ℝ) / 2) ^ (A - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hA)).comp hy
  filter_upwards [eventually_ge_atTop 2, hlogj.eventually_ge_atTop (max 2 (-2 * Real.log (Real.log 2))),
    hpow.eventually_ge_atTop (6 / c)] with j hj2 hlj hpc
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have h2pow : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
  have hlog2j : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
    rw [h2pow, Real.log_pow]
  have hhalf_ge1 : 1 ≤ Real.log (j : ℝ) / 2 := by
    have : 2 ≤ Real.log (j : ℝ) := le_trans (le_max_left _ _) hlj
    linarith
  have hhalf_pos : 0 < Real.log (j : ℝ) / 2 := by linarith
  have hlog_ge : Real.log (j : ℝ) / 2 ≤ Real.log ((j : ℝ) * Real.log 2) := by
    rw [Real.log_mul hjpos.ne' hlog2.ne']
    have : -2 * Real.log (Real.log 2) ≤ Real.log (j : ℝ) := le_trans (le_max_right _ _) hlj
    linarith
  have hpow_le : (Real.log (j : ℝ) / 2) ^ A ≤ Real.log ((j : ℝ) * Real.log 2) ^ A :=
    Real.rpow_le_rpow hhalf_pos.le hlog_ge (by linarith)
  have hmul : 6 ≤ c * (Real.log (j : ℝ) / 2) ^ (A - 1) := by
    have := mul_le_mul_of_nonneg_left hpc hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hsplit : (Real.log (j : ℝ) / 2) ^ A =
      (Real.log (j : ℝ) / 2) ^ (A - 1) * (Real.log (j : ℝ) / 2) := by
    conv_lhs => rw [show A = (A - 1) + 1 by ring]
    rw [Real.rpow_add hhalf_pos, Real.rpow_one]
  have hcore : 3 * Real.log (j : ℝ) ≤ c * Real.log ((j : ℝ) * Real.log 2) ^ A := by
    calc 3 * Real.log (j : ℝ) = 6 * (Real.log (j : ℝ) / 2) := by ring
      _ ≤ (c * (Real.log (j : ℝ) / 2) ^ (A - 1)) * (Real.log (j : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hmul hhalf_pos.le
      _ = c * (Real.log (j : ℝ) / 2) ^ A := by rw [hsplit]; ring
      _ ≤ c * Real.log ((j : ℝ) * Real.log 2) ^ A :=
        mul_le_mul_of_nonneg_left hpow_le hc.le
  rw [hlog2j, Real.rpow_def_of_pos hjpos]
  apply Real.exp_le_exp.mpr
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1.H2 := by
  intro h3 hge4 k hk
  rcases eq_or_lt_of_le hk with rfl | hk4
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨1 / 2, (Real.log 2)⁻¹ ^ 2, by norm_num, by positivity, ?_⟩
    have hpow_top : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => le_trans hn (Nat.lt_pow_self (by decide)).le⟩
    filter_upwards [hpow_top.eventually h3, eventually_ge_atTop 1] with j hj hj1
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2eq : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
    have hlog2j : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
      rw [h2eq, Real.log_pow]
    have hdiv : (Erdos142.r 3 (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤
        1 / ((j : ℝ) * Real.log 2) ^ 2 := by
      rw [div_le_div_iff₀ h2pos (by positivity)]
      have hj' : (Erdos142.r 3 (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j / ((j : ℝ) * Real.log 2) ^ 2 := by
        simpa [h2eq, hlog2j] using hj
      have hj'' := mul_le_mul_of_nonneg_right hj' (by positivity : (0 : ℝ) ≤ ((j : ℝ) * Real.log 2) ^ 2)
      rw [div_mul_cancel₀ _ (by positivity)] at hj''
      linarith
    have hexp : -(1 + 2 * (1 / 2 : ℝ)) = (-2 : ℝ) := by norm_num
    rw [hexp, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hjpos.le, Real.rpow_natCast]
    calc (Erdos142.r 3 (2 ^ j) : ℝ) / (2 : ℝ) ^ j
        ≤ 1 / ((j : ℝ) * Real.log 2) ^ 2 := hdiv
      _ = (Real.log 2)⁻¹ ^ 2 * ((j : ℝ) ^ 2)⁻¹ := by field_simp
  · obtain ⟨A, c, hA, hc, hN⟩ := hge4 k (by omega)
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    have hpow_top : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => le_trans hn (Nat.lt_pow_self (by decide)).le⟩
    filter_upwards [hpow_top.eventually hN, exp_superpoly_le_rpow_neg3 hA hc] with j hj hexp
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2eq : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
    rw [h2eq] at hj
    have hdiv : (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤
        Real.exp (-c * Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) ^ A) :=
      (div_le_iff₀ h2pos).mpr (by simpa [mul_comm] using hj)
    calc (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j
        ≤ Real.exp (-c * Real.log (Real.log ((2 ^ j : ℕ) : ℝ)) ^ A) := hdiv
      _ ≤ (j : ℝ) ^ (-(3 : ℝ)) := hexp
      _ = 1 * (j : ℝ) ^ (-(1 + 2 * (1 : ℝ))) := by
        rw [one_mul]
        congr 1
        norm_num

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1_H2_R1
