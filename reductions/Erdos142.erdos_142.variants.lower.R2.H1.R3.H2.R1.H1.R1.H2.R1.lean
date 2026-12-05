import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1
import Mathlib

/-!
H1 compares exponential decay at log x with decay at log(a*x), for a positive
contraction a and sufficiently large x. H2 retains the open four-term dyadic
density estimate with the simpler exponent (log m)^A. Main applies H1 with
a=log 2 and the identity log(2^m)=m*log 2, giving the parent's iterated-log
estimate. The density estimate itself remains an open hypothesis.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ a A c x : ℝ, 0 < a → a ≤ 1 → 0 ≤ A → 0 ≤ c → 1 ≤ a * x →
    exp (-c * log x ^ A) ≤ exp (-c * log (a * x) ^ A)

def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ m : ℕ in atTop,
    (r 4 (2 ^ m) : ℝ) ≤ (2 : ℝ) ^ m * exp (-c * log (m : ℝ) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1.H2 := by
  intro scale density
  obtain ⟨A, c, hA, hc, hb⟩ := density
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog2_le : log 2 ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlim : Tendsto (fun m : ℕ => log 2 * (m : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hlog2 tendsto_natCast_atTop_atTop
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hb, hlim.eventually_ge_atTop 1] with m hm harg
  have hcomp := scale (log 2) A c (m : ℝ) hlog2 hlog2_le (by linarith) hc.le harg
  have hid : log (log ((2 : ℝ) ^ m)) = log (log 2 * (m : ℝ)) := by
    rw [log_pow]
    congr 1
    ring
  rw [hid]
  exact hm.trans (mul_le_mul_of_nonneg_left hcomp (by positivity))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R1
