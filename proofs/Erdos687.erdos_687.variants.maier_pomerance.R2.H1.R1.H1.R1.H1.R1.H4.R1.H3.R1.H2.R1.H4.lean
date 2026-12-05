import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1

-- Termwise: when g s is at most n the cutoff equals 1 and the term vanishes; otherwise
-- g s exceeds n, which is at least 2, the cutoff lies in [0,1] and the exponential bound applies.

open Finset Real

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro T a g i v C c n hC hn hv χ
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have h0 : 0 ≤ χ (g s) := le_max_left _ _
  have h1 : χ (g s) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [show a s * v (i s) (g s) - a s * (χ (g s) * v (i s) (g s)) =
      a s * (1 - χ (g s)) * v (i s) (g s) by ring, abs_mul, abs_mul]
  split_ifs with h
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hb := hv (g s) (by linarith) (i s)
    have hc1 : |1 - χ (g s)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    calc |a s| * |1 - χ (g s)| * |v (i s) (g s)|
        ≤ |a s| * 1 * (C * exp (-c * g s)) := by gcongr
      _ = C * (|a s| * exp (-c * g s)) := by ring
  · have hχ : χ (g s) = 1 := by
      show max 0 (min 1 ((n : ℝ) + 1 - g s)) = 1
      push_neg at h
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [hχ]; simp
