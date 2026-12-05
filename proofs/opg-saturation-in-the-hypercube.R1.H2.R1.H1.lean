import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H2_R1
import Mathlib

/-!
# opg-saturation-in-the-hypercube.R1.H2.R1.H1: s(n+1) ≤ 2 s(n) + C makes s(n)/2^n converge

t(n) = (s(n) + C)/2^n is antitone and nonnegative, so it converges; s(n)/2^n = t(n) - C/2^n.
-/

open Filter Topology

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H2_R1.H1 := by
  intro s C hs
  let t : ℕ → ℝ := fun n => ((s n : ℝ) + C) / 2 ^ n
  have hanti : Antitone t := by
    refine antitone_nat_of_succ_le fun n => ?_
    have h := hs n
    have hR : (s (n+1) : ℝ) ≤ 2 * s n + C := by exact_mod_cast h
    show ((s (n+1) : ℝ) + C) / 2 ^ (n+1) ≤ ((s n : ℝ) + C) / 2 ^ n
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    nlinarith
  have hbdd : BddBelow (Set.range t) := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have ht := tendsto_atTop_ciInf hanti hbdd
  have hc : Tendsto (fun n : ℕ => (C : ℝ) * (1 / 2) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C : ℝ)
    rwa [mul_zero] at this
  have h := ht.sub hc
  rw [sub_zero] at h
  refine ⟨_, h.congr fun n => ?_⟩
  show ((s n : ℝ) + C) / 2 ^ n - C * (1 / 2) ^ n = (s n : ℝ) / 2 ^ n
  rw [one_div_pow]
  field_simp
  ring
