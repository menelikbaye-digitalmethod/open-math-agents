import OMAReductions.R_Erdos1073_erdos_1073_R2
import Mathlib

open Nat Filter Asymptotics Topology
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1073_erdos_1073_R2.H1 := by
  intro hcore
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ x, c x =
      ((Finset.range x).filter (fun u => u.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD u])).card :=
    ⟨_, fun _ => rfl⟩
  have hA : ∀ x, Erdos1073.A x = (c x : ℝ) := by
    intro x
    unfold Erdos1073.A
    congr 1
    rw [hc x, ← Set.ncard_coe_finset]
    congr 1
    ext u
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
    tauto
  refine ⟨fun x => if 2 ≤ x ∧ 1 ≤ c x then Real.log (c x) / Real.log x else 0, ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
    have hj0 : (0:ℝ) < j := lt_trans (by positivity) hj
    have hj1 : 1 ≤ j := by
      have : 0 < j := by exact_mod_cast hj0
      omega
    obtain ⟨N, hN⟩ := hcore j hj1
    refine ⟨max N 2, fun x hx => ?_⟩
    have hxN : N ≤ x := le_trans (le_max_left _ _) hx
    rw [Real.dist_eq, sub_zero]
    try dsimp only
    split_ifs with h
    · obtain ⟨hx2, hc1⟩ := h
      have hlx : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx2)
      have hlc : 0 ≤ Real.log (c x) := Real.log_nonneg (by exact_mod_cast hc1)
      have hpow := hN x hxN
      rw [← hc x] at hpow
      have h1 : (j : ℝ) * Real.log (c x) ≤ Real.log x := by
        rw [← Real.log_pow]
        apply Real.log_le_log (by positivity)
        exact_mod_cast hpow
      rw [abs_of_nonneg (div_nonneg hlc hlx.le), div_lt_iff₀ hlx]
      have hjε : 1 < ε * j := by
        rw [div_lt_iff₀ hε] at hj
        linarith
      nlinarith
    · simpa using hε
  · intro x
    rw [hA]
    try dsimp only
    split_ifs with h
    · obtain ⟨hx2, hc1⟩ := h
      have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
      have hc0 : (0:ℝ) < c x := by exact_mod_cast hc1
      rw [Real.rpow_def_of_pos hx0]
      have hlx : Real.log x ≠ 0 := (Real.log_pos (by exact_mod_cast hx2)).ne'
      rw [mul_div_cancel₀ _ hlx, Real.exp_log hc0]
    · rw [Real.rpow_zero]
      push_neg at h
      by_cases hx2 : 2 ≤ x
      · have := h hx2
        have h0 : c x = 0 := by omega
        rw [h0]; norm_num
      · have hcx : c x ≤ x := by
          rw [hc x]
          exact le_trans (Finset.card_filter_le _ _) (by simp)
        have : (c x : ℝ) ≤ x := by exact_mod_cast hcx
        have : (x : ℝ) ≤ 1 := by exact_mod_cast (show x ≤ 1 by omega)
        linarith
