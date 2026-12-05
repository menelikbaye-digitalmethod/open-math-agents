import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Green46_green_46_improve_upper_conjectured_R1.H1 := by
  classical
  intro h
  choose T hT using h
  let U : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup T + k
  have hUT : ∀ k, T k ≤ U k := fun k =>
    le_trans (Finset.le_sup (f := T) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      (Nat.le_add_right _ _)
  have hUk : ∀ k, k ≤ U k := fun k => Nat.le_add_left _ _
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => U k ≤ n) n
  refine ⟨fun n => 1 / ((K n : ℝ) + 1), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_one_iff]
    have hK : Tendsto K atTop atTop := by
      rw [tendsto_atTop]
      intro k
      rw [eventually_atTop]
      refine ⟨U k, fun n hn => ?_⟩
      exact Nat.le_findGreatest (P := fun k => U k ≤ n) ((hUk k).trans hn) hn
    have h1 : Tendsto (fun n => (K n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hK)
    refine h1.inv_tendsto_atTop.congr (fun n => ?_)
    simp [one_div]
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    rw [eventually_atTop]
    refine ⟨U 0, fun n hn => ?_⟩
    have hspec : U (K n) ≤ n :=
      Nat.findGreatest_spec (P := fun k => U k ≤ n) (Nat.zero_le _) hn
    have hb := hT (K n) n ((hUT (K n)).trans hspec)
    have hm0 : (0 : ℝ) ≤ Green46.maxY n := Nat.cast_nonneg _
    have hp0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + 1 / ((K n : ℝ) + 1)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg hm0, Real.norm_of_nonneg hp0, one_mul]
    exact hb
