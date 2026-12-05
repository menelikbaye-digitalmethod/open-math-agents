import OMAStatements.S_mo_134100
import Mathlib
open Filter OMA.S_mo_134100
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_134100.main := by
  intro E _ _ _ T A h hfix _ hb hs
  obtain ⟨C, hC⟩ := hb
  let u : ℕ → E := fun n => prefixProduct A n h
  have hd : Summable (fun n => dist (u n) (u n.succ)) := by
    apply Summable.of_nonneg_of_le (fun _ => dist_nonneg) _ (hs.mul_left C)
    intro n
    rw [dist_comm, dist_eq_norm, hfix]
    change ‖prefixProduct A n (A n h) - prefixProduct A n h‖ ≤ C * ‖A n h - h‖
    rw [← map_sub]
    exact ((prefixProduct A n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hd)
  have hshift : Tendsto (fun n : ℕ => u (n + 1)) atTop (𝓝 l) := (tendsto_add_atTop_iff_nat 1).2 hl
  exact ⟨l, hshift.cesaro_smul⟩