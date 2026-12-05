import OMAStatements.S_mo_269576
import Mathlib

namespace MO269576

theorem disproof : ¬ (type_of% @OMA.S_mo_269576.main) := by
  rintro ⟨X, _, _, _, hX, h⟩
  obtain ⟨R, f, hR, hfR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hX
  have h1 : ¬ ∃ y : X, MapClusterPt y Filter.atTop f := by
    rintro ⟨y, hy⟩
    have hfr := hy.frequently (p := fun z => z ∈ Metric.ball y (1 / 2))
      (Metric.ball_mem_nhds y (by norm_num))
    rw [Nat.frequently_atTop_iff_infinite] at hfr
    obtain ⟨m, hm, n, hn, hmn⟩ := hfr.nontrivial
    have := hsep hmn
    simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_eq_norm] at hm hn
    have h3 : ‖f m - f n‖ ≤ ‖f m - y‖ + ‖f n - y‖ := by
      calc ‖f m - f n‖ = ‖(f m - y) - (f n - y)‖ := by congr 1; abel
        _ ≤ ‖f m - y‖ + ‖f n - y‖ := norm_sub_le _ _
    linarith
  have h2 : Filter.liminf (fun i => (‖f i‖₊ : ENNReal)) Filter.atTop ≠ ⊤ := by
    have hle : Filter.liminf (fun i => (‖f i‖₊ : ENNReal)) Filter.atTop ≤ ENNReal.ofReal R := by
      apply Filter.liminf_le_of_frequently_le'
      refine Filter.Frequently.of_forall fun n => ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
      exact ENNReal.ofReal_le_ofReal (hfR n)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  exact h2 ((h ℕ f).mp h1)

end MO269576

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269576.main) := MO269576.disproof
