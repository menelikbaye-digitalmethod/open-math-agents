import OMAStatements.S_arxiv_2507_08811
import Mathlib

open Set MeasureTheory OMA.S_arxiv_2507_08811
open scoped ENNReal

namespace ThresholdExample

-- Half the probability is at zero. The rest is Lebesgue measure on (0,1/2).
noncomputable def law : Measure ℝ :=
  ENNReal.ofReal (1/2) • Measure.dirac 0 + volume.restrict (Ioo 0 (1/2))

instance : IsProbabilityMeasure law := by
  constructor
  simp [law, Real.volume_Ioo, ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2)]
  <;> norm_num [ENNReal.inv_two_add_inv_two]

noncomputable def estimate (u : ℝ) (x : Fin 1 → ℝ) : ℝ := x 0 + 1/4 - u

theorem score (u : ℝ) : quality law (1/4) (estimate u) = law (Ioo (u-1/2) u) := by
  unfold quality
  have events (θ : ℝ) : {x : Fin 1 → ℝ | |estimate u (fun i => x i + θ) - θ| < 1/4} =
      univ.pi (fun _ : Fin 1 => Ioo (u-1/2) u) := by
    ext x
    simp only [mem_setOf_eq, estimate, abs_lt, mem_univ_pi, mem_Ioo, Fin.forall_fin_one]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp_rw [events, Measure.pi_pi, Fin.prod_univ_one]
  simp

theorem inside {u : ℝ} (hu : 0 < u) (hu' : u < 1/2) :
    law (Ioo (u-1/2) u) = ENNReal.ofReal (1/2 + u) := by
  have h0 : (0 : ℝ) ∈ Ioo (u-1/2) u := ⟨by linarith, hu⟩
  rw [law, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem h0,
    Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioo, Real.volume_Ioo]
  rw [sup_eq_right.mpr (show u-1/2 ≤ 0 by linarith), inf_eq_left.mpr hu'.le, sub_zero,
    ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) hu.le]
  simp

theorem improves (u : ℝ) : ∃ v : ℝ, law (Ioo (u-1/2) u) < law (Ioo (v-1/2) v) := by
  by_cases h : 0 < u ∧ u < 1/2
  · use (u+1/2)/2
    rw [inside h.1 h.2, inside (by linarith [h.1]) (by linarith [h.2])]
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  · use 1/4
    have hz : (0:ℝ) ∉ Ioo (u-1/2) u := by
      rintro ⟨ha,hb⟩
      exact h ⟨hb,by linarith⟩
    have bound : law (Ioo (u-1/2) u) ≤ ENNReal.ofReal (1/2) := by
      rw [law, Measure.add_apply, Measure.smul_apply, (dirac_eq_zero_iff_not_mem measurableSet_Ioo).mpr hz,
        Measure.restrict_apply measurableSet_Ioo]
      simp only [smul_zero, zero_add]
      simpa [Real.volume_Ioo] using
        (measure_mono (inter_subset_right : Ioo (u-1/2) u ∩ Ioo 0 (1/2 : ℝ) ⊆ Ioo 0 (1/2)) :
          volume _ ≤ volume _)
    rw [inside (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1/4:ℝ) < 1/2)]
    exact bound.trans_lt (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩)

end ThresholdExample

open ThresholdExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_08811.main) := by
  intro h
  obtain ⟨e, _, he, hbest⟩ := h law 1 (by decide) (1/4) (by norm_num)
  let u := 1/4 - e 0
  have eq : e = estimate u := by
    funext x
    have hx : (fun i : Fin 1 => (0 : Fin 1 → ℝ) i + x 0) = x := by
      funext i
      fin_cases i
      simp
    have H := he 0 (x 0)
    rw [hx] at H
    dsimp [estimate,u]
    linarith
  obtain ⟨v,hv⟩ := improves u
  have hb := hbest (estimate v) (by unfold estimate; fun_prop)
  rw [eq, score, score] at hb
  exact hv.not_ge hb
