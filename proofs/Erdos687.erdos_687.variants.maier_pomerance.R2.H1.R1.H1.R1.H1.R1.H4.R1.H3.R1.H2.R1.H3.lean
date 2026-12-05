import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.Batch4E687

open Filter MeasureTheory Set Real
open scoped Topology

theorem bound_integrable (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => r ^ 2 * exp (-c * r)) (Ioi a) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := c)
    (by norm_num) (by norm_num) hc
  have h' : IntegrableOn (fun r : ℝ => r ^ 2 * exp (-c * r)) (Ioi 0) := by
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [rpow_one]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  exact h'.mono_set (Ioi_subset_Ioi ha)

theorem key (a : ℝ) (ha : 2 ≤ a) (f g : ℝ → ℝ) (hf : Continuous f)
    (hfb : ∀ r, a < r → |f r| ≤ r ^ 2)
    (hg : ContinuousOn g (Ici 2)) (C c : ℝ) (hc : 0 < c)
    (hb : ∀ r ≥ 2, |g r| ≤ C * exp (-c * r)) :
    Tendsto (fun n : ℕ => ∫ r in Ioi a, f r * (max 0 (min 1 ((n : ℝ) + 1 - r)) * g r))
      atTop (𝓝 (∫ r in Ioi a, f r * g r)) := by
  have hsub : Ioi a ⊆ Ici 2 := fun x hx => le_of_lt (lt_of_le_of_lt ha hx)
  refine tendsto_integral_of_dominated_convergence (fun r => C * (r ^ 2 * exp (-c * r)))
    (fun n => ?_) ((bound_integrable a c (by linarith) hc).const_mul C) (fun n => ?_) ?_
  · have hχ : Continuous (fun r : ℝ => max 0 (min 1 ((n : ℝ) + 1 - r))) := by fun_prop
    exact (hf.continuousOn.mul (hχ.continuousOn.mul (hg.mono hsub))).aestronglyMeasurable
      measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => ?_)
    have hr2 : 2 ≤ r := hsub hr
    have h0 : 0 ≤ max 0 (min 1 ((n : ℝ) + 1 - r)) := le_max_left _ _
    have h1 : max 0 (min 1 ((n : ℝ) + 1 - r)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
    have hfr := hfb r hr
    have hgr := hb r hr2
    have hg0 : 0 ≤ |g r| := abs_nonneg _
    have hf0 : 0 ≤ |f r| := abs_nonneg _
    calc |f r| * (max 0 (min 1 ((n : ℝ) + 1 - r)) * |g r|) ≤ r ^ 2 * (1 * (C * exp (-c * r))) := by
          apply mul_le_mul hfr _ (by positivity) (by positivity)
          exact mul_le_mul h1 hgr hg0 zero_le_one
      _ = C * (r ^ 2 * exp (-c * r)) := by ring
  · refine Eventually.of_forall (fun r => ?_)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn
    have hn' : r ≤ (n : ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast hn)
    have : min 1 ((n : ℝ) + 1 - r) = 1 := min_eq_left (by linarith)
    rw [this, max_eq_right zero_le_one, one_mul]

end OMA.Batch4E687

open OMA.Batch4E687 Filter MeasureTheory Set Real in
theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro v hv hdec
  obtain ⟨C, c, hC, hc, hb⟩ := hdec
  dsimp only
  refine Tendsto.sub ?_ ?_
  · exact key 4 (by norm_num) (fun r => r * (r / 2 - 2)) (v false) (by fun_prop)
      (fun r hr => by
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith)
      (hv false) C c hc (fun r hr => hb r hr false)
  · exact key 2 le_rfl (fun r => r ^ 2 / 2 - 2 * r + 2) (v true) (by fun_prop)
      (fun r hr => by
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith)
      (hv true) C c hc (fun r hr => hb r hr true)
