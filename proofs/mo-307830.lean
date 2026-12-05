import OMAStatements.S_mo_307830
import Mathlib
open MeasureTheory Filter Set
open scoped Topology
open OMA.S_mo_307830

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307830.main) := by
  rintro ⟨C,h⟩
  let f : ℝ → ℝ := (Icc (0:ℝ) 1).indicator (fun _ => 1)
  have hf : Integrable f := (integrableOn_const (s := Icc (0:ℝ) 1) (by simp)).integrable_indicator measurableSet_Icc
  obtain ⟨g,hg,hlim,-⟩ := h f hf
  have hh : IntegrableOn (fun x : ℝ => 1 / x) (Ioi 2) := by
    apply hg.norm.integrableOn.mono' (by fun_prop)
    filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem measurableSet_Ioi] with x hx hx2
    have h2 : 2 < x := hx2
    let k := fun t : ℝ => 1 / (t-x)
    have he : ∀ ε : ℝ, ε < 1 → trunc f x ε = ∫ t in Icc 0 1, k t := by
      intro ε hε
      unfold trunc
      rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop)), ← integral_indicator measurableSet_Icc]
      congr 1
      funext t
      by_cases ht : t ∈ Icc (0:ℝ) 1
      · have ha : ε < |t-x| := by rw [abs_of_neg (by linarith [ht.2] : t-x < 0)]; linarith [ht.2]
        simp [f,k,ht,ha]
      · simp [f,k,ht]
    have heq : g x = ∫ t in Icc 0 1, k t := tendsto_nhds_unique hx (tendsto_const_nhds.congr' (by filter_upwards [(eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with ε hε using (he ε hε).symm))
    have hk : IntegrableOn k (Icc 0 1) := ContinuousOn.integrableOn_Icc (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn (by intro t ht; linarith [ht.2]))
    have hb : (∫ t in Icc 0 1, k t) ≤ ∫ _t in Icc (0:ℝ) 1, -(1/x) := by
      apply setIntegral_mono_on hk (integrableOn_const (by simp)) measurableSet_Icc
      intro t ht
      dsimp [k]
      rw [div_le_iff_of_neg (by linarith [ht.2] : t-x < 0)]
      have hxpos : 0 < x := by linarith
      rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hxpos]
      linarith [ht.1]
    have hb' : (∫ t in Icc 0 1, k t) ≤ -(1/x) := by simpa [one_div] using hb
    change ‖1 / x‖ ≤ ‖g x‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/x), heq]
    exact le_trans (by linarith) (neg_le_abs _)
  exact not_integrableOn_Ioi_inv (by simpa only [one_div] using hh)
