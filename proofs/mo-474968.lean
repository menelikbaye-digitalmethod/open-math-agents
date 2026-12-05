import OMAStatements.S_mo_474968
import Mathlib
open MeasureTheory ProbabilityTheory Set

private theorem gamma_interval {a b l u : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 ≤ l) (hlu : l < u) : 0 < gammaMeasure a b (Ioo l u) := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Ioo]
  apply (lintegral_pos_iff_support ((measurable_gammaPDFReal a b).ennreal_ofReal)).2
  have hs : Ioo l u ⊆ Function.support (gammaPDF a b) := by
    intro x hx
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha hb (lt_of_le_of_lt hl hx.1)))
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)

theorem OMA.solution : type_of% @OMA.S_mo_474968.main := by
  intro Ω m P hP N T G α β h0 hT htop hit G0 hG ha hb law n hn k
  have ht : 0 < T n := h0 ▸ hT hn
  have hl : 0 ≤ T k := h0 ▸ hT.monotone (Nat.zero_le k)
  have hu : T k < T (k+1) := hT (Nat.lt_succ_self k)
  have he (ω : Ω) : N (G (T n) ω) = k ↔ T k ≤ G (T n) ω ∧ G (T n) ω < T (k+1) := by
    have hmon : G 0 ω ≤ G (T n) ω := hG ω (by simp) ht.le ht.le
    have hnon : 0 ≤ G (T n) ω := by simpa [G0 ω] using hmon
    rw [← not_le, hit _ _ hnon, hit _ _ hnon]
    omega
  refine ⟨he, ?_⟩
  have h := (law _ ht).measure_eq (p := fun x => x ∈ Ioo (T k) (T (k+1))) measurableSet_Ioo
  have hp := gamma_interval (mul_pos ha ht) hb hl hu
  change 0 < gammaMeasure (α*T n) β {x | x ∈ Ioo (T k) (T (k+1))} at hp
  rw [← h] at hp
  apply lt_of_lt_of_le hp (measure_mono ?_)
  intro ω hω
  exact (he ω).2 ⟨hω.1.le, hω.2⟩
