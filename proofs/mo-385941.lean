import OMAStatements.S_mo_385941
import Mathlib
open OMA.S_mo_385941 Set Filter Topology
private noncomputable def f (t : ℝ) := if 0 < t then t*t else 0
private noncomputable def d (t : ℝ) := if 0 < t then 2*t else 0
private noncomputable def a (t : ℝ) := if 0 < t then (2:ℝ) else 0
private theorem rightEq {t : ℝ} (h : 0 < t) : f =ᶠ[𝓝 t] (fun x => x*x) ∧ d =ᶠ[𝓝 t] (fun x => 2*x) := by
  constructor <;> filter_upwards [lt_mem_nhds h] with x hx <;> simp [f,d,hx]
private theorem leftEq {t : ℝ} (h : t < 0) : f =ᶠ[𝓝 t] (fun _ => 0) ∧ d =ᶠ[𝓝 t] (fun _ => 0) := by
  constructor <;> filter_upwards [gt_mem_nhds h] with x hx <;> simp [f,d,not_lt.mpr hx.le]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385941.main) := by
  intro H
  obtain ⟨m, hm⟩ := H ({0}ᶜ) f d a isClosed_singleton.isOpen_compl ⟨1, by norm_num⟩ (by
    intro t ht
    change t ≠ 0 at ht
    rcases lt_or_gt_of_ne ht with h|h
    · exact (contDiffAt_const.congr_of_eventuallyEq (leftEq h).1).contDiffWithinAt
    · exact ((contDiffAt_id.mul contDiffAt_id).congr_of_eventuallyEq (rightEq h).1).contDiffWithinAt) (by
    intro t ht
    change t ≠ 0 at ht
    rcases lt_or_gt_of_ne ht with h|h
    · simpa [d,not_lt.mpr h.le] using (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (leftEq h).1
    · have hh : HasDerivAt (fun x : ℝ => x*x) (1*t+t*1) t := (hasDerivAt_id t).mul (hasDerivAt_id t)
      simpa [d,h,two_mul] using hh.congr_of_eventuallyEq (rightEq h).1) (by
    intro t ht
    change t ≠ 0 at ht
    rcases lt_or_gt_of_ne ht with h|h
    · simpa [a,not_lt.mpr h.le] using (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (leftEq h).2
    · simpa [a,h] using ((hasDerivAt_id t).const_mul 2).congr_of_eventuallyEq (rightEq h).2)
  have hc (k : Ix) (v z : ℝ → ℝ) (hv : Continuous v) (hz : Continuous z) : Continuous (fun t => bend m (t,z t) (v t) k) := by
    unfold bend
    have hh (i j : Ix) := (m.cont k i j).comp (continuous_id.prodMk hz)
    apply Continuous.add
    · exact (hh 0 0).add (((hh 0 1).add (hh 1 0)).mul hv)
    · exact (hh 1 1).mul (hv.pow 2)
  have hl : EqOn (fun t : ℝ => bend m (t,0) 0 1) (fun _ => 0) (Iio 0) := by
    intro t ht
    change t < 0 at ht
    simpa [a,d,f,not_lt.mpr ht.le] using hm t (ne_of_lt ht)
  have hr : EqOn (fun t : ℝ => 2 + bend m (t,t*t) (2*t) 1) (fun t => 2*t * bend m (t,t*t) (2*t) 0) (Ioi 0) := by
    intro t ht
    simpa [a,d,f,show 0<t from ht] using hm t (ne_of_gt ht)
  have L := hl.closure (hc 1 _ _ continuous_const continuous_const) continuous_const (x := 0) (by simp)
  have R := hr.closure (continuous_const.add (hc 1 _ _ (by fun_prop) (by fun_prop))) ((by fun_prop : Continuous (fun t : ℝ => 2*t)).mul (hc 0 _ _ (by fun_prop) (by fun_prop))) (x := 0) (by simp)
  simp at L R
  linarith
