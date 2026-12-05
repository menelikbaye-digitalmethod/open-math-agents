import OMAStatements.S_mo_443048
import Mathlib
open Real OMA.S_mo_443048 Filter
open scoped Topology ContDiff
private noncomputable def v (c x : ℝ) := log 2 - 2 * log (cosh (x-c))
private lemma dv (c : ℝ) : deriv (v c) = fun x => -2 * sinh (x-c) / cosh (x-c) := by
  funext x
  have h := (Real.hasDerivAt_cosh (x-c)).comp x ((hasDerivAt_id x).sub_const c)
  have h' := (Real.hasDerivAt_log (Real.cosh_pos (x-c)).ne').comp x h
  have hh := ((h'.const_mul 2).const_sub (log 2)).deriv
  change deriv (v c) x = _ at hh
  rw [hh]
  simp only [div_eq_mul_inv]
  ring
private lemma eqn (c x : ℝ) : deriv (deriv (v c)) x + exp (v c x) = 0 := by
  rw [dv]
  have hs := (Real.hasDerivAt_sinh (x-c)).comp x ((hasDerivAt_id x).sub_const c)
  have hc := (Real.hasDerivAt_cosh (x-c)).comp x ((hasDerivAt_id x).sub_const c)
  have h := ((hs.const_mul (-2)).div hc (Real.cosh_pos (x-c)).ne').deriv
  simp only [Function.comp_def, id_eq, mul_one, Pi.div_def] at h
  rw [h, v, exp_sub, exp_log (by norm_num : (0:ℝ)<2), two_mul (log _), exp_add, exp_log (cosh_pos _)]
  field_simp [(cosh_pos (x-c)).ne']
  nlinarith [cosh_sq_sub_sinh_sq (x-c)]

theorem OMA.solution : type_of% @OMA.S_mo_443048.main := by
  intro f u hu
  let w (c a : ℝ) : ℝ × ℝ → ℝ := if a = 0 then fun p => v c p.1 else u a
  have same (c a : ℝ) (ha : a ≠ 0) : w c a = u a := by simp [w,ha]
  have sol (c a : ℝ) : Solves f a (w c a) := by
    by_cases ha : a = 0
    · subst a
      simp only [w, if_true]
      constructor
      · unfold v
        exact contDiff_const.sub (contDiff_const.mul (((Real.contDiff_cosh.comp (contDiff_fst.sub contDiff_const))).log (fun p => (cosh_pos _).ne')))
      · intro p
        simpa [lap] using eqn c p.1
    · rw [same c a ha]
      exact hu a ha
  have lim (c : ℝ) (h : ContinuousAt (fun a => w c a (0,0)) 0) : Tendsto (fun a => u a (0,0)) (𝓝[>] 0) (𝓝 (v c 0)) := by
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) h.tendsto
    simp only [w, if_true] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    simp [ne_of_gt (show 0 < a from ha)]
  by_cases h₀ : ContinuousAt (fun a => w 0 a (0,0)) 0
  · refine ⟨w 1, same 1, sol 1, ?_⟩
    intro h₁
    have he := tendsto_nhds_unique (lim 0 h₀) (lim 1 h₁)
    simp [v] at he
    have hp := Real.log_pos (Real.one_lt_cosh.mpr (one_ne_zero : (1:ℝ) ≠ 0))
    linarith
  · exact ⟨w 0, same 0, sol 0, h₀⟩
