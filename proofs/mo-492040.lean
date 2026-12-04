import OMAStatements.S_mo_492040
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_492040

private theorem penaltyDerivative (w x : ℝ) :
    deriv (loss (fun t => t^2) (fun t => -((t^2-1)^2)) w) x =
      4*w*x*(x^2-1)-2*x := by
  have h := (hasDerivAt_id x).pow 2
  have h' := ((((h.sub_const 1).pow 2).neg).const_mul (-w)).sub h
  exact h'.deriv.trans (by dsimp; ring)

theorem OMA.solution : type_of% @OMA.S_mo_492040.main := by
  refine ⟨fun x => x^2, fun x => -((x^2-1)^2), 0, by fun_prop, by fun_prop,
    fun x => sq_nonneg x, fun x => neg_nonpos.mpr (sq_nonneg _), ?_, ?_, ?_⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy
    have h : y^2-1 = 0 := by simpa using hy
    linarith
  · intro w _ z hz localMin
    have h : z^2-1 = 0 := by simpa using hz
    have d := localMin.deriv_eq_zero
    rw [penaltyDerivative, h] at d
    have : z = 0 := by linarith
    norm_num [this] at h
  · intro w η x _ _ init step
    have fixed (n : ℕ) : x n = 0 := by
      induction n with
      | zero => exact init
      | succ n ih => rw [step, ih, penaltyDerivative]; ring
    rintro ⟨z, hz, lim⟩
    have hzero : Filter.Tendsto x Filter.atTop (nhds 0) := by
      simpa only [funext fixed] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
    have eq := tendsto_nhds_unique lim hzero
    norm_num [eq] at hz
