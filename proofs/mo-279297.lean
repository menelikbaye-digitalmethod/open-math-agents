import OMAStatements.S_mo_279297
import Mathlib

open Set
open OMA.S_mo_279297

theorem OMA.solution : type_of% @OMA.S_mo_279297.main := by
  let f : ℂ → ℝ := fun z => (Complex.exp z).re
  refine ⟨f, ?_, ?_, ?_⟩
  · exact Complex.reCLM.contDiff.comp Complex.contDiff_exp
  · intro z
    refine ⟨1, zero_lt_one, ?_⟩
    intro s _ _
    have hh : InnerProductSpace.HarmonicOnNhd f (Metric.closedBall z |s|) := by
      intro w _
      exact ((Complex.differentiable_exp (𝕜 := ℂ)).analyticAt w).harmonicAt_re
    rw [hh.circleAverage_eq]
  · intro h
    have hf := h (0, 0, 0) (0, 1, 0)
    have he : {t : ℝ | (0, 0, 0) + t • ((0, 1, 0) : ℝ × ℝ × ℝ) ∈ graph f} =
        {t | Real.cos t = 0} := by
      ext t
      simp [graph, f, Complex.exp_re, eq_comm]
    rw [he] at hf
    have hi : interior {t : ℝ | Real.cos t = 0} = ∅ := by
      by_contra hn
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hn
      have hzero : Real.cos x = 0 := interior_subset (s := {t : ℝ | Real.cos t = 0}) hx
      have hd : HasDerivAt Real.cos 0 x := by
        apply (hasDerivAt_const x (c := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [isOpen_interior.mem_nhds hx] with y hy
        exact interior_subset (s := {t : ℝ | Real.cos t = 0}) hy
      have hs := hd.unique (Real.hasDerivAt_cos x)
      nlinarith [Real.sin_sq_add_cos_sq x]
    have hinj : Function.Injective (fun n : ℕ => (n : ℝ) * Real.pi + Real.pi / 2) := by
      intro n m hnm
      exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero (add_right_cancel hnm))
    have hmem : ∀ n : ℕ, (n : ℝ) * Real.pi + Real.pi / 2 ∈ frontier {t : ℝ | Real.cos t = 0} := by
      intro n
      rw [frontier, hi, sdiff_empty]
      apply subset_closure
      change Real.cos ((n : ℝ) * Real.pi + Real.pi / 2) = 0
      simp [Real.cos_add, Real.sin_nat_mul_pi]
    exact (Set.infinite_range_of_injective hinj) (hf.subset (Set.range_subset_iff.mpr hmem))
