import OMAStatements.S_mo_308460
import Mathlib
open OMA.S_mo_308460 Filter Topology
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308460.main) := by
  intro h
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let a : ℝ → ℝ := fun x => 1 + b x * x ^ 2
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (b.contDiff.mul (contDiff_id.pow 2))
  have hp : ∀ x, 0 < a x := by
    intro x
    change 0 < 1 + b x * x ^ 2
    have hb : 0 ≤ b x := b.nonneg
    positivity
  have hz : ∀ x : ℝ, 2 < x → deriv (deriv a) x = 0 := by
    intro x hx
    have he : a =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      have ho : b.rOut ≤ dist t 0 := by
        simpa [b, Real.dist_eq, abs_of_pos (by linarith : 0 < t)] using ht.le
      simp [a, b.zero_of_le_dist ho]
    simpa [deriv_const'] using he.deriv.deriv.eq_of_nhds
  have hl : ∃ (p : ℝ × ℝ) (U : Set (ℝ × ℝ)), IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, gauss a q = 0 := by
    refine ⟨(3, 0), Prod.fst ⁻¹' Set.Ioi 2, isOpen_Ioi.preimage continuous_fst, by norm_num, ?_⟩
    intro q hq
    simp [gauss, hz q.1 hq]
  have he : a =ᶠ[𝓝 0] fun x => 1 + x ^ 2 := by
    filter_upwards [b.eventuallyEq_one] with x hx
    change b x = 1 at hx
    simp [a, hx]
  have hd : deriv (fun x : ℝ => 1 + x ^ 2) = fun x => 2 * x := by
    funext x
    simpa using ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)).deriv
  have hd2 := he.deriv.deriv.eq_of_nhds
  rw [hd] at hd2
  have hc := h a ha hp hl (0, 0)
  have hd3 : deriv (fun x : ℝ => 2 * x) 0 = 2 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).deriv
  rw [hd3] at hd2
  change -deriv (deriv a) 0 / a 0 = 0 at hc
  rw [hd2] at hc
  exact (div_ne_zero (by norm_num : -(2 : ℝ) ≠ 0) (hp 0).ne') hc
