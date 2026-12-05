import OMAStatements.S_mo_442520
import Mathlib

open Set Function Complex Metric

private lemma noReal (K : Set ℂ) (hb : Bornology.IsBounded K)
    (hm : MapsTo Complex.exp K K) (x : ℝ) : (x : ℂ) ∉ K := by
  intro hx
  obtain ⟨b, hb⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hb
  obtain ⟨n, hn⟩ := exists_nat_gt (b - x)
  have h (k : ℕ) : x + k ≤ Real.exp^[k] x := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply']; push_cast; linarith [Real.add_one_le_exp (Real.exp^[k] x)]
  have mem (k : ℕ) : ((Real.exp^[k] x : ℝ) : ℂ) ∈ K := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [iterate_succ_apply', Complex.ofReal_exp]; exact hm ih
  have := hb (mem n)
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
  linarith [h n, le_abs_self (Real.exp^[n] x)]

theorem OMA.solution : type_of% @OMA.S_mo_442520.main := by
  rintro ⟨D, f, ho, hb, hc, hj, ha, hn, hf, hm, he⟩
  have hk := hm.closure Complex.continuous_exp
  have hr := noReal (closure D) hb.closure hk
  obtain ⟨z, hz⟩ := hc.nonempty
  have hcomp := (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hb.closure⟩ : IsCompact (closure D))
  have nz : ∀ w ∈ closure D, w.im ≠ 0 := by
    intro w hw heq
    apply hr w.re
    convert hw using 1
    exact Complex.ext (by simp) (by simpa using heq.symm)
  let g (w : ℂ) := |Real.sin w.im| / |w.im|
  have cg : ContinuousOn g (closure D) := ((Real.continuous_sin.comp Complex.continuous_im).abs.continuousOn).div Complex.continuous_im.abs.continuousOn (fun w hw => abs_ne_zero.mpr (nz w hw))
  obtain ⟨a, ham, hmax⟩ := hcomp.exists_isMaxOn ⟨z, subset_closure hz⟩ cg
  obtain ⟨c, hcm, hmin⟩ := hcomp.exists_isMinOn ⟨z, subset_closure hz⟩ Complex.continuous_im.abs.continuousOn
  have hq : g a < 1 := (div_lt_one (abs_pos.mpr (nz a ham))).2 (Real.abs_sin_lt_abs (nz a ham))
  have q0 : 0 ≤ g a := div_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  obtain ⟨b, hb'⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hb
  have b0 : 0 < b := lt_of_le_of_lt dist_nonneg (hb' hz)
  have bd (n : ℕ) : ‖deriv (cexp^[n]) z‖ ≤ b / R := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (Complex.differentiable_exp.iterate n).diffContOnCl
    intro w hw
    simpa using le_of_lt (show dist (cexp^[n] w) 0 < b from hb' (hm.iterate n (hsub (sphere_subset_closedBall hw))))
  have est (n : ℕ) : |(cexp^[n] z).im| ≤ g a ^ n * ‖deriv (cexp^[n]) z‖ * |z.im| := by
    induction n with
    | zero => simp
    | succ n ih =>
      let w := cexp^[n] z
      have hw := subset_closure (hm.iterate n hz)
      have hs : |Real.sin w.im| ≤ g a * |w.im| := (div_le_iff₀ (abs_pos.mpr (nz w hw))).mp (hmax hw)
      rw [iterate_succ_apply', iterate_succ', deriv_comp z Complex.differentiable_exp.differentiableAt (Complex.differentiable_exp.iterate n).differentiableAt, Complex.deriv_exp, norm_mul, Complex.norm_exp, Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _), pow_succ]
      calc
        _ ≤ Real.exp w.re * (g a * |w.im|) := by gcongr
        _ ≤ Real.exp w.re * (g a * (g a ^ n * ‖deriv (cexp^[n]) z‖ * |z.im|)) := by gcongr
        _ = _ := by dsimp [w]; ring
  have cp := abs_pos.mpr (nz c hcm)
  have zp := abs_pos.mpr (nz z (subset_closure hz))
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (div_pos cp (mul_pos (div_pos b0 hR) zp)) hq
  have h1 := (lt_div_iff₀ (mul_pos (div_pos b0 hR) zp)).mp hn'
  have h2 : |c.im| ≤ |(cexp^[n] z).im| := hmin (subset_closure (hm.iterate n hz))
  have h3 := est n
  have h4 : g a ^ n * ‖deriv (cexp^[n]) z‖ * |z.im| ≤ g a ^ n * (b / R) * |z.im| := by gcongr; exact bd n
  linarith only [h1,h2,h3,h4]
