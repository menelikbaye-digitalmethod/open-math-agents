import OMAStatements.S_mo_267527
import Mathlib
open Real MeasureTheory OMA.S_mo_267527
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267527.main) := by
  intro h
  let b : ContDiffBump (0:ℝ) := ⟨π+1,π+2,by positivity,by linarith⟩
  let f := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hphi : StrictMono (fun n : ℕ => 2*n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    omega
  have ht : Filter.Tendsto (fun n : ℕ => term f (2*n)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (h f).tendsto_atTop_zero.comp hphi.tendsto_atTop
  have hp := Real.pi_pos
  have he (n : ℕ) : term f (2*n) ≥ 2/π := by
    let k : ℝ := ((2*n:ℕ):ℝ)+1
    have hk : 0 < k := by dsimp [k]; positivity
    have hi : (∫ x in (0:ℝ)..π, f x * sin (k*x)) = 2/k := by
      calc
        _ = ∫ x in (0:ℝ)..π, sin (x*k) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le hp.le] at hx
          have hb : b x = 1 := b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact le_trans hx.2 (by dsimp [b]; linarith))
          change b x * _ = _
          rw [hb, one_mul, mul_comm]
        _ = 2/k := by
          rw [intervalIntegral.integral_comp_mul_right _ hk.ne', integral_sin]
          have hc : Real.cos (π * (2*(n:ℝ))) = 1 := by
            rw [show π * (2*(n:ℝ)) = (n:ℝ) * (2*π) by ring, Real.cos_nat_mul_two_pi]
          simp [k, Nat.cast_mul, add_mul, mul_add, Real.cos_add_pi]
          rw [hc]
          ring
    unfold term
    change _ ≤ (√(2/π) * (∫ x in (0:ℝ)..π, f x * sin (k*x)))^2 * (1+k^2)
    rw [hi, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith [sq_nonneg k]
  have hc : (2/π : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds ht he
  exact (not_le_of_gt (show (0:ℝ) < 2/π by positivity)) hc
