import OMAStatements.S_mo_438749
import Mathlib

open OMA.S_mo_438749 Set Filter
open scoped Topology

private theorem half_square {x : ℝ} (hx : 0 < x) :
    ((besselK (1/2) x)⁻¹)^2 = (2 / Real.pi) * x * Real.exp (2*x) := by
  have he : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
  have hs : Real.sqrt (x / 2) ^ 2 = x / 2 := Real.sq_sqrt (by positivity)
  have hp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hi : besselK (1/2) x = Real.sqrt Real.pi * Real.sqrt (x/2) * (Real.exp (-x) / x) := by
    unfold besselK
    rw [show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.Gamma_one, div_one,
      ← Real.sqrt_eq_rpow (x / 2), show (1/2 : ℝ) - 1/2 = 0 by norm_num]
    simp only [Real.rpow_zero, mul_one]
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hx)]
    ring
  have hex : Real.exp (2*x) = (Real.exp (-x) ^ 2)⁻¹ := by
    calc
      Real.exp (2*x) = Real.exp (-((-x) + (-x))) := by congr 1; ring
      _ = (Real.exp (-x) ^ 2)⁻¹ := by rw [Real.exp_neg, Real.exp_add, pow_two]
  rw [hi, inv_pow, mul_pow, mul_pow, div_pow, hs, hp, hex]
  field_simp [hx.ne', Real.pi_ne_zero, he]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438749.main) := by
  intro h
  have hn : ∀ k : ℤ, (1/2 : ℝ) ≠ (k : ℝ) := by
    intro k hk
    have hc : ((2*k : ℤ) : ℝ) = 1 := by push_cast; linarith
    have hh : (2*k : ℤ) = 1 := by exact_mod_cast hc
    omega
  obtain ⟨f, a, r, hf, heq⟩ := h (1/2) (by norm_num) hn
  have hd := hf.analyticAt.differentiableAt
  let g : ℝ → ℝ := fun x => (2 / Real.pi) * x * Real.exp (2*x)
  have hg : HasDerivAt g (2 / Real.pi) 0 := by
    have ht : HasDerivAt (fun x : ℝ => (2 / Real.pi) * x * Real.exp (2*x))
        ((2 / Real.pi) * 1 * Real.exp (2*0) + (2 / Real.pi) * 0 * (Real.exp (2*0) * (2*1))) 0 :=
      (((hasDerivAt_id (0:ℝ)).const_mul (2 / Real.pi)).mul
        (((hasDerivAt_id (0:ℝ)).const_mul 2).exp))
    simpa [g] using ht
  have hev : (fun x => f x ^ 2) =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [nhdsWithin_le_nhds (Metric.eball_mem_nhds (0:ℝ) hf.r_pos), self_mem_nhdsWithin] with x hx hx'
    rw [heq x hx' hx, half_square hx']
  have hfs : HasDerivAt (fun x => f x ^ 2) (2 * f 0 * deriv f 0) 0 := by
    have hfun : (fun x => f x ^ 2) = f * f := by
      funext x
      simp [pow_two]
    rw [hfun, show 2 * f 0 * deriv f 0 = deriv f 0 * f 0 + f 0 * deriv f 0 by ring]
    exact hd.hasDerivAt.mul hd.hasDerivAt
  have hf0 : f 0 = 0 := by
    have hlim := hfs.continuousAt.continuousWithinAt (s := Ioi (0:ℝ))
    have hlim' := hg.continuousAt.continuousWithinAt (s := Ioi (0:ℝ))
    have hz : f 0 ^ 2 = g 0 := tendsto_nhds_unique hlim (hlim'.congr' hev.symm)
    simpa [g] using hz
  have hzero : HasDerivWithinAt g 0 (Ioi (0:ℝ)) 0 := by
    have hv : HasDerivWithinAt (fun x => f x ^ 2) 0 (Ioi (0:ℝ)) 0 := by
      simpa [hf0] using hfs.hasDerivWithinAt (s := Ioi (0:ℝ))
    exact hv.congr_of_eventuallyEq hev.symm (by simp [g, hf0])
  have hu : UniqueDiffWithinAt ℝ (Ioi (0:ℝ)) 0 := uniqueDiffWithinAt_Ioi 0
  have hz := (hzero.derivWithin hu).symm.trans (hg.hasDerivWithinAt.derivWithin hu)
  exact (ne_of_gt (div_pos (by norm_num) Real.pi_pos)) hz.symm
