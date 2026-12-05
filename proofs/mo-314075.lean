import OMAStatements.S_mo_314075
import Mathlib

open OMA.S_mo_314075

theorem OMA.solution : type_of% @OMA.S_mo_314075.main := by
  intro m hbar hm hh
  let a : ℝ := hbar^2 / (4*m^2)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨fun z => z.2 0 * z.2 0 + a * (z.1 2 * z.1 2),
    fun z => (2*a) * (z.2 0 * z.1 3 - z.2 1 * z.1 2), ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro z
    exact add_nonneg (mul_self_nonneg _) (mul_nonneg ha.le (mul_self_nonneg _))
  · refine ⟨(0,0), (0,fun _ => 1), ?_⟩
    norm_num
  · intro U hR hP x t
    obtain ⟨hv, hb, h1, h2, h3, h4⟩ := hR x t
    have hp := ((hv.mul hv).add ((hb.mul hb).const_mul a)).deriv
    have hj := (((h1.mul h4).sub (h2.mul h3)).const_mul (2*a)).deriv
    calc
      _ = _ := congrArg₂ (· + ·) hp hj
      _ = 0 := by rw [hP]; dsimp [a]; ring
