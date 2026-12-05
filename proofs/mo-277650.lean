import OMAStatements.S_mo_277650
import Mathlib

namespace OMA.P277650

lemma beta_eq (x y : ℂ) (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y) =
      ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ((1 / 2 : ℂ) - (t : ℂ)) ^ (x - 1) * ((1 / 2 : ℂ) + (t : ℂ)) ^ (y - 1) := by
  have hg : Complex.Gamma (x + y) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using add_pos hx hy)
  have h1 := Complex.Gamma_mul_Gamma_eq_betaIntegral hx hy
  rw [h1, mul_div_cancel_left₀ _ hg]
  have h2 := intervalIntegral.integral_comp_add_right
    (fun s : ℝ => ((1 : ℂ) - (s : ℂ)) ^ (x - 1) * (s : ℂ) ^ (y - 1)) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (1 / 2 : ℝ)
  have e : (∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ((1 / 2 : ℂ) - (t : ℂ)) ^ (x - 1) * ((1 / 2 : ℂ) + (t : ℂ)) ^ (y - 1)) =
      ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((1 : ℂ) - ((t + 1 / 2 : ℝ) : ℂ)) ^ (x - 1) * ((t + 1 / 2 : ℝ) : ℂ) ^ (y - 1) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have a1 : (1 : ℂ) - ((t + 1 / 2 : ℝ) : ℂ) = 1 / 2 - (t : ℂ) := by push_cast; ring
    have a2 : ((t + 1 / 2 : ℝ) : ℂ) = 1 / 2 + (t : ℂ) := by push_cast; ring
    rw [a1, a2]
  rw [e, h2]
  have e2 : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
  have e3 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [e2, e3, ← Complex.betaIntegral_symm x y]
  unfold Complex.betaIntegral
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  show _ = _
  ring

end OMA.P277650

open OMA.S_mo_277650

theorem OMA.solution : type_of% @OMA.S_mo_277650.main := by
  refine ⟨OMA.P277650.beta_eq, ?_⟩
  intro x y z hx hy hz
  have hxy : 0 < (x + y).re := by simpa using add_pos hx hy
  rw [← OMA.P277650.beta_eq x y hx hy, ← OMA.P277650.beta_eq (x + y) z hxy hz]
  have g1 : Complex.Gamma (x + y) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hxy
  have g2 : Complex.Gamma (x + y + z) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using add_pos hxy hz)
  field_simp
