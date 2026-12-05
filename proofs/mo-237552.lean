import OMAStatements.S_mo_237552
import Mathlib

open OMA.S_mo_237552 Complex

namespace OMA.Am59c

lemma theta_eq (t : ℝ) : (Theta t : ℂ) = jacobiTheta (I * (t : ℂ)) := by
  unfold Theta jacobiTheta
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  have : (I : ℂ) * I = -1 := I_mul_I
  linear_combination (-(Real.pi : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) * this

end OMA.Am59c

theorem OMA.solution : type_of% @OMA.S_mo_237552.main := by
  intro t ht
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  refine ⟨?_, ?_⟩
  · have htpos : (0 : ℝ) < 1 / t := by positivity
    let τ : UpperHalfPlane := ⟨I * (t : ℂ), hτ⟩
    have h1 := jacobiTheta_S_smul τ
    have h2 : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = I * ((1 / t : ℝ) : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul]
      simp only [UpperHalfPlane.coe_mk, τ]
      have hI : (I : ℂ) ≠ 0 := I_ne_zero
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast
      field_simp
      linear_combination (-1 : ℂ) * I_mul_I
    have h3 : (-I * (τ : ℂ)) = (t : ℂ) := by
      simp only [τ, UpperHalfPlane.coe_mk]
      linear_combination (-(t : ℂ)) * I_mul_I
    rw [h2, h3] at h1
    have h4 : (t : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt t : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
      push_cast
      rfl
    rw [h4] at h1
    have h5 : jacobiTheta (I * ((1 / t : ℝ) : ℂ)) = ((Theta (1 / t) : ℝ) : ℂ) :=
      (OMA.Am59c.theta_eq (1 / t)).symm
    have h6 : jacobiTheta τ = (Theta t : ℂ) := (OMA.Am59c.theta_eq t).symm
    rw [h5, h6] at h1
    exact_mod_cast h1
  · have h := hasSum_nat_jacobiTheta hτ
    rw [← OMA.Am59c.theta_eq] at h
    have h2 : HasSum (fun n : ℕ => ((Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) : ℝ) : ℂ))
        (((Theta t - 1) / 2 : ℝ) : ℂ) := by
      convert h using 1
      · funext n
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        have : (I : ℂ) * I = -1 := I_mul_I
        linear_combination (-(Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * (t : ℂ)) * this
      · push_cast; ring
    exact (Complex.hasSum_ofReal.1 h2).tsum_eq
