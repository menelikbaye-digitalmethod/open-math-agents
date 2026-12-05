import OMAStatements.S_mo_426220
import Mathlib

open Matrix OMA.S_mo_426220
open scoped Kronecker

namespace OMA.P_mo_426220

def A : Fin 2 → Mat 3 :=
  ![!![0, 1, 0; 0, 0, 1; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, -1, 0]]

lemma cube_zero (X : Fin 2 → Mat 1) : tensorSum A X ^ 3 = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst a
  subst b
  fin_cases i <;> fin_cases j <;>
    simp [tensorSum, A, Matrix.mul_apply, pow_succ,
      Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring_nf <;> simp

lemma phi_nonnilpotent : ¬ IsNilpotent (phi A) := by
  let s : ℂ := (Real.sqrt 2 : ℝ)
  let V : Mat 3 := diagonal ![1, s, 1]
  have hsreal : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : s * s = 2 := by
    change ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2
    rw [pow_two] at hsreal
    exact_mod_cast hsreal
  have hs : s ≠ 0 := by
    intro h
    rw [h] at hsq
    norm_num at hsq
  have hV : V ≠ 0 := by
    intro h
    have h₀ := congrArg (fun M : Mat 3 => M 0 0) h
    norm_num [V] at h₀
  have hstep : phi A V = s • V := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [phi, A, V, LinearMap.sum_apply, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, smul_eq_mul, hsq]
  have hev : (phi A).HasEigenvector s V := ⟨Module.End.mem_eigenspace_iff.mpr hstep, hV⟩
  rintro ⟨k, hk⟩
  have h := hev.pow_apply k
  rw [hk] at h
  exact (smul_ne_zero (pow_ne_zero k hs) hV) (by simpa using h.symm)

end OMA.P_mo_426220

open OMA.P_mo_426220

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426220.main) := by
  intro h
  obtain ⟨X, _, hx⟩ := h 3 1 2 A (by decide) (by decide) phi_nonnilpotent
  have hrad := spectrum.spectralRadius_pow_le (𝕜 := ℂ) (tensorSum A X) 3 (by decide)
  rw [cube_zero, spectrum.spectralRadius_zero] at hrad
  have hzero : spectralRadius ℂ (tensorSum A X) = 0 := by
    by_contra hne
    exact (pow_ne_zero 3 hne) (le_antisymm hrad bot_le)
  rw [hzero] at hx
  norm_num at hx
