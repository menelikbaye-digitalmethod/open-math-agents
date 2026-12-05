import OMAStatements.S_mo_361272
import Mathlib

open scoped ComplexOrder Matrix
open OMA.S_mo_361272 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361272.main) := by
  intro h
  let F : Matrix (Fin 3) (Fin 3) ℂ := !![3, 0, 0; 0, 3, 0; 2, 2, 1]
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![9, 0, 6; 0, 9, 6; 6, 6, 9]
  have hM : F * Fᴴ = A := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [F, A, Matrix.mul_apply, Fin.sum_univ_succ, map_ofNat]
  have ⟨X, hX, hE⟩ : F * Fᴴ ∈ psdSquared 3 := h 3 ▸
    ⟨Matrix.posSemidef_self_mul_conjTranspose F, fun i j => by rw [hM]; fin_cases i <;> fin_cases j <;> norm_num [A]⟩
  rw [hM] at hE
  have he (i j) : X i j * star (X i j) = A i j := (congrFun (congrFun hE i) j).symm
  have hd (i) : X i i = 3 := by
    have hs := he i i
    rw [show A i i = 3 ^ 2 by fin_cases i <;> norm_num [A], hX.isHermitian.apply i i, ← sq] at hs
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 hs).resolve_right fun hm => ?_
    have hn : 0 ≤ X i i := hX.diag_nonneg
    rw [hm] at hn; norm_num [Complex.nonneg_iff] at hn
  have h01 : X 0 1 = 0 := by simpa [A] using he 0 1
  have hp := hX.det_nonneg
  have hdet : X.det = -9 := by
    rw [Matrix.det_fin_three, hd 0, hd 1, hd 2, h01,
      show X 1 0 = 0 by simpa [h01] using (hX.isHermitian.apply 1 0).symm,
      (hX.isHermitian.apply 2 0).symm, (hX.isHermitian.apply 2 1).symm]
    linear_combination -3 * (by simpa [A] using he 0 2 : X 0 2 * star (X 0 2) = 6) - 3 * (by simpa [A] using he 1 2 : X 1 2 * star (X 1 2) = 6)
  rw [hdet] at hp; norm_num [Complex.nonneg_iff] at hp
