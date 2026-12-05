import OMAStatements.S_mo_335458
import Mathlib

namespace MO335458
open OMA.S_mo_335458 Matrix

noncomputable def ω : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

noncomputable def d : Fin 2 → ℂ := ![ω, star ω]

lemma d_mem : diagonal d ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> apply Complex.ext <;> simp [d, ω] <;> nlinarith [hs]
  · rw [det_diagonal, Fin.prod_univ_two]
    apply Complex.ext <;> simp [d, ω] <;> nlinarith [hs]

noncomputable def g : specialUnitaryGroup (Fin 2) ℂ := ⟨diagonal d, d_mem⟩

def toSuM (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨0, v 0⟩, ⟨v 1, v 2⟩; ⟨-v 1, v 2⟩, ⟨0, -v 0⟩]

lemma toSuM_mem (v : Fin 3 → ℝ) : toSuM v ∈ su 2 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [toSuM]
  · rw [trace_fin_two]
    apply Complex.ext <;> simp [toSuM]

def ofSu (X : su 2) : Fin 3 → ℝ :=
  ![((X : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im, ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re,
    ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im]

noncomputable def e : (Fin 3 → ℝ) ≃ₗ[ℝ] su 2 where
  toFun v := ⟨toSuM v, toSuM_mem v⟩
  invFun := ofSu
  map_add' v w := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [toSuM] <;> ring
  map_smul' c v := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [toSuM]
  left_inv v := by
    funext i
    fin_cases i <;> simp [ofSu, toSuM]
  right_inv X := by
    obtain ⟨X, h1, h2⟩ := X
    apply Subtype.ext
    have e00 := congrFun (congrFun h1 0) 0
    have e01 := congrFun (congrFun h1 1) 0
    rw [trace_fin_two] at h2
    simp only [conjTranspose_apply, Matrix.neg_apply, RCLike.star_def] at e00 e01
    have r00 := congrArg Complex.re e00
    have r01 := congrArg Complex.re e01
    have i01 := congrArg Complex.im e01
    have r2 := congrArg Complex.re h2
    have i2 := congrArg Complex.im h2
    simp at r00 r01 i01 r2 i2
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [ofSu, toSuM] <;> linarith

theorem solution : type_of% @OMA.S_mo_335458.main := by
  refine ⟨2, le_refl _, g, ⟨d, rfl, ?_⟩, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [d, ω, Complex.ext_iff] <;>
      nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  · unfold adChar
    rw [← LinearMap.trace_conj' (Ad g) e.symm,
      LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3)), trace_fin_three]
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    show ofSu (Ad g ⟨toSuM _, _⟩) 0 + ofSu (Ad g ⟨toSuM _, _⟩) 1 +
      ofSu (Ad g ⟨toSuM _, _⟩) 2 = 0
    simp [ofSu, Ad, g, toSuM, star_eq_conjTranspose, diagonal_conjTranspose, d, ω]
    ring_nf
    nlinarith [hs]

end MO335458

theorem OMA.solution : type_of% @OMA.S_mo_335458.main := MO335458.solution
