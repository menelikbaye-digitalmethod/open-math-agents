import OMAStatements.S_mo_2234
import Mathlib

namespace MO2234

open OMA.S_mo_2234 Matrix

noncomputable def X0 : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 0, 1; 0, 0]
noncomputable def y0 : Fin 3 → ℝ := ![0, 1, 0]

lemma gramC : (XC X0 {0})ᵀ * XC X0 {0} = 1 := by
  ext a b
  have ha : a.val = 0 := Finset.mem_singleton.mp a.2
  have hb : b.val = 0 := Finset.mem_singleton.mp b.2
  have hab : a = b := Subtype.ext (ha.trans hb.symm)
  subst hab
  simp [Matrix.mul_apply, XC, X0, Fin.sum_univ_three, ha]

lemma HC : H X0 {0} = !![1, 0, 0; 0, 0, 0; 0, 0, 0] := by
  unfold H
  rw [gramC, inv_one, Matrix.mul_one]
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, XC]
  rw [Finset.sum_coe_sort ({0} : Finset (Fin 2)) (fun c => X0 i c * X0 k c)]
  rw [Finset.sum_singleton]
  fin_cases i <;> fin_cases k <;> simp [X0]

lemma oneHC : (1 - H X0 {0}) = !![0, 0, 0; 0, 1, 0; 0, 0, 1] := by
  rw [HC]
  ext i k
  fin_cases i <;> fin_cases k <;> simp

lemma RSSC : RSS X0 y0 {0} = 1 := by
  unfold RSS
  rw [oneHC]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, y0]

lemma Mt : (!![0, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
    !![0, 0, 0; 0, 1, 0; 0, 0, 1] := by
  ext i k; fin_cases i <;> fin_cases k <;> rfl

lemma Vval : V X0 y0 {0} 1 = ![0, 1/2, 0] := by
  unfold V
  simp only
  rw [oneHC, Mt, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have e1 : (!![0, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y0 = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, y0]
  have e2 : (!![0, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 1, 0] =
      ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have e3 : Matrix.vecMulVec (fun i => X0 i 1) (fun i => X0 i 1) *ᵥ ![0, 1, 0] =
      ![1, 1, 0] := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecMulVec_apply, X0]
  have e4 : (!![0, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 1, 0] =
      ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have e5 : dotProduct (fun i => X0 i 1) (fun i => X0 i 1) = 2 := by
    simp [dotProduct, Fin.sum_univ_three, X0]; norm_num
  rw [e1, e2, e3, e4, e5]
  ext i; fin_cases i <;> simp

lemma RSSD : RSS X0 y0 (insert 1 {0}) = 0 ∨ RSS X0 y0 (insert 1 {0}) = 1 := by
  set D : Finset (Fin 2) := insert 1 {0} with hD
  set A := XC X0 D
  by_cases hu : IsUnit ((Aᵀ * A).det)
  · left
    let w : Fin 2 → ℝ := ![-1, 1]
    let v : D → ℝ := fun c => w c
    have hy : A.mulVec v = y0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, A, XC, v]
      rw [Finset.sum_coe_sort D (fun c => X0 i c * w c)]
      rw [hD, Finset.sum_insert (by decide), Finset.sum_singleton]
      fin_cases i <;> simp [X0, y0, w]
    have hHA : H X0 D * A = A := by
      unfold H
      change A * (Aᵀ * A)⁻¹ * Aᵀ * A = A
      rw [Matrix.mul_assoc (A * (Aᵀ * A)⁻¹), Matrix.mul_assoc A,
        Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    have h0 : (1 - H X0 D).mulVec y0 = 0 := by
      rw [← hy, Matrix.mulVec_mulVec, Matrix.sub_mul, hHA, Matrix.one_mul, sub_self,
        Matrix.zero_mulVec]
    unfold RSS
    rw [h0, dotProduct_zero]
  · right
    have hH : H X0 D = 0 := by
      unfold H
      change A * (Aᵀ * A)⁻¹ * Aᵀ = 0
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hu]
      simp
    unfold RSS
    rw [hH, sub_zero, Matrix.one_mulVec]
    simp [dotProduct, Fin.sum_univ_three, y0]

theorem disproof : ¬ (type_of% @OMA.S_mo_2234.main) := by
  intro h
  have hli : LinearIndependent ℝ X0ᵀ := by
    have hX : X0ᵀ = ![X0ᵀ 0, X0ᵀ 1] := by
      ext a b; fin_cases a <;> rfl
    rw [hX, LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    simp [X0] at h0 h1
    constructor <;> linarith
  have key := h 3 2 X0 y0 (by norm_num) hli {0} 1 (by decide) (by
    intro j' hj'
    have : j' = 1 := by
      fin_cases j'
      · simp at hj'
      · rfl
    subst this; exact le_rfl)
  rw [RSSC, Vval] at key
  simp [dotProduct, Fin.sum_univ_three] at key
  rcases RSSD with h1 | h1 <;> rw [h1] at key <;> norm_num at key

end MO2234

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_2234.main) := MO2234.disproof
