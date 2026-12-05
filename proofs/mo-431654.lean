import OMAStatements.S_mo_431654
import Mathlib

namespace MO431654

open OMA.S_mo_431654

def S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

def B1 : GL (Fin 2) ℚ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def B2 : GL (Fin 2) ℚ :=
  ⟨!![1, 1; 1, -1], !![1/2, 1/2; 1/2, -1/2], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩

lemma vec_eq {x y : Fin 2 → ℚ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i; fin_cases i
  exacts [h0, h1]

lemma B1_mem : B1 ∈ G S := by
  show lat _ = lat _
  ext x
  constructor <;> rintro ⟨v, rfl⟩ <;> refine ⟨![-(v 0), v 0 + v 1], ?_⟩ <;> apply vec_eq <;>
    simp [B1, S, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

lemma B2_mem : B2 ∈ G S := by
  show lat _ = lat _
  ext x
  constructor <;> rintro ⟨v, rfl⟩ <;> refine ⟨![v 0, -(v 1)], ?_⟩ <;> apply vec_eq <;>
    simp [B2, S, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

lemma prod_not_mem : B1 * B2 ∉ G S := by
  intro h
  have h' : lat (S.map (Int.cast : ℤ → ℚ) * ((B1 * B2 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) =
      lat ((B1 * B2 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := h
  have hx : (![1, 2] : Fin 2 → ℚ) ∈
      lat (S.map (Int.cast : ℤ → ℚ) * ((B1 * B2 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) := by
    refine ⟨![1, 0], ?_⟩
    apply vec_eq <;>
      simp [B1, B2, S, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num
  rw [h'] at hx
  obtain ⟨v, hv⟩ := hx
  have h0 := congrFun hv 0
  simp [B1, B2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] at h0
  have h2 : (2 : ℚ) * (v 0 : ℚ) = 1 := by linarith
  have h3 : (2 : ℤ) * v 0 = 1 := by exact_mod_cast h2
  omega

end MO431654

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431654.main) := by
  intro h
  obtain ⟨H, hH⟩ := h 2 MO431654.S (by
    simp [MO431654.S, Matrix.det_fin_two]) ⟨2, by norm_num, by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [MO431654.S, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have h3 := H.mul_mem (hH ▸ MO431654.B1_mem : MO431654.B1 ∈ (H : Set _)) (hH ▸ MO431654.B2_mem : MO431654.B2 ∈ (H : Set _))
  rw [← SetLike.mem_coe, hH] at h3
  exact MO431654.prod_not_mem h3
