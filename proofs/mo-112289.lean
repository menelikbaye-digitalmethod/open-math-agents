import OMAStatements.S_mo_112289
import Mathlib

namespace OMA.W112289

noncomputable def A0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

noncomputable def B0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I - 1; 0, Complex.I]

lemma A0_pow : A0 ^ 4 = 1 := by
  have h2 : A0 * A0 = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A0, Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : A0 ^ 4 = (A0 * A0) * (A0 * A0) := by noncomm_ring
  rw [h4, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma B0_pow : B0 ^ 4 = 1 := by
  have h2 : B0 * B0 = !![1, -2; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B0, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    simp
    ring
  have h4 : B0 ^ 4 = (B0 * B0) * (B0 * B0) := by noncomm_ring
  rw [h4, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma diag_one : OMA.S_mo_112289.IsDiagonalizable (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨1, by simp, by simp [Matrix.isDiag_one]⟩

lemma diag_A0 : OMA.S_mo_112289.IsDiagonalizable A0 := by
  refine ⟨1, by simp, ?_⟩
  simp only [inv_one, one_mul, mul_one]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [A0] at hij ⊢

lemma diag_B0 : OMA.S_mo_112289.IsDiagonalizable B0 := by
  have hinv : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, -1; 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two], ?_⟩
  rw [hinv]
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [B0, Matrix.mul_apply, Fin.sum_univ_two] at hij ⊢
  ring

lemma f2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide

lemma mono_diag (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : OMA.S_mo_112289.IsMonomial M)
    (ht : M.trace ≠ 0) : ∃ d : Fin 2 → ℂ, M = Matrix.diagonal d := by
  obtain ⟨d, σ, rfl⟩ := hM
  refine ⟨d, ?_⟩
  have h0 : σ 0 = 0 := by
    by_contra h
    have h01 : σ 0 = 1 := by
      exact (f2 (σ 0)).resolve_left h
    have h10 : σ 1 = 0 := by
      rcases f2 (σ 1) with h1 | h1
      · exact h1
      · exact absurd (σ.injective (h01.trans h1.symm)) (by decide)
    apply ht
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, h01, h10]
  have h1 : σ 1 = 1 := by
    rcases f2 (σ 1) with h1 | h1
    · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
    · exact h1
  have hσ : σ = 1 := by
    ext i
    fin_cases i
    · simp [h0]
    · simp [h1]
  rw [hσ]
  simp

lemma trace_conj (C M : Matrix (Fin 2) (Fin 2) ℂ) (hC : IsUnit C.det) :
    (C⁻¹ * M * C).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv C hC, one_mul]

lemma not_comm : A0 * B0 ≠ B0 * A0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [A0, B0, Matrix.mul_apply, Fin.sum_univ_two] at this
  have h2 := congrArg Complex.im this
  simp at h2
  norm_num at h2

end OMA.W112289

open OMA.W112289 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112289.main) := by
  intro h
  obtain ⟨C, hC, hmon⟩ := h 2 Bool (fun b => if b then A0 else B0)
    (fun b => by cases b <;> simp [diag_A0, diag_B0])
    ⟨fun _ => 4, fun _ => by norm_num,
      fun b => by cases b <;> simp [A0_pow, B0_pow, diag_one],
      fun a b => by cases a <;> cases b <;> simp [A0_pow, B0_pow]⟩
  have hA := hmon true
  have hB := hmon false
  simp only [if_true, Bool.false_eq_true, if_false] at hA hB
  obtain ⟨d1, h1⟩ := mono_diag _ hA (by
    rw [trace_conj _ _ hC]
    simp [A0, Matrix.trace, Fin.sum_univ_two]
    intro h
    have h2 := congrArg Complex.re h
    simp at h2)
  obtain ⟨d2, h2⟩ := mono_diag _ hB (by
    rw [trace_conj _ _ hC]
    simp [B0, Matrix.trace, Fin.sum_univ_two]
    intro h
    have h2 := congrArg Complex.re h
    simp at h2)
  have hcomm : (C⁻¹ * A0 * C) * (C⁻¹ * B0 * C) = (C⁻¹ * B0 * C) * (C⁻¹ * A0 * C) := by
    rw [h1, h2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    ring
  have hCC : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC
  apply not_comm
  have e1 : A0 * B0 = C * ((C⁻¹ * A0 * C) * (C⁻¹ * B0 * C)) * C⁻¹ := by
    calc A0 * B0 = (C * C⁻¹) * A0 * (C * C⁻¹) * B0 * (C * C⁻¹) := by rw [hCC]; simp
      _ = C * ((C⁻¹ * A0 * C) * (C⁻¹ * B0 * C)) * C⁻¹ := by simp only [Matrix.mul_assoc]
  have e2 : B0 * A0 = C * ((C⁻¹ * B0 * C) * (C⁻¹ * A0 * C)) * C⁻¹ := by
    calc B0 * A0 = (C * C⁻¹) * B0 * (C * C⁻¹) * A0 * (C * C⁻¹) := by rw [hCC]; simp
      _ = C * ((C⁻¹ * B0 * C) * (C⁻¹ * A0 * C)) * C⁻¹ := by simp only [Matrix.mul_assoc]
  rw [e1, e2, hcomm]
