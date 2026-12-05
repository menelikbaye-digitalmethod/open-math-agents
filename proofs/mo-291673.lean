import OMAStatements.S_mo_291673
import Mathlib

namespace MO291673

open Matrix

lemma inv_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) {w b : Fin n → ℝ}
    (h : M *ᵥ w = b) : M⁻¹ *ᵥ b = w := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM),
    Matrix.one_mulVec]

theorem disproof : ¬ (type_of% @OMA.S_mo_291673.main) := by
  intro h
  obtain ⟨C, hC⟩ := h (fun s t => (1 + s * t) / 2)
    (fun s t hs ht => by
      obtain ⟨hs0, hs1⟩ := hs
      obtain ⟨ht0, ht1⟩ := ht
      refine ⟨by ring, ?_, ?_⟩ <;> nlinarith [mul_nonneg hs0 ht0, mul_le_one₀ hs1 ht0 ht1])
    (fun n xs c _ => by
      have : ∑ i, ∑ j, c i * c j * ((1 + xs i * xs j) / 2) =
          ((∑ i, c i) ^ 2 + (∑ i, c i * xs i) ^ 2) / 2 := by
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
          Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [this]; positivity)
  set e : ℝ := 1 / (11 * (|C| + 1)) with he_def
  have hC1 : 0 < |C| + 1 := by positivity
  have he : 0 < e := by positivity
  have hee : (|C| + 1) * e = 1 / 11 := by rw [he_def]; field_simp
  have he1 : e ≤ 1 := by nlinarith [abs_nonneg C]
  have hCe : C * e < 2 / 11 := by nlinarith [le_abs_self C]
  have hdetK : (Matrix.of fun i j : Fin 2 => (1 + ![0, e] i * ![0, e] j) / 2).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp; ring_nf; positivity
  have hdetM : (Matrix.of (fun i j : Fin 2 => (1 + ![0, e] i * ![0, e] j) / 2) +
      e • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp; ring_nf; positivity
  have hw : (Matrix.of fun i j : Fin 2 => (1 + ![0, e] i * ![0, e] j) / 2) *ᵥ
      ![(e - 1) / e, 1 / e] = fun i => (1 + 1 * ![0, e] i) / 2 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring
  have hD : 0 < 2 * e ^ 2 + 5 * e + 4 := by positivity
  have hv : (Matrix.of (fun i j : Fin 2 => (1 + ![0, e] i * ![0, e] j) / 2) +
      e • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
      ![(e + 1) / (2 * e ^ 2 + 5 * e + 4), (2 * e + 3) / (2 * e ^ 2 + 5 * e + 4)] =
      fun i => (1 + 1 * ![0, e] i) / 2 := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply] <;>
      field_simp <;> ring
  have h5 := hC 2 ![0, e] 1 e (by intro i; fin_cases i <;> simp <;> constructor <;> linarith)
    (by simp) he he1 hdetK
  have h6 : (1 + 1 * 1) / 2 - (fun i => (1 + 1 * ![0, e] i) / 2) ⬝ᵥ
      ((Matrix.of (fun i j : Fin 2 => (1 + ![0, e] i * ![0, e] j) / 2) +
        e • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ fun i => (1 + 1 * ![0, e] i) / 2) ≤
      ((1 + 1 * 1) / 2 - (fun i => (1 + 1 * ![0, e] i) / 2) ⬝ᵥ
        ((Matrix.of fun i j : Fin 2 => (1 + ![0, e] i * ![0, e] j) / 2)⁻¹ *ᵥ
          fun i => (1 + 1 * ![0, e] i) / 2)) + C * e := h5
  rw [inv_apply _ hdetM hv, inv_apply _ hdetK hw] at h6
  have hA : (1 + 1 * 1) / 2 - (fun i => (1 + 1 * ![0, e] i) / 2) ⬝ᵥ
      ![(e + 1) / (2 * e ^ 2 + 5 * e + 4), (2 * e + 3) / (2 * e ^ 2 + 5 * e + 4)] =
      (e ^ 2 + 2 * e + 2) / (2 * e ^ 2 + 5 * e + 4) := by
    simp [dotProduct, Fin.sum_univ_two]; field_simp; ring
  have hB : (1 + 1 * 1) / 2 - (fun i => (1 + 1 * ![0, e] i) / 2) ⬝ᵥ ![(e - 1) / e, 1 / e] = 0 := by
    simp [dotProduct, Fin.sum_univ_two]; field_simp; ring
  rw [hA, hB, zero_add] at h6
  have hA2 : 2 / 11 ≤ (e ^ 2 + 2 * e + 2) / (2 * e ^ 2 + 5 * e + 4) := by
    rw [div_le_div_iff₀ (by norm_num) hD]; nlinarith
  linarith

end MO291673

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291673.main) := MO291673.disproof
