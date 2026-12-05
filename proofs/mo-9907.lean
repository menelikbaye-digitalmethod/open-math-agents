-- Credit: @zhibuzhibu
import OMAStatements.S_mo_9907
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

open Matrix Polynomial

namespace OMA.Work

open OMA.S_mo_9907

noncomputable abbrev Qfield : IntermediateField ℚ ℂ := ⊥

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def H : Mat := !![1, 1; 1, -1]

lemma entries_one : HasEntriesIn Qfield (1 : Mat) := by
  intro i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

lemma entries_H : HasEntriesIn Qfield H := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [H]

lemma unit_H : IsUnit H := by
  apply (Matrix.isUnit_iff_isUnit_det H).2
  norm_num [H, Matrix.det_fin_two, isUnit_iff_ne_zero]

lemma gram_H : Hᴴ * H = (2 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.ofNat_apply]

lemma diagonalizes_one : DiagonalizesOver Qfield (1 : Mat) (1 : Mat) := by
  refine ⟨entries_one, isUnit_one, fun _ => 1, ?_, ?_⟩
  · intro i
    exact IntermediateField.one_mem _
  · simp

lemma diagonalizes_H : DiagonalizesOver Qfield (1 : Mat) H := by
  refine ⟨entries_H, unit_H, fun _ => 1, ?_, ?_⟩
  · intro i
    exact IntermediateField.one_mem _
  · simp

lemma conjugation_Qfield (z : ℂ) (hz : z ∈ Qfield) : star z ∈ Qfield := by
  rcases IntermediateField.mem_bot.mp hz with ⟨q, hq⟩
  have hzq : z = (q : ℂ) := hq.symm
  rw [hzq, star_ratCast]
  exact IntermediateField.algebraMap_mem Qfield q

lemma normalization_one (E : IntermediateField ℚ ℂ) :
    normalizationField E (1 : Mat) = ⊥ := by
  apply le_antisymm _ bot_le
  change IntermediateField.adjoin E _ ≤ ⊥
  rw [IntermediateField.adjoin_le_iff]
  intro z hz
  have hz' : (z ^ 2 - 1) ^ 2 = 0 := by
    simpa [Polynomial.IsRoot, Matrix.charpoly_one] using hz
  have hzsq : z ^ 2 = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz')
  rcases sq_eq_one_iff.mp hzsq with hpos | hneg
  · rw [hpos]
    exact IntermediateField.one_mem _
  · rw [hneg]
    exact IntermediateField.neg_mem _ (IntermediateField.one_mem _)

lemma sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

lemma sqrt_two_mem : (Real.sqrt 2 : ℂ) ∈ normalizationField Qfield H := by
  apply IntermediateField.subset_adjoin
  change (Hᴴ * H).charpoly.IsRoot ((Real.sqrt 2 : ℂ) ^ 2)
  rw [gram_H, Matrix.charpoly_ofNat]
  simp [Polynomial.IsRoot, sqrt_two_sq]

lemma sqrt_two_not_bot :
    (Real.sqrt 2 : ℂ) ∉ (⊥ : IntermediateField Qfield ℂ) := by
  intro hs
  rcases IntermediateField.mem_bot.mp hs with ⟨q, hq⟩
  rcases IntermediateField.mem_bot.mp q.property with ⟨r, hr⟩
  apply irrational_sqrt_two.ne_rat r
  have hc : (r : ℂ) = (Real.sqrt 2 : ℂ) := hr.trans hq
  simpa using (congrArg Complex.re hc).symm

end OMA.Work

open OMA.S_mo_9907 OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_9907.main) := by
  intro h
  obtain ⟨L, hL⟩ := h Qfield Qfield
    (IntermediateField.botEquiv ℚ ℂ).symm.toLinearEquiv.finiteDimensional
    le_rfl conjugation_Qfield 2 (1 : Mat) entries_one (by simp)
    ⟨1, diagonalizes_one⟩
  have heq : normalizationField Qfield H = (⊥ : IntermediateField Qfield ℂ) :=
    (hL H diagonalizes_H).trans
      ((hL 1 diagonalizes_one).symm.trans (normalization_one Qfield))
  apply sqrt_two_not_bot
  rw [← heq]
  exact sqrt_two_mem
