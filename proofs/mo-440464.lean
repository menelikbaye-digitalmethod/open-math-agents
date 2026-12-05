import OMAStatements.S_mo_440464
import Mathlib

open scoped BigOperators
open OMA.S_mo_440464

private lemma totalSq_smul (c : ℝ) (A : M) :
    totalSq (columns (c • A)) = c ^ 2 * totalSq (columns A) := by
  simp [totalSq, columns, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma totalSq_pos {A : M} (h : A ≠ 0) :
    0 < totalSq (columns A) := by
  have hn : 0 ≤ totalSq (columns A) := by unfold totalSq; positivity
  apply lt_of_le_of_ne hn
  intro hz
  exfalso
  apply h
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    show 0 ≤ ∑ i, (columns A j i)^2 by positivity)).mp hz.symm j (Finset.mem_univ j)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    sq_nonneg (columns A j i))).mp hj i (Finset.mem_univ i)
  change (A i j)^2 = 0 at hi
  exact sq_eq_zero_iff.mp hi

private lemma columns_inj {A B : M} (h : columns A = columns B) : A = B := by
  ext i j
  exact congrFun (congrFun h j) i

private lemma det_triple (A : M) :
    A.det = dotProduct (columns A 0)
      (crossProduct (columns A 1) (columns A 2)) := by
  rw [Matrix.det_fin_three]
  simp [columns, dotProduct, Fin.sum_univ_succ, crossProduct]
  ring

private lemma charpoly_triple (A : M) (t : ℝ) :
    A.charpoly.eval t = dotProduct (shifted A t 0)
      (crossProduct (shifted A t 1) (shifted A t 2)) := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp [shifted, columns, Matrix.scalar_apply, dotProduct,
    Fin.sum_univ_succ, crossProduct, Pi.single_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_440464.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    let E := totalSq (columns A)
    have hE : 0 < E := totalSq_pos hA
    let r : ℝ := (Real.sqrt E)⁻¹
    refine ⟨r • A, ⟨r, inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 hE)), rfl⟩, ?_⟩
    rw [totalSq_smul]
    change ((Real.sqrt E)⁻¹)^2 * E = 1
    rw [inv_pow, Real.sq_sqrt hE.le, inv_mul_cancel₀ hE.ne']
  · intro v hv
    let B : M := fun i j => v j i
    have hB : columns B = v := rfl
    refine ⟨B, ?_, hB⟩
    intro hz
    rw [← hB, hz] at hv
    norm_num [totalSq, columns] at hv
  · intro B C hB hC
    constructor
    · rintro ⟨c, -, rfl⟩
      rw [totalSq_smul, hB, mul_one] at hC
      rcases sq_eq_one_iff.mp hC with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by funext j i; simp [columns])
    · rintro (h | h)
      · exact ⟨1, by norm_num, by simpa using columns_inj h⟩
      · have hh : columns C = columns (-B) := h
        exact ⟨-1, by norm_num, by simpa using columns_inj hh⟩
  · intro A x
    ext i
    simp [Matrix.mulVec, dotProduct, columns, Finset.sum_apply, mul_comm]
  · intro A
    exact det_triple A
  · intro A t
    exact charpoly_triple A t
