import OMAStatements.S_mo_287414
import Mathlib

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287414.main) := fun h => by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0] with hA
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 1] with hB
  have hA2 : A ^ 2 = 0 := by
    rw [hA, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  have hstab : OMA.S_mo_287414.SchurStable A := by
    intro z hz
    rw [Polynomial.IsRoot, charpoly_fin_two] at hz
    have h0 : (A.map (algebraMap ℝ ℂ)).trace = 0 := by
      simp [hA, trace, Fin.sum_univ_two]
    have h1 : (A.map (algebraMap ℝ ℂ)).det = 0 := by
      simp [hA, det_fin_two]
    rw [h0, h1] at hz
    simp at hz
    simp [hz]
  have hBu : IsUnit B := by
    rw [isUnit_iff_isUnit_det, hB, det_fin_two_of]; norm_num
  have hBr : B.rank = 2 := by rw [rank_of_isUnit B hBu]; simp
  have hIr : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by simp
  have hreach : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.rank = 2 →
      (OMA.S_mo_287414.reach A M).rank = 2 := by
    intro M hM
    apply le_antisymm
    · simpa using rank_le_card_height (OMA.S_mo_287414.reach A M)
    · let S : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
        Matrix.of fun p j => if p.1 = 0 ∧ p.2 = j then 1 else 0
      have hS : OMA.S_mo_287414.reach A M * S = M := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [one_apply, S, OMA.S_mo_287414.reach, mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two]
      calc 2 = M.rank := hM.symm
        _ = (OMA.S_mo_287414.reach A M * S).rank := by rw [hS]
        _ ≤ _ := rank_mul_le_left _ _
  have key := h 2 2 A A B 1 hstab hstab hBr hIr (hreach B hBr) (hreach 1 hIr)
  apply key
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, hA, hB, det_fin_two, vecMul, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hA2]; simp
