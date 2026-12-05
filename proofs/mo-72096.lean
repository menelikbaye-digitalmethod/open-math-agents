import OMAStatements.S_mo_72096
import Mathlib

open Matrix
open OMA.S_mo_72096

private def gramM (m : ℤ) : Matrix Root Root ℤ :=
  !![2,m,m^2,m^2,m^2; m,2,m,2*m,2*m; m^2,m,2,m^2,m^2;
    m^2,2*m,m^2,2,4*m^2; m^2,2*m,m^2,4*m^2,2]

private def basisM (m : ℝ) : Matrix Root Root ℝ :=
  !![1,0,0,-m,0; 0,-m,-2*m,2-m^2,0; 0,1,0,m,0; 0,0,1,0,1; 0,0,1,0,-1]

private def diagM (m : ℝ) : Root → ℝ := ![2,2,4,8-4*m^2,4-8*m^2]

set_option maxHeartbeats 0 in
private theorem congrM (m : ℤ) :
    (basisM m).transpose * (gramM m).map (Int.cast : ℤ → ℝ) * basisM m =
     diagonal (diagM m) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisM, gramM, diagM, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring <;> simp

private theorem signatureM (m : ℤ) (hm : 3 ≤ m) : HasSignature (gramM m) := by
  have hr : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq : (9 : ℝ) ≤ (m : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℝ) ≤ (m : ℝ) + 3 by linarith)]
  have hs : ∀ i, if i.val < 3 then 0 < diagM m i else diagM m i < 0 := by
    intro i
    fin_cases i <;> norm_num [diagM] <;> linarith
  refine ⟨basisM m, diagM m, ?_, congrM m, hs⟩
  intro h
  have hd : (diagonal (diagM m)).det = 0 := by rw [← congrM m, Matrix.det_mul, h, mul_zero]
  rw [Matrix.det_diagonal, Finset.prod_eq_zero_iff] at hd
  obtain ⟨i, _, hi⟩ := hd
  specialize hs i
  split at hs <;> linarith

private def blockM (m : ℤ) : Matrix Root Root ℤ :=
  !![-1,-m,-m^2,-m^2,-m^2; 0,1-m^2,2*m-m^3,-m^3,-m^3;
    0,m,m^2-1,m^2,m^2; 0,0,0,1,0; 0,0,0,0,1]

set_option maxHeartbeats 0 in
private theorem block_eqM (m : ℤ) :
    reflection (gramM m) 0 * (reflection (gramM m) 1 * (reflection (gramM m) 2 * reflection (gramM m) 1)) = blockM m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, gramM, blockM, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring <;> simp

set_option maxHeartbeats 0 in
private theorem block_sqM (m : ℤ) : blockM m * blockM m = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockM, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring <;> simp

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_72096.main := by
  rintro ⟨bound, h⟩
  let m := max bound 3
  have hm : 3 ≤ m := le_max_right _ _
  have hsym : (gramM m).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdiag : ∀ i, gramM m i i = 2 := by
    intro i
    fin_cases i <;> rfl
  have hoff : ∀ i j, i ≠ j → 0 < gramM m i j ∧ bound ≤ gramM m i j := by
    intro i j hij
    have hsq : m ≤ m^2 := by
      nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m - 1 by omega)]
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | (norm_num [gramM] <;> omega)
  let v : List Root := [0,1,2,1]
  let w := v ++ v
  have hw : w ≠ [] := by decide
  have hc : w.IsChain (· ≠ ·) := by decide
  apply h (gramM m) hsym hdiag hoff (signatureM m hm) w hw hc
  have hv : (v.map (reflection (gramM m))).prod = blockM m := by
    simpa only [v, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using block_eqM m
  simpa only [w, List.map_append, List.prod_append, hv] using block_sqM m
