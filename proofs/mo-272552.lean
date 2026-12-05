import OMAStatements.S_mo_272552

open OMA.S_mo_272552

namespace MO272552

private def M : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 3
  | 0, 1 => 1
  | 0, _ => 1
  | 1, 0 => 1
  | 1, 1 => 16
  | 1, _ => 1
  | _, 0 => 1
  | _, 1 => 1
  | _, _ => 14

private def x0 : Fin 3 → ℝ := fun i =>
  match i.val with
  | 0 => 1
  | 1 => 0
  | _ => 0

private noncomputable def L1 : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, _ => 0
  | 1, 0 => 0
  | 1, 1 => 4 / 7
  | 1, _ => 3 / 7
  | _, 0 => 0
  | _, 1 => 3 / 7
  | _, _ => 4 / 7

private noncomputable def L2 : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 3 / 4
  | 0, 1 => 0
  | 0, _ => 1 / 4
  | 1, 0 => 0
  | 1, 1 => 7 / 8
  | 1, _ => 1 / 8
  | _, 0 => 1 / 4
  | _, 1 => 1 / 8
  | _, _ => 5 / 8

private def y1 : Fin 3 → ℝ := fun i =>
  match i.val with
  | 0 => 3
  | 1 => 1
  | _ => 1

private noncomputable def y2 : Fin 3 → ℝ := fun i =>
  match i.val with
  | 0 => 5 / 4
  | 1 => 1 / 4
  | _ => 25 / 4

private lemma vec3_ne_zero_iff (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
  by_contra h
  apply hv
  ext i
  fin_cases i
  · exact Classical.byContradiction fun h0 => h (Or.inl h0)
  · exact Classical.byContradiction fun h1 => h (Or.inr (Or.inl h1))
  · exact Classical.byContradiction fun h2 => h (Or.inr (Or.inr h2))

private lemma M_pos : ∀ i j, 0 < M i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [M]

private lemma M_posDef : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.conjTranspose]
  · intro v hv
    have hq : star v ⬝ᵥ M.mulVec v =
        2 * (v 0) ^ 2 + 15 * (v 1) ^ 2 + 13 * (v 2) ^ 2 + (v 0 + v 1 + v 2) ^ 2 := by
      simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [hq]
    have hne := vec3_ne_zero_iff v hv
    rcases hne with h0 | h1 | h2 <;> positivity

private lemma x0_nonneg : ∀ i, 0 ≤ x0 i := by
  intro i
  fin_cases i <;> norm_num [x0]

private lemma x0_sum : ∑ i, x0 i = 1 := by
  norm_num [x0, Fin.sum_univ_three]

private lemma L1_posDef : L1.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [L1, Matrix.conjTranspose]
  · intro v hv
    have hq : star v ⬝ᵥ L1.mulVec v =
        (v 0) ^ 2 + (1 / 7 : ℝ) * (v 1) ^ 2 + (1 / 7 : ℝ) * (v 2) ^ 2 +
          (3 / 7 : ℝ) * (v 1 + v 2) ^ 2 := by
      simp [L1, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [hq]
    have hne := vec3_ne_zero_iff v hv
    rcases hne with h0 | h1 | h2 <;> positivity

private lemma L2_posDef : L2.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [L2, Matrix.conjTranspose]
  · intro v hv
    have hq : star v ⬝ᵥ L2.mulVec v =
        (1 / 2 : ℝ) * (v 0) ^ 2 + (3 / 4 : ℝ) * (v 1) ^ 2 + (1 / 4 : ℝ) * (v 2) ^ 2 +
          (1 / 4 : ℝ) * (v 0 + v 2) ^ 2 + (1 / 8 : ℝ) * (v 1 + v 2) ^ 2 := by
      simp [L2, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [hq]
    have hne := vec3_ne_zero_iff v hv
    rcases hne with h0 | h1 | h2 <;> positivity

private lemma L1_feasible (spd : Bool) : L1 ∈ feasible M x0 spd := by
  refine ⟨?_, ?_, ?_, ?_, y1, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [L1]
  · intro j
    fin_cases j <;> norm_num [L1, Fin.sum_univ_three]
  · rw [isUnit_iff_ne_zero]
    norm_num [L1, Matrix.det_fin_three]
  · intro _
    exact L1_posDef
  · intro i
    fin_cases i <;> norm_num [y1]
  · ext i
    fin_cases i <;> norm_num [L1, M, x0, y1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma L2_feasible (spd : Bool) : L2 ∈ feasible M x0 spd := by
  refine ⟨?_, ?_, ?_, ?_, y2, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [L2]
  · intro j
    fin_cases j <;> norm_num [L2, Fin.sum_univ_three]
  · rw [isUnit_iff_ne_zero]
    norm_num [L2, Matrix.det_fin_three]
  · intro _
    exact L2_posDef
  · intro i
    fin_cases i <;> norm_num [y2]
  · ext i
    fin_cases i <;> norm_num [L2, M, x0, y2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma not_convex_feasible (spd : Bool) : ¬ Convex ℝ (feasible M x0 spd) := by
  intro hconv
  have hmid : (1 / 2 : ℝ) • L1 + (1 / 2 : ℝ) • L2 ∈ feasible M x0 spd :=
    hconv (L1_feasible spd) (L2_feasible spd) (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with ⟨_, _, _, _, y, hy_nonneg, hy_eq⟩
  have h0 : ((1 / 2 : ℝ) • L1 + (1 / 2 : ℝ) • L2).mulVec y 0 =
      M.mulVec (((1 / 2 : ℝ) • L1 + (1 / 2 : ℝ) • L2).mulVec x0) 0 :=
    congrFun hy_eq 0
  have h1 : ((1 / 2 : ℝ) • L1 + (1 / 2 : ℝ) • L2).mulVec y 1 =
      M.mulVec (((1 / 2 : ℝ) • L1 + (1 / 2 : ℝ) • L2).mulVec x0) 1 :=
    congrFun hy_eq 1
  have h2 : ((1 / 2 : ℝ) • L1 + (1 / 2 : ℝ) • L2).mulVec y 2 =
      M.mulVec (((1 / 2 : ℝ) • L1 + (1 / 2 : ℝ) • L2).mulVec x0) 2 :=
    congrFun hy_eq 2
  norm_num [L1, L2, M, x0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  have hy1 : 0 ≤ y 1 := hy_nonneg 1
  linarith

end MO272552

theorem OMA.solution : type_of% @OMA.S_mo_272552.main := by
  refine ⟨3, MO272552.M, MO272552.x0, MO272552.M_pos, MO272552.M_posDef,
    MO272552.x0_nonneg, MO272552.x0_sum, ?_⟩
  intro spd E _ _ C f hC hEq
  have hconv : Convex ℝ (feasible MO272552.M MO272552.x0 spd) := by
    rw [← hEq]
    exact hC.affine_image f
  exact MO272552.not_convex_feasible spd hconv
