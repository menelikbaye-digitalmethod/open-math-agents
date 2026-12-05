import OMAStatements.S_mo_401597

open scoped BigOperators
open Matrix

namespace OMA.S_mo_401597

private def fullFlatten (mask : Fin 4 → Bool) : Matrix (Fin 4 → Fin 3) (Fin 4 → Fin 3) ℂ :=
  Matrix.of fun row col => exampleTensor (fun i => if mask i then row i else col i)

private theorem full_flatten_row_bound (mask : Fin 4 → Bool) (a : Fin 3)
    (hrow : ∀ i : Fin 3, mask i.castSucc = true → i = a) :
    (fullFlatten mask).rank ≤ 3 := by
  classical
  let L : Matrix (Fin 4 → Fin 3) (Fin 3) ℂ := Matrix.of fun row k =>
    if k = (if mask a.castSucc then row a.castSucc else 0) then
      (if mask 3 then if row 3 = 0 then 1 else 0 else 1)
    else 0
  let R : Matrix (Fin 3) (Fin 4 → Fin 3) ℂ := Matrix.of fun k col =>
    (if mask 3 then 1 else if col 3 = 0 then 1 else 0) *
      (let value (i : Fin 4) := if mask i then k else col i
       threeSlices (value 0) (value 1) (value 2))
  have factored : fullFlatten mask = L * R := by
    ext row col
    let x (i : Fin 4) : Fin 3 := if mask i then row i else col i
    let k₀ : Fin 3 := if mask a.castSucc then row a.castSucc else 0
    let value (i : Fin 4) : Fin 3 := if mask i then k₀ else col i
    have hvalue (i : Fin 3) : value i.castSucc = x i.castSucc := by
      by_cases hi : mask i.castSucc = true
      · have hai := hrow i hi
        subst i
        simp [value, x, k₀, hi]
      · simp [value, x, hi]
    have hL (k : Fin 3) : L row k =
        if k = k₀ then (if mask 3 then if row 3 = 0 then 1 else 0 else 1)
        else 0 := rfl
    change exampleTensor x = (L * R) row col
    rw [Matrix.mul_apply]
    simp only [hL, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hr : R k₀ col =
        (if mask 3 then 1 else if col 3 = 0 then 1 else 0) *
          threeSlices (value 0) (value 1) (value 2) := rfl
    have h0 : value 0 = x 0 := hvalue 0
    have h1 : value 1 = x 1 := hvalue 1
    have h2 : value 2 = x 2 := hvalue 2
    rw [hr]
    rw [h0, h1, h2]
    by_cases h3 : mask 3 = true
    · by_cases hrow3 : row 3 = 0 <;> simp [exampleTensor, x, h3, hrow3]
    · by_cases hc : col 3 = 0 <;> simp [exampleTensor, x, h3, hc]
  rw [factored]
  exact (rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

private theorem flatten_bound (mask : Fin 4 → Bool) :
    (flatten exampleTensor mask).rank ≤ 3 := by
  have split : ∀ s : Fin 4 → Bool,
      (∃ i : Fin 3, ∀ j : Fin 3, s j.castSucc = true → j = i) ∨
      (∃ i : Fin 3, ∀ j : Fin 3, (!s j.castSucc) = true → j = i) := by decide
  have full : (fullFlatten mask).rank ≤ 3 := by
    obtain ⟨a, ha⟩ | ⟨a, ha⟩ := split mask
    · exact full_flatten_row_bound mask a ha
    · let mask' : Fin 4 → Bool := fun i => !mask i
      have h' := full_flatten_row_bound mask' a ha
      have ht : fullFlatten mask' = (fullFlatten mask)ᵀ := by
        ext row col
        simp only [fullFlatten, Matrix.of_apply, Matrix.transpose_apply]
        congr 1
        funext i
        cases hi : mask i <;> simp [mask', hi]
      rwa [ht, rank_transpose] at h'
  let r (row : {i : Fin 4 // mask i = true} → Fin 3) (i : Fin 4) : Fin 3 :=
    if h : mask i = true then row ⟨i, h⟩ else 0
  let c (col : {i : Fin 4 // mask i = false} → Fin 3) (i : Fin 4) : Fin 3 :=
    if h : mask i = true then 0 else col ⟨i, Bool.eq_false_of_not_eq_true h⟩
  have heq : flatten exampleTensor mask = (fullFlatten mask).submatrix r c := by
    ext row col
    simp only [flatten, fullFlatten, Matrix.of_apply, Matrix.submatrix_apply]
    congr 1
    funext i
    by_cases hi : mask i = true <;> simp [r, c, hi]
  rw [heq]
  exact (rank_submatrix_le _ _ _).trans full

private def slice (T : Tensor4) (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => T ![a, i, j, 0]

private theorem slice_pureSum (u : Fin 3 → Fin 4 → Fin 3 → ℂ) (a : Fin 3) :
    slice (pureSum u) a =
      Matrix.of (fun i k => u k 1 i) *
        diagonal (fun k => u k 0 a * u k 3 0) *
        Matrix.of (fun k j => u k 2 j) := by
  ext i j
  simp only [slice, pureSum, of_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, of_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [Fin.prod_univ_succ]
  ring

private theorem collapse (U V D₀ D₁ D₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    (U * D₁ * V) * (U * D₀ * V).adjugate * (U * D₂ * V) =
      (V.det * U.det) • (U * (D₁ * D₀.adjugate * D₂) * V) := by
  calc
    _ = U * D₁ * (V * V.adjugate) * D₀.adjugate * (U.adjugate * U) * D₂ * V := by
      simp only [adjugate_mul_distrib]
      noncomm_ring
    _ = _ := by
      rw [mul_adjugate, adjugate_mul]
      simp [smul_smul, Matrix.mul_assoc, mul_comm V.det U.det]

private theorem slice_identity (u : Fin 3 → Fin 4 → Fin 3 → ℂ) :
    slice (pureSum u) 1 * (slice (pureSum u) 0).adjugate * slice (pureSum u) 2 =
      slice (pureSum u) 2 * (slice (pureSum u) 0).adjugate * slice (pureSum u) 1 := by
  simp only [slice_pureSum, collapse, adjugate_diagonal, diagonal_mul_diagonal]
  congr 3
  ext j
  simp only [Matrix.diagonal_apply]
  split <;> ring

private theorem continuous_slice (a : Fin 3) : Continuous (fun T => slice T a) :=
  continuous_matrix fun i j => continuous_apply ![a, i, j, 0]

private theorem example_slice (i : Fin 3) : slice exampleTensor i = threeSlices i := by
  ext j k
  simp [slice, exampleTensor]

private theorem border_bound : exampleTensor ∉ closure (Set.range pureSum) := by
  let S : Set Tensor4 := {T |
    slice T 1 * (slice T 0).adjugate * slice T 2 =
      slice T 2 * (slice T 0).adjugate * slice T 1}
  have closed : IsClosed S :=
    isClosed_eq (((continuous_slice 1).mul (continuous_slice 0).matrix_adjugate).mul
      (continuous_slice 2)) (((continuous_slice 2).mul (continuous_slice 0).matrix_adjugate).mul
      (continuous_slice 1))
  have contains : Set.range pureSum ⊆ S := by
    rintro _ ⟨u, rfl⟩
    exact slice_identity u
  intro hx
  have h := closure_minimal contains closed hx
  change _ = _ at h
  simp only [example_slice] at h
  have hs0 : threeSlices 0 = 1 := rfl
  have hs1 : threeSlices 1 = Matrix.single 0 1 1 := rfl
  have hs2 : threeSlices 2 = Matrix.single 1 0 1 := rfl
  rw [hs0, hs1, hs2, adjugate_one, Matrix.mul_one, Matrix.mul_one] at h
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply] at h0

end OMA.S_mo_401597

open OMA.S_mo_401597

theorem OMA.solution : type_of% @OMA.S_mo_401597.main := by
  exact ⟨flatten_bound, border_bound⟩
