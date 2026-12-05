import OMAStatements.S_mo_266728

open Matrix Finset OMA.S_mo_266728

theorem OMA.solution : type_of% @OMA.S_mo_266728.main := by
  have csum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (h : ∀ j, ∑ i, M i j = 1) :
      ∑ i, (M *ᵥ x) i = ∑ i, x i := by
    simp only [mulVec, dotProduct]; rw [sum_comm]; simp_rw [← sum_mul, h, one_mul]
  have isgn {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
      0 ≤ M⁻¹ i j ↔ 0 ≤ M.det * M.adjugate i j := by
    simp [Matrix.inv_def, Ring.inverse_eq_inv, mul_nonneg_iff, inv_nonneg, inv_nonpos]
  intro n A
  refine and_congr_right fun _ => ?_
  have hch : convexHull ℝ (Set.range A.col) = A.mulVec '' stdSimplex ℝ (Fin n) := by
    rw [← convexHull_rangle_single_eq_stdSimplex]
    change _ = (A.mulVecLin : (Fin n → ℝ) →ₗ[ℝ] _) '' _
    rw [LinearMap.image_convexHull, ← Set.range_comp]
    exact congrArg (convexHull ℝ) (congrArg Set.range (funext fun j => (mulVec_single_one A j).symm))
  rw [hch]
  refine ⟨fun h => ?_, fun ⟨ha, hd, hco⟩ => ?_⟩
  · choose w hw hAw using fun j : Fin n => (h.symm ▸ single_mem_stdSimplex ℝ j).1
    let B : Matrix (Fin n) (Fin n) ℝ := of fun i j => w j i
    have hAB : A * B = 1 := ext fun i j => (congrFun (hAw j) i).trans (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
    have hd : A.det ≠ 0 := det_ne_zero_of_right_inverse hAB
    have hB : A⁻¹ = B := inv_eq_right_inv hAB
    have hBA : B * A = 1 := hB ▸ nonsing_inv_mul A (isUnit_iff_ne_zero.2 hd)
    refine ⟨fun j => ?_, hd, fun i j => (isgn A i j).1 (hB ▸ (hw j).1 i)⟩
    have ht := csum B (A.col j) fun k => (hw k).2
    change (∑ i, (B * A) i j) = ∑ i, A i j at ht
    simpa [hBA, Matrix.one_apply] using ht.symm
  · have hi := isUnit_iff_ne_zero.2 hd
    ext v; constructor
    · rintro ⟨⟨w, hw, rfl⟩, hn⟩; exact ⟨hn, (csum A w ha).trans hw.2⟩
    · intro hv
      refine ⟨⟨A⁻¹ *ᵥ v, ⟨fun i => ?_, ?_⟩,
        by rw [mulVec_mulVec, mul_nonsing_inv _ hi, one_mulVec]⟩, hv.1⟩
      · change 0 ≤ ∑ j, A⁻¹ i j * v j
        exact sum_nonneg fun j _ => mul_nonneg ((isgn A i j).2 (hco i j)) (hv.1 j)
      · have he := csum A (A⁻¹ *ᵥ v) ha
        rw [mulVec_mulVec, mul_nonsing_inv _ hi, one_mulVec] at he
        exact he.symm.trans hv.2
