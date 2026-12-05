import OMAStatements.S_mo_36655

open Matrix OMA.S_mo_36655
open scoped Matrix.Norms.Frobenius

private theorem scalar_sep (a b : ℝ) :
    separation (a • (1 : Mat 1)) (b • (1 : Mat 1)) = |a - b| := by
  let ratio (X : Mat 1) := ‖(a • (1 : Mat 1)) * X - X * (b • (1 : Mat 1))‖ / ‖X‖
  have h (X : Mat 1) (hX : X ≠ 0) : ratio X = |a - b| := by
    dsimp only [ratio]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← sub_smul,
      norm_smul, Real.norm_eq_abs, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hX)]
  unfold separation
  change sInf {r | ∃ X : Mat 1, X ≠ 0 ∧ r = ratio X} = _
  have hs : {r | ∃ X : Mat 1, X ≠ 0 ∧ r = ratio X} = {|a-b|} := by
    ext r
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact h X hX
    · rintro (rfl : r = |a-b|)
      exact ⟨1, one_ne_zero, (h 1 one_ne_zero).symm⟩
  rw [hs, csInf_singleton]

theorem OMA.solution : type_of% @OMA.S_mo_36655.main := by
  constructor
  · intro n m A B a b u v hu hv hA hB
    let X := vecMulVec u v
    have hX : X ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      intro h
      exact mul_ne_zero hi hj (congrFun (congrFun h i) j)
    have hres : A * X - X * B = (a-b) • X := by
      dsimp only [X]
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hA, hB]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨Y, _, rfl⟩
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)
    · refine ⟨X, hX, ?_⟩
      rw [hres, norm_smul, Real.norm_eq_abs, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hX)]
  · let I : Mat 1 := 1
    have hm (s : ℝ) (hs : 0 < s) : nonsingularM (s • I) := by
      constructor
      · intro i j hij
        exact (hij (Subsingleton.elim _ _)).elim
      · refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
        intro i
        simpa [I, Matrix.smul_mulVec] using hs
    refine ⟨1, (1 : ℝ) • I, (2 : ℝ) • I, (2 : ℝ) • I, hm _ (by norm_num),
      hm _ (by norm_num), hm _ (by norm_num), ?_, ?_⟩
    · intro i j
      obtain rfl := Subsingleton.elim i j
      norm_num [I, Matrix.smul_apply]
    · change separation ((2 : ℝ) • (1 : Mat 1)) ((2 : ℝ) • 1) <
        separation ((1 : ℝ) • (1 : Mat 1)) ((2 : ℝ) • 1)
      rw [scalar_sep, scalar_sep]
      norm_num
