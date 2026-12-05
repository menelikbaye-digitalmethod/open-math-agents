import OMAStatements.S_mo_425658

namespace OMA.P425658

open MeasureTheory ProbabilityTheory
open OMA.S_mo_425658

private def diagVec {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun k => if k = i then 0 else 1

private def projMat {n : ℕ} (i : Fin n) : Mat n :=
  Matrix.diagonal (diagVec i)

private lemma projMat_injective {n : ℕ} : Function.Injective (@projMat n) := by
  intro i j h
  have h1 : projMat i i i = projMat j i i := congrFun (congrFun h i) i
  simp only [projMat, Matrix.diagonal_apply_eq, diagVec, ↓reduceIte] at h1
  by_contra hij
  rw [if_neg hij] at h1
  exact zero_ne_one h1

private lemma projMat_transpose {n : ℕ} (i : Fin n) :
    (projMat i).transpose = projMat i := by
  simp [projMat]

private lemma projMat_idem {n : ℕ} (i : Fin n) :
    projMat i * projMat i = projMat i := by
  simp only [projMat, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hk : k = i <;> simp [diagVec, hk]

private lemma projMat_rank {n : ℕ} (i : Fin n) :
    (projMat i).rank = n - 1 := by
  rw [projMat, Matrix.rank_diagonal]
  have hiff : ∀ k : Fin n, diagVec i k ≠ 0 ↔ k ≠ i := by
    intro k
    by_cases hk : k = i <;> simp [diagVec, hk]
  calc
    Fintype.card {k : Fin n // diagVec i k ≠ 0}
        = Fintype.card {k : Fin n // k ≠ i} :=
      Fintype.card_congr (Equiv.subtypeEquivRight hiff)
    _ = n - 1 := by
      rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]

private lemma opNorm_projMat_le_one {n : ℕ} (i : Fin n) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (projMat i)‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_toEuclideanCLM, projMat, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  by_cases hk : k = i <;> simp [diagVec, hk]

private lemma one_le_opNorm_projMat_sub {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (1 : ℝ) ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (projMat i - projMat j)‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hsub : projMat i - projMat j = Matrix.diagonal (diagVec i - diagVec j) := by
    simp [projMat, Matrix.diagonal_sub]
  rw [hsub, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
  have hle : ‖(diagVec i - diagVec j) j‖ ≤ ‖diagVec i - diagVec j‖ :=
    norm_le_pi_norm (diagVec i - diagVec j) j
  have hval : (diagVec i - diagVec j) j = 1 := by
    simp [diagVec, hij.symm]
  simpa [hval] using hle

private lemma quadratic_projMat_le {n : ℕ} (i : Fin n) (x : Vec n) :
    quadratic (projMat i) x ≤ ‖x‖ ^ 2 := by
  unfold quadratic
  have h1 : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (projMat i) x‖ ≤ ‖x‖ := by
    calc
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (projMat i) x‖
          ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (projMat i)‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (opNorm_projMat_le_one i) (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  exact sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (projMat i) x)]) h1

private lemma integrable_norm_sq_stdGaussian (n : ℕ) :
    Integrable (fun x : Vec n => ‖x‖ ^ 2) (stdGaussian (Vec n)) := by
  have hmem : MemLp (id : Vec n → Vec n) 2 (stdGaussian (Vec n)) := IsGaussian.memLp_two_id
  simpa using hmem.norm.integrable_sq

private lemma integral_norm_sq_stdGaussian (n : ℕ) :
    ∫ x : Vec n, ‖x‖ ^ 2 ∂(stdGaussian (Vec n)) = (n : ℝ) := by
  have hnorm : ∀ x : Vec n, ‖x‖ ^ 2 = ∑ k : Fin n, (x k) ^ 2 := fun x =>
    EuclideanSpace.real_norm_sq_eq x
  simp_rw [hnorm]
  have hint_k : ∀ k : Fin n, Integrable (fun x : Vec n => (x k) ^ 2) (stdGaussian (Vec n)) := by
    intro k
    refine (integrable_norm_sq_stdGaussian n).mono' (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq x]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ k)
  rw [integral_finsetSum _ (fun k _ => hint_k k)]
  have hcoord : ∀ k : Fin n, ∫ x : Vec n, (x k) ^ 2 ∂(stdGaussian (Vec n)) = 1 := by
    intro k
    have hmean : (stdGaussian (Vec n))[fun x : Vec n => x k] = 0 := by
      simpa using integral_strongDual_stdGaussian (EuclideanSpace.proj (𝕜 := ℝ) k)
    have hvar : Var[fun x : Vec n => x k; stdGaussian (Vec n)] = 1 := by
      rw [← multivariateGaussian_zero_one]
      simpa using variance_eval_multivariateGaussian (μ := (0 : Vec n))
        (S := (1 : Mat n)) Matrix.PosSemidef.one k
    rw [variance_eq_integral (Measurable.aemeasurable (by fun_prop)), hmean] at hvar
    simpa using hvar
  simp [hcoord]

end OMA.P425658

open MeasureTheory ProbabilityTheory OMA.S_mo_425658 OMA.P425658 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425658.main) := by
  rintro ⟨C, hC, hmain⟩
  set n : ℕ := Nat.ceil (Real.exp (2 / C)) + 2 with hn_def
  have hn2 : 2 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hn_cast : Real.exp (2 / C) < (n : ℝ) := by
    have h1 : Real.exp (2 / C) ≤ (Nat.ceil (Real.exp (2 / C)) : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) = (Nat.ceil (Real.exp (2 / C)) : ℝ) + 2 := by
      rw [hn_def]; push_cast; rfl
    linarith
  have hlog : 1 < C * Real.log (n : ℝ) := by
    have hgt : 2 / C < Real.log (n : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by exact_mod_cast hnpos)]
      exact hn_cast
    have hmul := mul_lt_mul_of_pos_left hgt hC
    rw [mul_div_cancel₀ 2 (ne_of_gt hC)] at hmul
    linarith
  let P : Finset (Mat n) := Finset.univ.image (@projMat n)
  have hP : P.Nonempty := by
    refine ⟨projMat ⟨0, hnpos⟩, ?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hP_card : P.card = n := by
    rw [Finset.card_image_of_injective _ projMat_injective, Finset.card_univ, Fintype.card_fin]
  have hP_props : ∀ A ∈ P, A.transpose = A ∧ A * A = A ∧ A.rank = n - 1 := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    exact ⟨projMat_transpose i, projMat_idem i, projMat_rank i⟩
  have hP_sep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
      (1 : ℝ) ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A - B)‖ := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hAB (congrArg projMat h)
    exact one_le_opNorm_projMat_sub hij
  have hbound := hmain n (n - 1) P hP hP_props 1 zero_lt_one P Finset.Subset.rfl hP hP_sep
  have hmax_le : ∀ x : Vec n, maxQuadratic P hP x ≤ ‖x‖ ^ 2 := by
    intro x
    unfold maxQuadratic
    refine Finset.sup'_le hP _ fun A hA => ?_
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    exact quadratic_projMat_le i x
  have hmax_nonneg : ∀ x : Vec n, 0 ≤ maxQuadratic P hP x := by
    intro x
    obtain ⟨A₀, hA₀⟩ := hP
    exact le_trans (sq_nonneg _) (Finset.le_sup' (f := fun A => quadratic A x) hA₀)
  have hmax_cont : Continuous (maxQuadratic P hP) := by
    unfold maxQuadratic
    refine Continuous.finset_sup'_apply hP fun A _ => ?_
    unfold quadratic
    fun_prop
  have hmax_int : Integrable (maxQuadratic P hP) (stdGaussian (Vec n)) := by
    refine (integrable_norm_sq_stdGaussian n).mono' hmax_cont.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hmax_nonneg x)]
    exact hmax_le x
  have hint_le : ∫ x, maxQuadratic P hP x ∂(stdGaussian (Vec n)) ≤ (n : ℝ) := by
    calc
      ∫ x, maxQuadratic P hP x ∂(stdGaussian (Vec n))
          ≤ ∫ x, ‖x‖ ^ 2 ∂(stdGaussian (Vec n)) :=
        integral_mono hmax_int (integrable_norm_sq_stdGaussian n) hmax_le
      _ = (n : ℝ) := integral_norm_sq_stdGaussian n
  have hsn : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    ring
  rw [hP_card, one_pow, mul_one] at hbound
  linarith
