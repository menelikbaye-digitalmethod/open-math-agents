import OMAStatements.S_mo_78166
import Mathlib

namespace OMA.S_mo_78166

open Filter Topology
open scoped Matrix Matrix.Norms.Operator RightActions

noncomputable section

private abbrev M := Matrix (Fin 4) (Fin 4) ℝ

private def word : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 3), (0, 2), (1, 3), (0, 1), (2, 3), (1, 2)]

private theorem product_eq (θ : Fin 6 → ℝ) :
    rotationProduct word θ =
      givens 0 3 (θ 0) * (givens 0 2 (θ 1) * (givens 1 3 (θ 2) *
        (givens 0 1 (θ 3) * (givens 2 3 (θ 4) * givens 1 2 (θ 5))))) := by
  simp [rotationProduct, word, List.ofFn_succ]

private lemma givens_zero {n : ℕ} (i j : Fin n) : givens i j 0 = 1 := by
  simp [givens]

private lemma product_zero : rotationProduct word 0 = 1 := by
  rw [product_eq]
  simp [givens_zero]

private lemma givens_orthogonal {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    (givens i j θ)ᵀ * givens i j θ = 1 := by
  let d : Matrix (Fin n) (Fin n) ℝ := Matrix.single i i 1 + Matrix.single j j 1
  let k : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j 1 - Matrix.single j i 1
  have hd : dᵀ = d := by simp [d, Matrix.transpose_single]
  have hk : kᵀ = -k := by simp [k, Matrix.transpose_single, neg_sub]
  have dd : d * d = d := by
    simp [d, add_mul, mul_add, hij, hij.symm]
  have dk : d * k = k := by
    simp [d, k, add_mul, mul_sub, hij, hij.symm]
  have kd : k * d = k := by
    simp [d, k, sub_mul, mul_add, hij, hij.symm]
    abel
  have kk : k * k = -d := by
    simp [d, k, sub_mul, mul_sub, hij, hij.symm]
    abel
  change (1 + (Real.cos θ - 1) • d + Real.sin θ • k)ᵀ *
      (1 + (Real.cos θ - 1) • d + Real.sin θ • k) = 1
  rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_smul, hd, hk, smul_neg]
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    dd, dk, kd, kk, neg_mul, smul_neg, smul_smul]
  ext r s
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  have ht := Real.sin_sq_add_cos_sq θ
  linear_combination d r s * ht

private lemma word_orthogonal (θ : Fin 6 → ℝ) :
    (rotationProduct word θ)ᵀ * rotationProduct word θ = 1 := by
  rw [product_eq]
  have mul_orthogonal (A B : M) (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
      (A * B)ᵀ * (A * B) = 1 := by
    calc
      _ = Bᵀ * ((Aᵀ * A) * B) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hA, Matrix.one_mul, hB]
  repeat first | apply mul_orthogonal | apply givens_orthogonal; decide

private def target : M :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 1 => 1
    | 1, 0 => 3/5
    | 1, 3 => 4/5
    | 2, 0 => 4/5
    | 2, 3 => -(3/5)
    | 3, 2 => -1
    | _, _ => 0

private lemma target_mem : target ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
      norm_num [target, Matrix.one_apply, Fin.isValue]
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    change (-1 : ℝ)^0 * 0 * _ + (-1)^1 * 1 * _ + (-1)^2 * 0 * _ + (-1)^3 * 0 * _ = 1
    have hminor : target.submatrix Fin.succ (1 : Fin 4).succAbove =
        !![3/5, 0, 4/5; 4/5, 0, -(3/5); 0, -1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hminor]
    simp only [mul_zero, zero_mul, zero_add, add_zero, pow_one, mul_one]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply]
    change (-1 : ℝ) * ((-1)^0 * (3/5) * (0 * 0 - -(3/5) * -1) +
      (-1)^1 * 0 * _ + (-1)^2 * (4/5) * ((4/5) * -1 - 0 * 0)) = 1
    norm_num

private lemma givens_mul_entry {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (θ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (r s : Fin n) :
    (givens i j θ * A) r s =
      if r = i then Real.cos θ * A i s + Real.sin θ * A j s
      else if r = j then -Real.sin θ * A i s + Real.cos θ * A j s else A r s := by
  simp only [givens, add_mul, Matrix.one_mul, Matrix.smul_mul, sub_mul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hr : r = i
  · subst r
    simp [hij]
  · by_cases hs : r = j
    · subst r
      simp [hij.symm]
      ring
    · simp [hr, hs]

private lemma excludes_target (θ : Fin 6 → ℝ) : rotationProduct word θ ≠ target := by
  intro h
  have a := congrFun (congrFun h (1 : Fin 4)) (0 : Fin 4)
  have b := congrFun (congrFun h (1 : Fin 4)) (3 : Fin 4)
  have c := congrFun (congrFun h (2 : Fin 4)) (0 : Fin 4)
  simp only [product_eq,
    givens_mul_entry (by decide : (0 : Fin 4) ≠ 3),
    givens_mul_entry (by decide : (0 : Fin 4) ≠ 2),
    givens_mul_entry (by decide : (1 : Fin 4) ≠ 3),
    givens_mul_entry (by decide : (0 : Fin 4) ≠ 1),
    givens_mul_entry (by decide : (2 : Fin 4) ≠ 3),
    Fin.reduceEq, if_true, if_false] at a b c
  norm_num [givens, target, Matrix.one_apply, Matrix.single_apply, Fin.isValue] at a b c
  simp [Fin.reduceEq] at a b c
  have ha : -(Real.cos (θ 2) * Real.sin (θ 3)) = 3/5 := by linear_combination a
  have hb : Real.cos (θ 4) * Real.sin (θ 2) = 4/5 := by linear_combination b
  have hc : -(Real.cos (θ 3) * Real.sin (θ 1)) = 4/5 := by linear_combination c
  have hsum : (Real.cos (θ 2) * Real.cos (θ 3)) ^ 2 +
      (Real.sin (θ 2) * Real.sin (θ 4)) ^ 2 = 0 := by
    linear_combination Real.cos (θ 2) ^ 2 * Real.sin_sq_add_cos_sq (θ 3) +
      Real.sin (θ 2) ^ 2 * Real.sin_sq_add_cos_sq (θ 4) +
      Real.sin_sq_add_cos_sq (θ 2) -
      (-(Real.cos (θ 2) * Real.sin (θ 3)) + 3/5) * ha -
      (Real.cos (θ 4) * Real.sin (θ 2) + 4/5) * hb
  have hzero : Real.cos (θ 2) * Real.cos (θ 3) = 0 := by
    nlinarith [sq_nonneg (Real.cos (θ 2) * Real.cos (θ 3)),
      sq_nonneg (Real.sin (θ 2) * Real.sin (θ 4))]
  rcases mul_eq_zero.mp hzero with h2 | h3
  · rw [h2, zero_mul, neg_zero] at ha
    norm_num at ha
  · rw [h3, zero_mul, neg_zero] at hc
    norm_num at hc

private def angle (i j : Fin 4) : M →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j - Matrix.entryLinearMap ℝ ℝ j i).toContinuousLinearMap

private lemma angle_apply (i j : Fin 4) (X : M) : angle i j X = X i j - X j i := rfl

private def angleVector (X : M) : Fin 6 → ℝ :=
  fun k => angle (word k).1 (word k).2 X

private def skewTerm (i j : Fin 4) : M →L[ℝ] M :=
  (angle i j).smulRight (Matrix.single i j 1 - Matrix.single j i 1)

private def symPart : M →L[ℝ] M :=
  ContinuousLinearMap.id ℝ M +
    (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap.toContinuousLinearMap

private def symmetricFactor (X : M) : M := 1 + symPart X

private def extendedProduct (X : M) : M :=
  rotationProduct word (angleVector X) * symmetricFactor X

private lemma angleVector_zero : angleVector 0 = 0 := by
  funext k
  exact map_zero _

private lemma strict_trig_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) :
    HasStrictFDerivAt (fun X => Real.cos (l X) - 1) (0 : E →L[ℝ] ℝ) 0 ∧
      HasStrictFDerivAt (fun X => Real.sin (l X)) l 0 := by
  constructor
  · have h := ((Real.hasStrictDerivAt_cos (l 0)).comp_hasStrictFDerivAt 0
      l.hasStrictFDerivAt).sub_const 1
    simpa only [map_zero, Real.sin_zero, neg_zero, zero_smul, Function.comp_def] using h
  · simpa only [map_zero, Real.cos_zero, one_smul, Function.comp_def] using
      (Real.hasStrictDerivAt_sin (l 0)).comp_hasStrictFDerivAt 0 l.hasStrictFDerivAt

private lemma strict_givens (i j : Fin 4) :
    HasStrictFDerivAt (fun X : M => givens i j (angle i j X)) (skewTerm i j) 0 := by
  let l := angle i j
  obtain ⟨hcos, hsin⟩ := strict_trig_comp l
  let d : M := Matrix.single i i 1 + Matrix.single j j 1
  let k : M := Matrix.single i j 1 - Matrix.single j i 1
  have heq : (0 : M →L[ℝ] ℝ).smulRight d + l.smulRight k = skewTerm i j := by
    ext X : 1
    simp [skewTerm, l, k]
  have h : HasStrictFDerivAt (fun X : M => givens i j (l X))
      ((0 : M →L[ℝ] ℝ).smulRight d + l.smulRight k) 0 :=
    ((hcos.smul_const d).const_add (1 : M)).add (hsin.smul_const k)
  exact heq ▸ h

private lemma strict_mul_at_one {f g : M → M} {f' g' : M →L[ℝ] M}
    (hf : HasStrictFDerivAt f f' 0) (hg : HasStrictFDerivAt g g' 0)
    (hf1 : f 0 = 1) (hg1 : g 0 = 1) :
    HasStrictFDerivAt (fun X => f X * g X) (f' + g') 0 := by
  have heq : f 0 • g' + f' <• g 0 = f' + g' := by
    rw [hf1, hg1]
    apply ContinuousLinearMap.ext
    intro X
    simp [add_comm]
  rw [← heq]
  exact hf.mul' hg

private lemma strict_extended :
    HasStrictFDerivAt extendedProduct (2 • ContinuousLinearMap.id ℝ M) 0 := by
  have hS : HasStrictFDerivAt symmetricFactor symPart 0 := by
    exact symPart.hasStrictFDerivAt.const_add 1
  have hderiv :
      HasStrictFDerivAt extendedProduct
        (skewTerm 0 3 + (skewTerm 0 2 + (skewTerm 1 3 +
          (skewTerm 0 1 + (skewTerm 2 3 + skewTerm 1 2)))) + symPart) 0 := by
    have step {f g : M → M} {f' g' : M →L[ℝ] M}
        (hf : HasStrictFDerivAt f f' 0 ∧ f 0 = 1)
        (hg : HasStrictFDerivAt g g' 0 ∧ g 0 = 1) :
        HasStrictFDerivAt (fun X => f X * g X) (f' + g') 0 ∧ f 0 * g 0 = 1 :=
      ⟨strict_mul_at_one hf.1 hg.1 hf.2 hg.2, by rw [hf.2, hg.2, Matrix.one_mul]⟩
    have rot (i j : Fin 4) :
        HasStrictFDerivAt (fun X : M => givens i j (angle i j X)) (skewTerm i j) 0 ∧
          givens i j (angle i j 0) = 1 :=
      ⟨strict_givens i j, by simp [givens_zero]⟩
    have hs : symmetricFactor 0 = 1 := by simp [symmetricFactor]
    unfold extendedProduct
    simp only [product_eq]
    exact (step (step (rot 0 3) (step (rot 0 2) (step (rot 1 3)
      (step (rot 0 1) (step (rot 2 3) (rot 1 2)))))) ⟨hS, hs⟩).1
  convert hderiv using 1
  apply ContinuousLinearMap.ext
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewTerm, symPart, angle_apply] <;> ring

private lemma symmetricFactor_cancel {X Q : M} (hQ : Qᵀ * Q = 1)
    (h : extendedProduct X = Q) (hdet : (symmetricFactor X + 1).det ≠ 0) :
    rotationProduct word (angleVector X) = Q := by
  have hsym : (symmetricFactor X)ᵀ = symmetricFactor X := by
    simp [symmetricFactor, symPart, Matrix.transpose_add]
    abel
  have hh := hQ
  rw [← h, extendedProduct, Matrix.transpose_mul, hsym] at hh
  have hsq : symmetricFactor X * symmetricFactor X = 1 := by
    calc
      _ = symmetricFactor X * (((rotationProduct word (angleVector X))ᵀ *
              rotationProduct word (angleVector X)) * symmetricFactor X) := by
        rw [word_orthogonal, Matrix.one_mul]
      _ = 1 := by simpa only [Matrix.mul_assoc] using hh
  have hu : IsUnit (symmetricFactor X + 1) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hS : symmetricFactor X = 1 := by
    apply hu.mul_left_cancel
    simp [add_mul, hsq, add_comm]
  simpa [extendedProduct, hS] using h

private lemma locally_onto :
    Filter.map (rotationProduct word) (𝓝 0) =
      𝓝[↑(Matrix.specialOrthogonalGroup (Fin 4) ℝ)] 1 := by
  have hcont : Continuous (rotationProduct word) := by
    change Continuous (fun θ => rotationProduct word θ)
    simp only [product_eq, givens]
    fun_prop
  apply le_antisymm
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h := hcont.continuousAt (x := (0 : Fin 6 → ℝ))
      change Tendsto _ _ (𝓝 (rotationProduct word 0)) at h
      rw [product_zero] at h
      exact h
    · have hdet : Continuous (fun θ : Fin 6 → ℝ => (rotationProduct word θ).det) :=
        hcont.matrix_det
      have hne : ∀ᶠ θ : Fin 6 → ℝ in 𝓝 0, (rotationProduct word θ).det ≠ -1 :=
        hdet.continuousAt.eventually_ne (by norm_num [product_zero])
      filter_upwards [hne] with θ hθ
      rw [SetLike.mem_coe, Matrix.mem_specialOrthogonalGroup_iff,
        Matrix.mem_orthogonalGroup_iff']
      refine ⟨word_orthogonal θ, ?_⟩
      have hd := congrArg Matrix.det (word_orthogonal θ)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
      have hp : ((rotationProduct word θ).det - 1) * ((rotationProduct word θ).det + 1) = 0 := by
        linear_combination hd
      rcases mul_eq_zero.mp hp with h | h
      · exact sub_eq_zero.mp h
      · exact False.elim (hθ (eq_neg_of_add_eq_zero_left h))
  · apply Filter.le_map
    intro s hs
    have hrange : (2 • ContinuousLinearMap.id ℝ M : M →L[ℝ] M).range = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro X
      refine ⟨(1/2 : ℝ) • X, ?_⟩
      simp only [two_nsmul]
      change (1/2 : ℝ) • X + (1/2 : ℝ) • X = X
      rw [← add_smul]
      norm_num
    have hmap := strict_extended.map_nhds_eq_of_surj hrange
    have hzero : extendedProduct 0 = 1 := by
      simp [extendedProduct, angleVector_zero, product_zero, symmetricFactor]
    rw [hzero] at hmap
    have hav : Continuous angleVector := by
      exact continuous_pi fun k => (angle (word k).1 (word k).2).continuous
    have hs' : {X | angleVector X ∈ s} ∈ 𝓝 0 := by
      exact hav.continuousAt (x := (0 : M)) (by simpa [angleVector_zero] using hs)
    have hdet : Continuous (fun X : M => (symmetricFactor X + 1).det) :=
      ((continuous_const.add symPart.continuous).add continuous_const).matrix_det
    have hd : {X | (symmetricFactor X + 1).det ≠ 0} ∈ 𝓝 0 := by
      refine hdet.continuousAt.eventually_ne ?_
      simp [symmetricFactor, ← two_smul ℝ (1 : M)]
    have hi : extendedProduct '' ({X | angleVector X ∈ s} ∩
        {X | (symmetricFactor X + 1).det ≠ 0}) ∈ 𝓝 (1 : M) :=
      hmap ▸ Filter.image_mem_map (m := extendedProduct) (inter_mem hs' hd)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hi, self_mem_nhdsWithin] with Q hQ hmem
    rcases hQ with ⟨X, ⟨hX, hdetX⟩, hXQ⟩
    exact ⟨angleVector X, hX, symmetricFactor_cancel
      ((Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1
        (Matrix.mem_specialOrthogonalGroup_iff.1 hmem).1)
      hXQ hdetX⟩

end

end OMA.S_mo_78166


open OMA.S_mo_78166 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78166.main) := by
  intro h
  have hword : ∀ k, (word k).1 < (word k).2 := by decide
  obtain ⟨θ, hθ⟩ := h 4 6 word hword locally_onto target target_mem
  exact excludes_target θ hθ
