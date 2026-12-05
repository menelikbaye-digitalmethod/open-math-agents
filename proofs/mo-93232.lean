import OMAStatements.S_mo_93232

open Matrix Complex Finset MeasureTheory Set
open scoped Matrix ENNReal ComplexOrder ComplexConjugate Interval
open OMA.S_mo_93232

noncomputable section

private def interpolate (a b t : ℝ) : ℝ := (1 - t) * b + t * a

private def entropyKernel (a b t : ℝ) : ℝ :=
  (1 - t) * (a - b) ^ 2 / interpolate a b t

private def finiteEntropy (a b : ℝ) : ℝ :=
  a * (Real.log a - Real.log b) - a + b

private lemma interpolate_pos {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < t) (ht' : t < 1) (h : a ≠ 0 ∨ b ≠ 0) : 0 < interpolate a b t := by
  unfold interpolate
  rcases h with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hb)
      (mul_pos ht (lt_of_le_of_ne ha (Ne.symm h)))
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (by linarith) (lt_of_le_of_ne hb (Ne.symm h))) (mul_nonneg ht.le ha)

-- The scalar divergence is the integral of the quadratic remainder along
-- the segment from b to a. The open interval also covers a = 0.
private lemma entropyIntegral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : b = 0 → a = 0) :
    IntervalIntegrable (entropyKernel a b) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, entropyKernel a b t) = finiteEntropy a b := by
  by_cases hb0 : b = 0
  · subst b
    have := hs rfl
    subst a
    have he : entropyKernel 0 0 = fun _ => 0 := by
      funext t
      simp [entropyKernel]
    simp [he, finiteEntropy]
  by_cases ha0 : a = 0
  · subst a
    have heq : Set.EqOn (fun _ : ℝ => b) (entropyKernel 0 b) (Ioo 0 1) := by
      intro t ht
      have ht' : 1 - t ≠ 0 := by linarith [ht.2]
      simp only [entropyKernel, interpolate, sub_zero, zero_sub, neg_sq, mul_zero, add_zero]
      field_simp
    have hInt : IntervalIntegrable (fun _ : ℝ => b) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hn : (0 : ℝ) ≤ 1 := zero_le_one
    refine ⟨hInt.congr_uIoo (by simpa only [uIoo_of_le hn] using heq), ?_⟩
    rw [← intervalIntegral.integral_congr_Ioo_of_le hn heq]
    simp [finiteEntropy]
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < interpolate a b t := by
    have h₁ : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h₂ : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [← h, interpolate, h₂]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hb) (mul_pos h h₁)
  have hc : Continuous (fun t => interpolate a b t) := by unfold interpolate; fun_prop
  have hInt : IntervalIntegrable (entropyKernel a b) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    unfold entropyKernel
    have hn : Continuous (fun t : ℝ => (1 - t) * (a - b) ^ 2) := by fun_prop
    exact hn.continuousOn.div hc.continuousOn (fun t ht => (hpos t ht).ne')
  let F := fun t : ℝ => a * Real.log (interpolate a b t) - t * (a - b)
  have hderiv (t : ℝ) (ht : t ∈ [[(0 : ℝ), 1]]) :
      HasDerivAt F (entropyKernel a b t) t := by
    have hp := hpos t (by rwa [Set.uIcc_of_le zero_le_one] at ht)
    have hmix : HasDerivAt (fun t => interpolate a b t) (a - b) t := by
      unfold interpolate
      convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const b).add
        ((hasDerivAt_id t).mul_const a) using 1 <;> try rfl
      all_goals (simp <;> ring)
    have h := ((hmix.log hp.ne').const_mul a).sub ((hasDerivAt_id t).mul_const (a - b))
    convert h using 1 <;> try rfl
    unfold entropyKernel
    field_simp [hp.ne']
    unfold interpolate
    ring
  refine ⟨hInt, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
  simp [F, finiteEntropy, interpolate]
  ring

-- Expanding a squared complex norm gives the termwise inequality used
-- before summing over pairs of eigenvectors.
private lemma quadraticBound (w x : ℂ) (r d z : ℝ) (hd : 0 ≤ d)
    (hr : d = 0 → r = 0) :
    2 * z * (r * (w * star x).re) ≤ normSq w * (r ^ 2 / d) + z ^ 2 * (normSq x * d) := by
  rcases hd.eq_or_lt with hd | hd
  · simp [← hd, hr hd.symm]
  have h := normSq_nonneg (w * (r : ℂ) - x * ((z * d : ℝ) : ℂ))
  rw [normSq_sub, normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal] at h
  simp only [map_mul, Complex.conj_ofReal] at h
  have heq : w * (r : ℂ) * (starRingEnd ℂ x * ((z * d : ℝ) : ℂ)) =
      (w * star x) * ((r * (z * d) : ℝ) : ℂ) := by
    push_cast
    change w * (r : ℂ) * (star x * ((z : ℂ)*(d : ℂ))) = _
    ring
  rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  have h' := (div_mul_cancel₀ (r ^ 2) hd.ne')
  have h'' : (normSq w * (r ^ 2 / d) + z ^ 2 * (normSq x * d)) * d =
      normSq w * r ^ 2 + z ^ 2 * normSq x * d ^ 2 := by
    rw [add_mul, mul_assoc (normSq w), h']
    ring
  apply le_of_mul_le_mul_right _ hd
  rw [h'']
  linarith only [h]

private lemma sumEntropyBound {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (w x : ι → ℂ) (p q : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : ∀ i, b i = 0 → a i = 0 ∨ w i = 0) (hs' : q = 0 → p = 0)
    (hdiff : ∑ i, (a i - b i) * (w i * star (x i)).re = p - q)
    (hmix : ∀ t, ∑ i, normSq (x i) * interpolate (a i) (b i) t = interpolate p q t) :
    finiteEntropy p q ≤ ∑ i, normSq (w i) * finiteEntropy (a i) (b i) := by
  have hterm (i : ι) :
      IntervalIntegrable (fun t => normSq (w i) * entropyKernel (a i) (b i) t) volume 0 1 ∧
        (∫ t in (0 : ℝ)..1, normSq (w i) * entropyKernel (a i) (b i) t) =
          normSq (w i) * finiteEntropy (a i) (b i) := by
    by_cases hw : w i = 0
    · simp [hw]
    have h := entropyIntegral (ha i) (hb i) (fun h => (hs i h).resolve_right hw)
    refine ⟨h.1.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul, h.2]
  rcases entropyIntegral hp hq hs' with ⟨hInt, hEval⟩
  rw [← hEval]
  conv_rhs => enter [2, i]; rw [← (hterm i).2]
  rw [← intervalIntegral.integral_finset_sum (fun i _ => (hterm i).1)]
  have hIntSum : IntervalIntegrable
      (fun t => ∑ i, normSq (w i) * entropyKernel (a i) (b i) t) volume 0 1 := by
    have he : (fun t => ∑ i, normSq (w i) * entropyKernel (a i) (b i) t) =
        ∑ i, (fun t => normSq (w i) * entropyKernel (a i) (b i) t) := by
      funext t
      rw [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => (hterm i).1)
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hInt hIntSum
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  let d := fun i => interpolate (a i) (b i) t
  let D := interpolate p q t
  have hdn (i : ι) : 0 ≤ d i :=
    add_nonneg (mul_nonneg (by linarith) (hb i)) (mul_nonneg ht0.le (ha i))
  have hdz (i : ι) (hz : d i = 0) : a i - b i = 0 := by
    by_contra hn
    have hEither : a i ≠ 0 ∨ b i ≠ 0 := by by_contra! hh; simp_all
    exact (interpolate_pos (ha i) (hb i) ht0 ht1 hEither).ne' hz
  have hSum (z : ℝ) :
      2 * z * (p - q) ≤ (∑ i, normSq (w i) * ((a i - b i) ^ 2 / d i)) + z ^ 2 * D := by
    have h := sum_le_sum (s := (univ : Finset ι))
      (fun i _ => quadraticBound (w i) (x i) (a i - b i) (d i) z (hdn i) (hdz i))
    rwa [sum_add_distrib, ← mul_sum, hdiff, ← mul_sum, hmix t] at h
  have hk : (p - q) ^ 2 / D ≤ ∑ i, normSq (w i) * ((a i - b i) ^ 2 / d i) := by
    by_cases hzero : p = 0 ∧ q = 0
    · simp [hzero.1, hzero.2] at ⊢
      exact sum_nonneg (fun i _ => mul_nonneg (normSq_nonneg _) (div_nonneg (sq_nonneg _) (hdn i)))
    have hD : 0 < D := interpolate_pos hp hq ht0 ht1 (by by_contra! h; exact hzero h)
    have h := hSum ((p - q)/D)
    have he : ((p - q)/D) ^ 2 * D = (p - q) ^ 2 / D := by field_simp
    rw [he] at h
    linarith only [h, show 2 * ((p - q)/D) * (p - q) = 2 * ((p - q) ^ 2 / D) by ring]
  have hLeft : entropyKernel p q t = (1 - t) * ((p - q) ^ 2 / D) := by
    unfold entropyKernel D
    ring
  have hRight : (1 - t) * (∑ i, normSq (w i) * ((a i - b i) ^ 2 / d i)) =
      ∑ i, normSq (w i) * entropyKernel (a i) (b i) t := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold entropyKernel d
    ring
  rw [hLeft, ← hRight]
  exact mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr ht1.le)

section Matrices

variable {n : ℕ}

private abbrev SqMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def realDiagonal (a : Fin n → ℝ) : SqMatrix n :=
  diagonal fun i => (a i : ℂ)

private def rotate (U : SqMatrix n) (a : Fin n → ℝ) : SqMatrix n :=
  U * realDiagonal a * Uᴴ

private lemma rotate_one (U : SqMatrix n) (hU : U * Uᴴ = 1) :
    rotate U (fun _ => 1) = 1 := by
  simpa [rotate, realDiagonal, diagonal_one] using hU

private lemma rotate_mul (U : SqMatrix n) (a b : Fin n → ℝ) (hU : Uᴴ * U = 1) :
    rotate U a * rotate U b = rotate U (fun i => a i * b i) := by
  have he : realDiagonal a * realDiagonal b = realDiagonal (fun i => a i * b i) := by
    simp [realDiagonal, diagonal_mul_diagonal]
  unfold rotate
  rw [← he]
  have hh : Uᴴ * (U * (realDiagonal b * Uᴴ)) = realDiagonal b * Uᴴ := by
    rw [← Matrix.mul_assoc, hU, one_mul]
  simp only [Matrix.mul_assoc, hh]

private lemma trace_rotated_mul (U V : SqMatrix n) (a b : Fin n → ℝ) :
    (trace (rotate U a * rotate V b)).re =
      ∑ i, ∑ j, (a i * b j) * normSq ((Uᴴ * V) i j) := by
  let W := Uᴴ * V
  have hm : rotate U a * rotate V b = U * (realDiagonal a * W * realDiagonal b * Vᴴ) := by
    simp only [rotate, W, Matrix.mul_assoc]
  rw [hm, trace_mul_comm U]
  have he : realDiagonal a * W * realDiagonal b * Vᴴ * U =
      realDiagonal a * W * realDiagonal b * Wᴴ := by
    rw [show Wᴴ = Vᴴ * U by simp [W], Matrix.mul_assoc]
  rw [he]
  simp only [trace, diag_apply, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  simp only [realDiagonal, mul_diagonal, diagonal_mul, conjTranspose_apply]
  rw [show (a i : ℂ) * W i j * (b j : ℂ) * star (W i j) =
      ((a i * b j : ℝ) : ℂ) * (W i j * conj (W i j)) by
    change (a i : ℂ) * W i j * (b j : ℂ) * conj (W i j) = _
    push_cast
    ring]
  simp [Complex.mul_conj, W]

-- The trace formula weights each scalar divergence by the squared
-- overlap of the corresponding pair of eigenvectors.
private lemma trace_entropy (U V : SqMatrix n) (a b : Fin n → ℝ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    (trace (rotate U a * (rotate U (Real.log ∘ a) - rotate V (Real.log ∘ b)) -
      rotate U a + rotate V b)).re =
      ∑ i, ∑ j, normSq ((Uᴴ * V) i j) * finiteEntropy (a i) (b j) := by
  have hu (f : Fin n → ℝ) : (trace (rotate U f)).re =
      ∑ i, ∑ j, (f i * 1) * normSq ((Uᴴ * V) i j) := by
    simpa only [rotate_one V hV, mul_one] using trace_rotated_mul U V f (fun _ => 1)
  have hv : (trace (rotate V b)).re =
      ∑ i, ∑ j, (1 * b j) * normSq ((Uᴴ * V) i j) := by
    simpa only [rotate_one U hU', one_mul] using trace_rotated_mul U V (fun _ => 1) b
  rw [mul_sub, trace_add, trace_sub, trace_sub, Complex.add_re, Complex.sub_re,
    Complex.sub_re, rotate_mul U _ _ hU, hu, hu, hv]
  simp only [trace_rotated_mul, Function.comp_apply, mul_one, one_mul,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold finiteEntropy
  ring

private lemma expectation_rotated (U : SqMatrix n) (a : Fin n → ℝ) (v : Fin n → ℂ) :
    (star v ⬝ᵥ (rotate U a *ᵥ v)).re =
      ∑ i, a i * normSq ((Uᴴ *ᵥ v) i) := by
  have hstar : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [rotate, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hstar]
  simp only [realDiagonal, mulVec_diagonal, dotProduct, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  let z := (Uᴴ *ᵥ v) i
  change (star z * ((a i : ℂ) * z)).re = _
  rw [show star z * ((a i : ℂ) * z) = (a i : ℂ) * (conj z * z) by
    change conj z * _ = _
    ring, ← normSq_eq_conj_mul_self]
  simp [z]

private lemma norm_coordinates (U : SqMatrix n) (hU : U * Uᴴ = 1) (v : Fin n → ℂ)
    (hv : star v ⬝ᵥ v = 1) : ∑ i, normSq ((Uᴴ *ᵥ v) i) = 1 := by
  simpa [rotate_one U hU, hv] using (expectation_rotated U (fun _ => 1) v).symm

private lemma crossRow (W : SqMatrix n) (x y : Fin n → ℂ) (hx : W *ᵥ y = x)
    (i : Fin n) :
    ∑ j, (W i j * star (x i * star (y j))).re = normSq (x i) := by
  simp_rw [star_mul, star_star, show ∀ j, W i j * (y j * star (x i)) =
      (W i j * y j) * star (x i) from fun j => (mul_assoc _ _ _).symm]
  rw [← Complex.re_sum, ← sum_mul]
  change (((W *ᵥ y) i) * star (x i)).re = _
  rw [hx]
  change (x i * conj (x i)).re = _
  simp [Complex.mul_conj]

private lemma crossCol (W : SqMatrix n) (x y : Fin n → ℂ) (hy : Wᴴ *ᵥ x = y)
    (j : Fin n) :
    ∑ i, (W i j * star (x i * star (y j))).re = normSq (y j) := by
  rw [← crossRow Wᴴ y x hy]
  apply sum_congr rfl
  intro i _
  rw [conjTranspose_apply, ← Complex.conj_re (W i j * star (x i * star (y j)))]
  congr 1
  change star (W i j * star (x i * star (y j))) = _
  simp only [star_mul, star_star]
  ring

private lemma expectation_support (W : SqMatrix n) (a b : Fin n → ℝ) (x y : Fin n → ℂ)
    (hx : W *ᵥ y = x) (hb : ∀ j, 0 ≤ b j)
    (hs : ∀ i j, b j = 0 → a i = 0 ∨ W i j = 0)
    (p q : ℝ) (hp : p = ∑ i, a i * normSq (x i)) (hq : q = ∑ j, b j * normSq (y j)) :
    q = 0 → p = 0 := by
  intro hq0
  have hy0 (j : Fin n) (hj : b j ≠ 0) : y j = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ Finset.univ) =>
      mul_nonneg (hb k) (normSq_nonneg (y k)))).mp (hq.symm.trans hq0) j (mem_univ j)
    exact normSq_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hj)
  rw [hp]
  apply sum_eq_zero
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  have hxi : x i = 0 := by
    rw [← hx]
    change ∑ j, W i j * y j = 0
    apply sum_eq_zero
    intro j _
    by_cases hj : b j = 0
    · simp [(hs i j hj).resolve_left hi]
    · simp [hy0 j hj]
  simp [hxi]

end Matrices

theorem OMA.solution : type_of% @OMA.S_mo_93232.main := by
  classical
  intro n A B hA hB v hv
  let U : SqMatrix n := hA.isHermitian.eigenvectorUnitary
  let V : SqMatrix n := hB.isHermitian.eigenvectorUnitary
  let a := hA.isHermitian.eigenvalues
  let b := hB.isHermitian.eigenvalues
  let W := Uᴴ * V
  let x := Uᴴ *ᵥ v
  let y := Vᴴ *ᵥ v
  let p := (star v ⬝ᵥ (A *ᵥ v)).re
  let q := (star v ⬝ᵥ (B *ᵥ v)).re
  change relativeEntropy p q ≤ quantumRelativeEntropy hA.isHermitian hB.isHermitian
  by_cases hbad : ∃ i j, a i ≠ 0 ∧ b j = 0 ∧ W i j ≠ 0
  · rw [quantumRelativeEntropy, if_pos hbad]
    exact le_top
  rw [quantumRelativeEntropy, if_neg hbad]
  have hs (i j : Fin n) (hj : b j = 0) : a i = 0 ∨ W i j = 0 := by
    by_contra! h
    exact hbad ⟨i, j, h.1, hj, h.2⟩
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hx : W *ᵥ y = x := by
    simp only [W, x, y, mulVec_mulVec, Matrix.mul_assoc, hV, mul_one]
  have hy : Wᴴ *ᵥ x = y := by
    simp only [W, x, y, conjTranspose_mul, conjTranspose_conjTranspose, mulVec_mulVec,
      Matrix.mul_assoc, hU', mul_one]
  have hxn : ∑ i, normSq (x i) = 1 := norm_coordinates U hU' v hv
  have hyn : ∑ j, normSq (y j) = 1 := norm_coordinates V hV v hv
  have hAr : A = rotate U a := by
    calc
      A = _ := hA.isHermitian.spectral_theorem
      _ = rotate U a := by
        rw [Unitary.conjStarAlgAut_apply]
        rfl
  have hBr : B = rotate V b := by
    calc
      B = _ := hB.isHermitian.spectral_theorem
      _ = rotate V b := by
        rw [Unitary.conjStarAlgAut_apply]
        rfl
  have hp : p = ∑ i, a i * normSq (x i) := by
    unfold p
    rw [hAr]
    exact expectation_rotated U a v
  have hq : q = ∑ j, b j * normSq (y j) := by
    unfold q
    rw [hBr]
    exact expectation_rotated V b v
  have ha : ∀ i, 0 ≤ a i := hA.eigenvalues_nonneg
  have hb : ∀ j, 0 ≤ b j := hB.eigenvalues_nonneg
  have hp0 : 0 ≤ p := hp ▸ sum_nonneg (fun i _ => mul_nonneg (ha i) (normSq_nonneg _))
  have hq0 : 0 ≤ q := hq ▸ sum_nonneg (fun j _ => mul_nonneg (hb j) (normSq_nonneg _))
  have hsupport : q = 0 → p = 0 := expectation_support W a b x y hx hb hs p q hp hq
  rw [relativeEntropy, if_neg (fun h => h.2 (hsupport h.1))]
  change ENNReal.ofReal (finiteEntropy p q) ≤
    ENNReal.ofReal (trace (A * (rotate U (Real.log ∘ a) - rotate V (Real.log ∘ b)) - A + B)).re
  apply ENNReal.ofReal_le_ofReal
  rw [hAr, hBr, trace_entropy U V a b hU hU' hV]
  let cross := fun i j => (W i j * star (x i * star (y j))).re
  have hdiff : ∑ i, ∑ j, (a i - b j) * cross i j = p - q := by
    simp only [sub_mul, sum_sub_distrib]
    have hleft : ∑ i, ∑ j, a i * cross i j = p := by
      simp_rw [← mul_sum, cross, crossRow W x y hx]
      exact hp.symm
    have hright : ∑ i, ∑ j, b j * cross i j = q := by
      rw [Finset.sum_comm]
      simp_rw [← mul_sum, cross, crossCol W x y hy]
      exact hq.symm
    rw [hleft, hright]
  have hmix (t : ℝ) :
      ∑ i, ∑ j, normSq (x i * star (y j)) * interpolate (a i) (b j) t = interpolate p q t := by
    have hconj (z : ℂ) : normSq (star z) = normSq z := Complex.normSq_conj z
    have hleft : ∑ i, ∑ j, normSq (x i) * normSq (y j) * (t * a i) = t * p := by
      rw [hp, mul_sum]
      apply sum_congr rfl
      intro i _
      simp_rw [show ∀ j, normSq (x i) * normSq (y j) * (t * a i) =
        (t * (a i * normSq (x i))) * normSq (y j) by intro j; ring]
      rw [← mul_sum, hyn, mul_one]
    have hright : ∑ i, ∑ j, normSq (x i) * normSq (y j) * ((1 - t) * b j) = (1 - t) * q := by
      rw [hq, mul_sum, Finset.sum_comm]
      apply sum_congr rfl
      intro j _
      simp_rw [show ∀ i, normSq (x i) * normSq (y j) * ((1 - t) * b j) =
        ((1 - t) * (b j * normSq (y j))) * normSq (x i) by intro i; ring]
      rw [← mul_sum, hxn, mul_one]
    simp only [normSq_mul, hconj, interpolate, mul_add, sum_add_distrib]
    rw [hright, hleft]
  simpa only [Fintype.sum_prod_type] using
    (sumEntropyBound (ι := Fin n × Fin n) (fun ij => a ij.1) (fun ij => b ij.2)
      (fun ij => W ij.1 ij.2) (fun ij => x ij.1 * star (y ij.2)) p q
      (fun ij => ha ij.1) (fun ij => hb ij.2) hp0 hq0 (fun ij => hs ij.1 ij.2) hsupport
      (by rw [Fintype.sum_prod_type]; exact hdiff)
      (fun t => by rw [Fintype.sum_prod_type]; exact hmix t))
