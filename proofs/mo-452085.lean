import OMAStatements.S_mo_452085
open scoped Matrix Matrix.Norms.Operator Topology
open MeasureTheory Filter Topology Matrix OMA.S_mo_452085
noncomputable section

local instance (n : ℕ) : AddCommGroup (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.linftyOpNormedAddCommGroup.toAddCommGroup

local instance (n : ℕ) : Module ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.linftyOpNormedSpace.toModule

local instance (n : ℕ) : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance (n : ℕ) : PseudoMetricSpace (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace

local instance (n : ℕ) : ENormedAddMonoid (Matrix (Fin n) (Fin n) ℝ) :=
  NormedAddGroup.toENormedAddMonoid

namespace FP

variable {d : ℕ}

lemma flow_deriv_left (C : (Matrix (Fin d) (Fin d) ℝ)) (t : ℝ) :
    HasDerivAt (flow C) (-C * flow C t) t := by
  exact hasDerivAt_exp_smul_const' (-C) t

lemma flow_deriv_right (C : (Matrix (Fin d) (Fin d) ℝ)) (t : ℝ) :
    HasDerivAt (flow C) (flow C t * -C) t := by
  exact hasDerivAt_exp_smul_const (-C) t

lemma rate_deriv (C D : (Matrix (Fin d) (Fin d) ℝ)) (t : ℝ) :
    HasDerivAt (covRate C D) (-(C * covRate C D t) - covRate C D t * Cᵀ) t := by
  have h := ((flow_deriv_left C t).mul (hasDerivAt_const t D)).mul (flow_deriv_right Cᵀ t)
  change HasDerivAt (fun s => flow C s * D * flow Cᵀ s) _ t at h
  unfold covRate
  convert h using 1
  simp [sub_eq_add_neg, neg_mul, mul_neg, mul_assoc]

lemma rate_cont (C D : (Matrix (Fin d) (Fin d) ℝ)) : Continuous (covRate C D) :=
  continuous_iff_continuousAt.mpr fun t => (rate_deriv C D t).continuousAt

lemma cov_deriv (C D : (Matrix (Fin d) (Fin d) ℝ)) (t : ℝ) :
    HasDerivAt (covariance C D) ((2 : ℝ) • covRate C D t) t := by
  have hc := rate_cont C D
  exact (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t))
    hc.continuousAt).const_smul (2 : ℝ)

lemma flow_zero (C : (Matrix (Fin d) (Fin d) ℝ)) : flow C 0 = 1 := by simp [flow]

lemma cov_ode (C D : (Matrix (Fin d) (Fin d) ℝ)) (t : ℝ) :
    HasDerivAt (covariance C D)
      ((2 : ℝ) • D - C * covariance C D t - covariance C D t * Cᵀ) t := by
  let G := covRate C D
  let L : (Matrix (Fin d) (Fin d) ℝ) →L[ℝ] (Matrix (Fin d) (Fin d) ℝ) :=
    ContinuousLinearMap.mulLeftRight ℝ _ (-C) 1 -
      ContinuousLinearMap.mulLeftRight ℝ _ 1 Cᵀ
  have hL (A : (Matrix (Fin d) (Fin d) ℝ)) : L A = -(C * A) - A * Cᵀ := by
    change (-C) * A * 1 - 1 * A * Cᵀ = _
    simp
  have hInt : IntervalIntegrable G volume 0 t := (rate_cont C D).intervalIntegrable _ _
  have hDeriv (s : ℝ) : HasDerivAt G (L (G s)) s := by
    rw [hL]
    exact rate_deriv C D s
  have heq : L (∫ s in (0 : ℝ)..t, G s) = G t - D := by
    rw [← L.intervalIntegral_comp_comm hInt]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hDeriv s)
      ((L.continuous.comp (rate_cont C D)).intervalIntegrable 0 t)
    simpa [G, covRate, flow_zero] using h
  have hODE : (2 : ℝ) • G t =
      (2 : ℝ) • D - C * covariance C D t - covariance C D t * Cᵀ := by
    have hh : G t = L (∫ s in (0 : ℝ)..t, G s) + D := by
      rw [heq, sub_add_cancel]
    change (2 : ℝ) • G t = _ - C * ((2 : ℝ) • ∫ s in (0 : ℝ)..t, G s) -
      ((2 : ℝ) • ∫ s in (0 : ℝ)..t, G s) * Cᵀ
    rw [hh, hL, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_neg]
    abel
  simpa [G, hODE] using cov_deriv C D t

def entry (i j : Fin d) : (Matrix (Fin d) (Fin d) ℝ) →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

lemma det_diff : Differentiable ℝ (fun A : (Matrix (Fin d) (Fin d) ℝ) => A.det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.const_mul
  intro A
  have h := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin d)))
    (x := A) (fun j _ => (entry (σ j) j).hasFDerivAt)
  exact h.differentiableAt

lemma det_deriv {U : ℝ → (Matrix (Fin d) (Fin d) ℝ)} {U' : (Matrix (Fin d) (Fin d) ℝ)} {t : ℝ}
    (hU : HasDerivAt U U' t) (hunit : IsUnit (U t)) :
    HasDerivAt (fun s => (U s).det) ((U t).det * Matrix.trace ((U t)⁻¹ * U')) t := by
  let R := (U t)⁻¹ * U'
  let Q : ℝ → (Matrix (Fin d) (Fin d) ℝ) := fun s => U t + s • U'
  have hQ : HasDerivAt Q U' 0 := by
    have hh := (hasDerivAt_const (0 : ℝ) (U t)).add
      ((hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) U'))
    change HasDerivAt Q _ 0 at hh
    simpa using hh
  have hQ' : HasDerivAt (fun s => (Q s).det) ((U t).det * R.trace) 0 := by
    let P : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • R.map Polynomial.C).det
    have hP : HasDerivAt (fun s => P.eval s) R.trace 0 := by
      simpa only [P, Matrix.derivative_det_one_add_X_smul] using P.hasDerivAt 0
    have hmul : U t * (U t)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    have hf (s : ℝ) : (Q s).det = (U t).det * P.eval s := by
      have hfac : Q s = U t * (1 + s • R) := by
        simp only [Q, R, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← mul_assoc, hmul, one_mul]
      rw [hfac, Matrix.det_mul]
      congr 1
      unfold P
      let F : Polynomial ℝ →+* ℝ := Polynomial.evalRingHom s
      let B : Matrix (Fin d) (Fin d) (Polynomial ℝ) :=
        1 + (Polynomial.X : Polynomial ℝ) • R.map Polynomial.C
      have hh := F.map_det B
      change Polynomial.eval s B.det = (Matrix.map B F).det at hh
      change (1 + s • R).det = Polynomial.eval s B.det
      rw [hh]
      congr 1
      ext i j
      simp only [B, Matrix.add_apply, Matrix.one_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      change (if i = j then 1 else 0) + s * R i j =
        Polynomial.eval s ((if i = j then 1 else 0) + (Polynomial.X : Polynomial ℝ) * Polynomial.C (R i j))
      split_ifs <;> simp <;> ring
    simp only [hf]
    exact hP.const_mul (U t).det
  have hdiffU := ((det_diff (d := d)) (U t)).hasFDerivAt.comp_hasDerivAt t hU
  have hdiffQ := ((det_diff (d := d)) (Q 0)).hasFDerivAt.comp_hasDerivAt 0 hQ
  have eqQ : Q 0 = U t := by simp [Q]
  have hcomp := hdiffQ.unique hQ'
  rw [eqQ] at hcomp
  rw [hcomp] at hdiffU
  exact hdiffU

lemma inv_deriv {U : ℝ → (Matrix (Fin d) (Fin d) ℝ)} {U' : (Matrix (Fin d) (Fin d) ℝ)} {t : ℝ}
    (hU : HasDerivAt U U' t) (hunit : IsUnit (U t)) :
    HasDerivAt (fun s => (U s)⁻¹) (-((U t)⁻¹ * U' * (U t)⁻¹)) t := by
  rcases hunit with ⟨v, hv⟩
  have hm := hasFDerivAt_ringInverse (𝕜 := ℝ) v
  rw [hv] at hm
  have hx := hm.comp_hasDerivAt t hU
  have vinv : (↑v⁻¹ : (Matrix (Fin d) (Fin d) ℝ)) = (U t)⁻¹ := by
    rw [← hv, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  have hfun : (Ring.inverse ∘ U) = (fun s => (U s)⁻¹) :=
    funext fun s => (Matrix.nonsing_inv_eq_ringInverse _).symm
  rw [hfun] at hx
  simpa [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, vinv] using hx

end FP

namespace FP
variable {d : ℕ}

lemma quad_deriv {u v : ℝ → Vec d} {A : ℝ → (Matrix (Fin d) (Fin d) ℝ)} {du dv : Vec d} {dA : (Matrix (Fin d) (Fin d) ℝ)} {t : ℝ}
    (hu : HasDerivAt u du t) (hA : HasDerivAt A dA t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => quad (A s) (u s) (v s))
      (quad (A t) du (v t) + quad dA (u t) (v t) + quad (A t) (u t) dv) t := by
  have hp := hasDerivAt_pi.mp hu
  have hq := hasDerivAt_pi.mp hv
  have hr (i j : Fin d) : HasDerivAt (fun s => A s i j) (dA i j) t :=
    (entry i j).hasFDerivAt.comp_hasDerivAt t hA
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
    HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) =>
      (hp i).mul ((hr i j).mul (hq j))
  refine hsum.congr_deriv ?_
  change (∑ i, ∑ j, (du i * (A t i j * v t j) + u t i * (dA i j * v t j + A t i j * dv j))) = _
  simp only [Finset.sum_add_distrib, mul_add]
  ring

lemma mean_deriv (C : (Matrix (Fin d) (Fin d) ℝ)) (y : Vec d) (t : ℝ) :
    HasDerivAt (fun s => flow C s *ᵥ y) (-(C *ᵥ flow C t *ᵥ y)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) =>
    (((entry i j).hasFDerivAt.comp_hasDerivAt t (flow_deriv_left C t))).mul_const (y j)
  have he (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) : entry i j A = A i j := rfl
  have hmul := Matrix.mulVec_mulVec y C (flow C t)
  rw [hmul]
  simpa [he, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] using h

abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

lemma quad_symm {A : M d} (hA : A.IsSymm) (x y : Vec d) :
    quad A x y = quad A y x := by
  unfold quad
  have hax : x ᵥ* A = A *ᵥ x := by
    simpa only [hA.eq] using (Matrix.vecMul_transpose A x)
  rw [Matrix.dotProduct_mulVec, hax, dotProduct_comm]

lemma shift_deriv (x : Vec d) (i : Fin d) (s : ℝ) :
    HasDerivAt (shift x i) (Pi.single i 1) s := by
  have hh := (hasDerivAt_const s x).add
    ((hasDerivAt_id s).smul (hasDerivAt_const s (Pi.single i (1 : ℝ))))
  change HasDerivAt (shift x i) _ s at hh
  simpa using hh

lemma shift_zero (x : Vec d) (i : Fin d) : shift x i 0 = x := by
  simp [shift]

def velocity (C D : M d) (t : ℝ) (x y : Vec d) : Vec d :=
  (covariance C D t)⁻¹ *ᵥ (x - flow C t *ᵥ y)

lemma quad_shift_deriv (A : M d) (hA : A.IsSymm) (x m : Vec d) (i : Fin d) :
    HasDerivAt (fun s => quad A (shift x i s - m) (shift x i s - m))
      (2 * (A *ᵥ (x - m)) i) 0 := by
  have hh := (shift_deriv x i 0).sub (hasDerivAt_const (0 : ℝ) m)
  change HasDerivAt (fun s => shift x i s - m) _ 0 at hh
  have h := quad_deriv hh (hasDerivAt_const (0 : ℝ) A) hh
  simp only [shift_zero, sub_zero, quad, Matrix.zero_mulVec, dotProduct_zero,
    add_zero, single_dotProduct, one_mul] at h
  have hs : (x - m) ⬝ᵥ A *ᵥ Pi.single i 1 = (A *ᵥ (x - m)) i := by
    change quad A (x - m) (Pi.single i 1) = _
    rw [quad_symm hA]
    simp [quad, single_dotProduct]
  rw [hs, ← two_mul] at h
  exact h

lemma norm_const_pos (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef) :
    0 < (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (covariance C D t).det :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hW.det_pos)

lemma kernel_spatial (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef)
    (x y : Vec d) (i : Fin d) :
    HasDerivAt (fun s => kernel C D t (shift x i s) y)
      (-(velocity C D t x y i) * kernel C D t x y) 0 := by
  have hA := Matrix.isHermitian_iff_isSymm.mp hW.inv.isHermitian
  have hq := quad_shift_deriv _ hA x (flow C t *ᵥ y) i
  have he := ((hq.neg).div_const 2).exp
  have h := he.div_const ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (covariance C D t).det)
  change HasDerivAt (fun s => kernel C D t (shift x i s) y) _ 0 at h
  refine h.congr_deriv ?_
  let A := (covariance C D t)⁻¹
  let m := flow C t *ᵥ y
  let N := (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (covariance C D t).det
  change Real.exp (-quad A (shift x i 0 - m) (shift x i 0 - m) / 2) *
    (-(2 * (A *ᵥ (x - m)) i) / 2) / N =
      -(A *ᵥ (x - m)) i * (Real.exp (-quad A (x - m) (x - m) / 2) / N)
  rw [shift_zero]
  ring

lemma velocity_spatial (C D : M d) (t : ℝ) (x y : Vec d) (i j : Fin d) :
    HasDerivAt (fun s => velocity C D t (shift x i s) y j)
      ((covariance C D t)⁻¹ j i) 0 := by
  let A := (covariance C D t)⁻¹
  let L : Vec d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (Matrix.mulVecLin A).toContinuousLinearMap
  have hx := (shift_deriv x i 0).sub (hasDerivAt_const (0 : ℝ) (flow C t *ᵥ y))
  have h := L.hasFDerivAt.comp_hasDerivAt 0 hx
  change HasDerivAt (fun s => velocity C D t (shift x i s) y j) _ 0 at h
  change HasDerivAt _ ((A *ᵥ (Pi.single i 1 - 0)) j) _ at h
  simpa [sub_zero, Matrix.mulVec_single, Matrix.col_apply] using h

lemma kernel_spatial₂ (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef)
    (x y : Vec d) (i j : Fin d) :
    HasDerivAt (fun s => spatial (fun z => kernel C D t z y) j (shift x i s))
      ((velocity C D t x y i * velocity C D t x y j - (covariance C D t)⁻¹ j i) *
        kernel C D t x y) 0 := by
  have hh (z : Vec d) : spatial (fun z => kernel C D t z y) j z =
      -(velocity C D t z y j) * kernel C D t z y :=
    (kernel_spatial C D t hW z y j).deriv
  simp only [hh]
  have h := (velocity_spatial C D t x y i j).neg.mul (kernel_spatial C D t hW x y i)
  change HasDerivAt (fun s => -(velocity C D t (shift x i s) y j) *
    kernel C D t (shift x i s) y) _ 0 at h
  refine h.congr_deriv ?_
  simp [shift_zero]
  ring

def normalizer (C D : M d) (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (covariance C D t).det

lemma vecMul_of_symm {A : M d} (hA : A.IsSymm) (r : Vec d) : r ᵥ* A = A *ᵥ r := by
  simpa only [hA.eq] using (Matrix.vecMul_transpose A r)

lemma normalizer_deriv (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef) :
    let W := covariance C D t
    let W' := (2 : ℝ) • D - C * W - W * Cᵀ
    HasDerivAt (normalizer C D) (normalizer C D t * (W⁻¹ * W').trace / 2) t := by
  dsimp only
  let W := covariance C D t
  let W' := (2 : ℝ) • D - C * W - W * Cᵀ
  let k := (2 * Real.pi) ^ ((d : ℝ) / 2)
  have he := (det_deriv (cov_ode C D t) hW.isUnit).sqrt hW.det_pos.ne'
  have hn := he.const_mul k
  change HasDerivAt (normalizer C D) (k * (W.det * (W⁻¹ * W').trace / (2 * Real.sqrt W.det))) t at hn
  change HasDerivAt _ (k * Real.sqrt W.det * (W⁻¹ * W').trace / 2) _
  refine hn.congr_deriv ?_
  have hs : Real.sqrt W.det ≠ 0 := (Real.sqrt_pos.mpr hW.det_pos).ne'
  field_simp
  rw [Real.sq_sqrt hW.det_pos.le]
  ring

lemma inverse_quad_deriv (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef)
    (x y : Vec d) :
    let W := covariance C D t
    let W' := (2 : ℝ) • D - C * W - W * Cᵀ
    let v := velocity C D t x y
    HasDerivAt (fun s => quad (covariance C D s)⁻¹ (x - flow C s *ᵥ y) (x - flow C s *ᵥ y))
      (2 * ((C *ᵥ flow C t *ᵥ y) ⬝ᵥ v) - quad W' v v) t := by
  dsimp only
  let S := (covariance C D t)⁻¹
  let m := flow C t *ᵥ y
  let r := x - m
  let W' := (2 : ℝ) • D - C * covariance C D t - covariance C D t * Cᵀ
  let v := S *ᵥ r
  have hr := (hasDerivAt_const t x).sub (mean_deriv C y t)
  change HasDerivAt (fun s => x - flow C s *ᵥ y) (0 - -(C *ᵥ m)) t at hr
  simp only [zero_sub, neg_neg] at hr
  have h := quad_deriv hr (inv_deriv (cov_ode C D t) hW.isUnit) hr
  refine h.congr_deriv ?_
  change quad S (C *ᵥ m) r + quad (-(S * W' * S)) r r + quad S r (C *ᵥ m) =
    2 * ((C *ᵥ m) ⬝ᵥ v) - quad W' v v
  have hS := Matrix.isHermitian_iff_isSymm.mp hW.inv.isHermitian
  rw [quad_symm hS r (C *ᵥ m)]
  have he : quad (-(S * W' * S)) r r = -quad W' v v := by
    unfold quad
    rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec r (S * W') S,
      ← Matrix.mulVec_mulVec (S *ᵥ r) S W', Matrix.dotProduct_mulVec, vecMul_of_symm hS]
  rw [he]
  change ((C *ᵥ m) ⬝ᵥ v) + -quad W' v v + ((C *ᵥ m) ⬝ᵥ v) = _
  ring

lemma kernel_time_raw (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef) (x y : Vec d) :
    let W := covariance C D t
    let W' := (2 : ℝ) • D - C * W - W * Cᵀ
    let v := velocity C D t x y
    HasDerivAt (fun s => kernel C D s x y)
      ( (-(W⁻¹ * W').trace / 2 - ((C *ᵥ flow C t *ᵥ y) ⬝ᵥ v) + quad W' v v / 2) *
        kernel C D t x y) t := by
  dsimp only
  let W := covariance C D t
  let W' := (2 : ℝ) • D - C * W - W * Cᵀ
  let v := velocity C D t x y
  let E := Real.exp (-quad W⁻¹ (x - flow C t *ᵥ y) (x - flow C t *ᵥ y) / 2)
  let N := normalizer C D t
  have hN : N ≠ 0 := (norm_const_pos C D t hW).ne'
  have hq := inverse_quad_deriv C D t hW x y
  have he := ((hq.neg).div_const 2).exp
  have h := he.div (normalizer_deriv C D t hW) hN
  change HasDerivAt (fun s => kernel C D s x y) _ t at h
  refine h.congr_deriv ?_
  change (E * (-(2 * ((C *ᵥ flow C t *ᵥ y) ⬝ᵥ v) - quad W' v v) / 2) * N -
      E * (N * (W⁻¹ * W').trace / 2)) / N ^ 2 =
    (-(W⁻¹ * W').trace / 2 - ((C *ᵥ flow C t *ᵥ y) ⬝ᵥ v) + quad W' v v / 2) * (E / N)
  field_simp
  ring

def rhs (C D : M d) (t : ℝ) (x y : Vec d) : ℝ :=
  let S := (covariance C D t)⁻¹
  let v := velocity C D t x y
  quad D v v - (D * S).trace + C.trace - ((C *ᵥ x) ⬝ᵥ v)

lemma simplify_time (C D W : M d) (hW : W.PosDef) (x m : Vec d) :
    let S := W⁻¹
    let W' := (2 : ℝ) • D - C * W - W * Cᵀ
    let v := S *ᵥ (x - m)
    (-(S * W').trace / 2 - ((C *ᵥ m) ⬝ᵥ v) + quad W' v v / 2) =
      quad D v v - (D * S).trace + C.trace - ((C *ᵥ x) ⬝ᵥ v) := by
  dsimp only
  let S := W⁻¹
  let W' := (2 : ℝ) • D - C * W - W * Cᵀ
  let r := x - m
  let v := S *ᵥ r
  change -(S * W').trace / 2 - ((C *ᵥ m) ⬝ᵥ v) + quad W' v v / 2 =
    quad D v v - (D * S).trace + C.trace - ((C *ᵥ x) ⬝ᵥ v)
  have hdet := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hSW : S * W = 1 := Matrix.nonsing_inv_mul W hdet
  have hWS : W * S = 1 := Matrix.mul_nonsing_inv W hdet
  have htrace : (S * W').trace = 2 * (D * S).trace - C.trace - C.trace := by
    have hc : (S * (C * W)).trace = C.trace := by
      rw [← mul_assoc, Matrix.trace_mul_comm (S * C) W, ← mul_assoc, hWS, one_mul]
    have ht : (S * (W * Cᵀ)).trace = C.trace := by
      rw [← mul_assoc, hSW, one_mul, Matrix.trace_transpose]
    simp only [W', Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      hc, ht, smul_eq_mul, Matrix.trace_mul_comm S D]
  have hv : W *ᵥ v = r := by
    simp [v, hWS]
  have hcq : quad (C * W) v v = (C *ᵥ r) ⬝ᵥ v := by
    unfold quad
    rw [← Matrix.mulVec_mulVec v C W, hv, dotProduct_comm]
  have htq : quad (W * Cᵀ) v v = (C *ᵥ r) ⬝ᵥ v := by
    have hsymm := Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
    have he : W * Cᵀ = (C * W)ᵀ := by simp [Matrix.transpose_mul, hsymm.eq]
    rw [he]
    unfold quad
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm v,
      ← Matrix.dotProduct_mulVec]
    exact hcq
  have hq : quad W' v v = 2 * quad D v v - (C *ᵥ r) ⬝ᵥ v - (C *ᵥ r) ⬝ᵥ v := by
    dsimp only [W', quad] at hcq htq ⊢
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hcq, htq]
  have hm : (C *ᵥ m) ⬝ᵥ v + (C *ᵥ r) ⬝ᵥ v = (C *ᵥ x) ⬝ᵥ v := by
    rw [← add_dotProduct, ← Matrix.mulVec_add, add_comm m r]
    simp [r]
  rw [htrace, hq]
  linarith

lemma kernel_time (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef) (x y : Vec d) :
    HasDerivAt (fun s => kernel C D s x y) (rhs C D t x y * kernel C D t x y) t := by
  refine (kernel_time_raw C D t hW x y).congr_deriv ?_
  congr 1
  exact simplify_time C D (covariance C D t) hW x (flow C t *ᵥ y)

lemma continuous_mulVec_entries {X : Type*} [TopologicalSpace X]
    {A : X → M d} {r : X → Vec d} (hA : Continuous A) (hr : Continuous r) :
    Continuous (fun z => A z *ᵥ r z) := by
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply continuous_finsetSum
  intro j _
  exact (((entry i j).continuous).comp hA).mul ((continuous_apply j).comp hr)

lemma continuous_dot {X : Type*} [TopologicalSpace X]
    {u v : X → Vec d} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun z => u z ⬝ᵥ v z) := by
  simp only [dotProduct]
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hv)

lemma continuous_quad {X : Type*} [TopologicalSpace X]
    {A : X → M d} {u v : X → Vec d} (hA : Continuous A) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun z => quad (A z) (u z) (v z)) :=
  continuous_dot hu (continuous_mulVec_entries hA hv)

lemma kernel_continuous_pair (C D : M d) (t : ℝ) :
    Continuous (fun p : Vec d × Vec d => kernel C D t p.1 p.2) := by
  unfold kernel
  dsimp only
  have hr : Continuous (fun p : Vec d × Vec d => p.1 - flow C t *ᵥ p.2) :=
    continuous_fst.sub (continuous_mulVec_entries continuous_const continuous_snd)
  exact (Real.continuous_exp.comp ((continuous_quad continuous_const hr hr).neg.div_const 2)).div_const _

lemma velocity_continuous_pair (C D : M d) (t : ℝ) :
    Continuous (fun p : Vec d × Vec d => velocity C D t p.1 p.2) := by
  exact continuous_mulVec_entries continuous_const
    (continuous_fst.sub (continuous_mulVec_entries continuous_const continuous_snd))

lemma rhs_continuous_pair (C D : M d) (t : ℝ) :
    Continuous (fun p : Vec d × Vec d => rhs C D t p.1 p.2) := by
  unfold rhs
  dsimp only
  have hv := velocity_continuous_pair C D t
  exact (((continuous_quad continuous_const hv hv).sub continuous_const).add continuous_const).sub
    (continuous_dot (continuous_mulVec_entries continuous_const continuous_fst) hv)

lemma integrable_bounded_weight {f u : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hu : Integrable u) (c : ℝ) (hbound : ∀ y, ‖f y‖ ≤ c) :
    Integrable (fun y => f y * u y) := by
  refine (hu.norm.const_mul c).mono' (hf.mul hu.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound y) (norm_nonneg _)

lemma weighted_derivative {K K' : ℝ → Vec d → ℝ} {S : Set ℝ} {t : ℝ}
    (hS : S ∈ 𝓝 t) (ht : t ∈ S) (u : Vec d → ℝ) (hu : Integrable u)
    (hm : ∀ s ∈ S, Continuous (K s)) (hm' : Continuous (K' t))
    (hderiv : ∀ s ∈ S, ∀ y, HasDerivAt (fun a => K a y) (K' s y) s)
    (b b' : ℝ) (h₁ : ∀ y, ‖K t y‖ ≤ b) (h₂ : ∀ s ∈ S, ∀ y, ‖K' s y‖ ≤ b') :
    Integrable (fun y => K' t y * u y) ∧
      HasDerivAt (fun s => ∫ y, K s y * u y) (∫ y, K' t y * u y) t := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := S)
    (μ := (volume : Measure (Vec d))) (F := fun s y => K s y * u y)
    (F' := fun s y => K' s y * u y) (bound := fun y => b' * ‖u y‖) hS ?_ ?_ ?_ ?_ (hu.norm.const_mul b') ?_
  · filter_upwards [hS] with s hs
    exact (hm s hs).aestronglyMeasurable.mul hu.aestronglyMeasurable
  · exact integrable_bounded_weight (hm t ht).aestronglyMeasurable hu b h₁
  · exact hm'.aestronglyMeasurable.mul hu.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y s hs => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h₂ s hs y) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun y s hs => (hderiv s hs y).mul_const (u y)

lemma quad_smul_both (A : M d) (r : Vec d) (a : ℝ) :
    quad A (a • r) (a • r) = a ^ 2 * quad A r r := by
  simp only [quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma inverse_continuous_on (C D : M d) {J : Set ℝ}
    (hJ : ∀ t ∈ J, (covariance C D t).PosDef) :
    ContinuousOn (fun t => (covariance C D t)⁻¹) J :=
  fun t ht => (inv_deriv (cov_ode C D t) (hJ t ht).isUnit).continuousAt.continuousWithinAt

lemma uniform_coercive (C D : M d) {J : Set ℝ} (hJc : IsCompact J)
    (hJ : ∀ t ∈ J, (covariance C D t).PosDef) :
    ∃ a : ℝ, 0 < a ∧ ∀ t ∈ J, ∀ r : Vec d,
      a * ‖r‖ ^ 2 ≤ quad (covariance C D t)⁻¹ r r := by
  let T := J ×ˢ Metric.sphere (0 : Vec d) 1
  let F : ℝ × Vec d → ℝ := fun p => quad (covariance C D p.1)⁻¹ p.2 p.2
  have hc : IsCompact T := hJc.prod (isCompact_sphere _ _)
  have hunit (r : Vec d) (hr : r ≠ 0) : ‖r‖⁻¹ • r ∈ Metric.sphere (0 : Vec d) 1 := by
    simp [Metric.mem_sphere, dist_eq_norm, norm_smul, abs_of_nonneg, norm_ne_zero_iff.mpr hr]
  by_cases hn : T.Nonempty
  · have hcont : ContinuousOn F T := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply continuous_quad
      · have hp : Continuous (fun p : T => p.val.1) := continuous_subtype_val.fst
        have hmap : Set.MapsTo (fun p : T => p.val.1) Set.univ J :=
          fun p _ => (show p.val ∈ J ×ˢ Metric.sphere (0 : Vec d) 1 from p.property).1
        exact continuousOn_univ.mp ((inverse_continuous_on C D hJ).comp hp.continuousOn hmap)
      · exact continuous_subtype_val.snd
      · exact continuous_subtype_val.snd
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hn hcont
    have hp' : p.2 ≠ 0 := by
      have hh : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hp.2
      intro he
      simp [he] at hh
    have ha : 0 < F p := by
      simpa [F, quad] using (hJ p.1 hp.1).inv.dotProduct_mulVec_pos hp'
    refine ⟨F p, ha, fun t ht r => ?_⟩
    by_cases hr : r = 0
    · simp [hr, quad]
    have hnr : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
    have hh := hmin (show (t, ‖r‖⁻¹ • r) ∈ T from ⟨ht, hunit r hr⟩)
    change F p ≤ quad (covariance C D t)⁻¹ (‖r‖⁻¹ • r) (‖r‖⁻¹ • r) at hh
    rw [quad_smul_both, inv_pow, ← div_eq_inv_mul] at hh
    exact (le_div_iff₀ (sq_pos_of_ne_zero hnr)).mp hh
  · refine ⟨1, one_pos, fun t ht r => ?_⟩
    have hr : r = 0 := by
      by_contra he
      exact hn ⟨(t, ‖r‖⁻¹ • r), ht, hunit r he⟩
    simp [hr, quad]

lemma gaussian_polynomial_bound {a q z : ℝ} (ha : 0 < a) (hz : 0 ≤ z)
    (hq : a * z ≤ q) :
    (1 + z) * Real.exp (-q / 2) ≤ 1 + 2 / a := by
  have hB : 0 ≤ 1 + 2 / a := by positivity
  have hE : 1 + a * z / 2 ≤ Real.exp (q / 2) := by
    linarith [Real.add_one_le_exp (q / 2)]
  have he : 1 + z ≤ (1 + 2 / a) * (1 + a * z / 2) := by
    have hh : 0 ≤ (2 / a) + a * z / 2 := by positivity
    have heq : (1 + 2 / a) * (1 + a * z / 2) = 1 + z + (2 / a + a * z / 2) := by
      field_simp
      ring
    linarith
  have hh := he.trans (mul_le_mul_of_nonneg_left hE hB)
  rw [show -q / 2 = -(q / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hh

lemma dot_norm_le (u v : Vec d) : ‖u ⬝ᵥ v‖ ≤ (d : ℝ) * ‖u‖ * ‖v‖ := by
  unfold dotProduct
  calc
    ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖u‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

def gradKernel (C D : M d) (t : ℝ) (x y : Vec d) (i : Fin d) : ℝ :=
  -(velocity C D t x y i) * kernel C D t x y

def hessKernel (C D : M d) (t : ℝ) (x y : Vec d) (i j : Fin d) : ℝ :=
  (velocity C D t x y i * velocity C D t x y j - (covariance C D t)⁻¹ j i) *
    kernel C D t x y

def timeKernel (C D : M d) (t : ℝ) (x y : Vec d) : ℝ :=
  rhs C D t x y * kernel C D t x y

lemma one_basis_norm (i : Fin d) : ‖(Pi.single i (1 : ℝ) : Vec d)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro j
  by_cases h : j = i <;> simp [Pi.single_apply, h]

lemma opNorm_entry_le (A : M d) (i j : Fin d) : ‖A i j‖ ≤ ‖A‖ := by
  let e : Vec d := Pi.single j 1
  have h := (norm_le_pi_norm (A *ᵥ e) i).trans (Matrix.linfty_opNorm_mulVec A e)
  have he : (A *ᵥ e) i = A i j := by simp [e, Matrix.mulVec_single, Matrix.col_apply]
  rw [he] at h
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left (one_basis_norm j) (norm_nonneg A))

lemma uniform_kernel_bounds (C D : M d) (x₀ : Vec d) {J : Set ℝ}
    (hc : IsCompact J) (hn : J.Nonempty) (hJ : ∀ t ∈ J, (covariance C D t).PosDef) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ J,
      (∀ x y : Vec d, ‖kernel C D t x y‖ ≤ B ∧
        (∀ i, ‖gradKernel C D t x y i‖ ≤ B) ∧ (∀ i j, ‖hessKernel C D t x y i j‖ ≤ B)) ∧
      (∀ y : Vec d, ‖timeKernel C D t x₀ y‖ ≤ B) := by
  let S := fun t => (covariance C D t)⁻¹
  let N := normalizer C D
  let f := fun t => 1 + ‖S t‖ + ‖(N t)⁻¹‖ + ‖(D * S t).trace‖
  have hSc : ContinuousOn S J := inverse_continuous_on C D hJ
  have hNc : ContinuousOn (fun t => (N t)⁻¹) J := fun t ht =>
    ((normalizer_deriv C D t (hJ t ht)).inv (norm_const_pos C D t (hJ t ht)).ne').continuousAt.continuousWithinAt
  have hTc : ContinuousOn (fun t => (D * S t).trace) J := by
    unfold Matrix.trace
    apply continuousOn_finsetSum
    intro i _
    exact (entry i i).continuous.comp_continuousOn (continuousOn_const.mul hSc)
  have hf : ContinuousOn f J := ((continuousOn_const.add hSc.norm).add hNc.norm).add hTc.norm
  obtain ⟨t₀, ht₀, hm⟩ := hc.exists_isMaxOn hn hf
  let b := f t₀
  have hb : 1 ≤ b := by
    change 1 ≤ 1 + ‖S t₀‖ + ‖(N t₀)⁻¹‖ + ‖(D * S t₀).trace‖
    exact ((le_add_of_nonneg_right (norm_nonneg (S t₀))).trans
      (le_add_of_nonneg_right (norm_nonneg (N t₀)⁻¹))).trans
      (le_add_of_nonneg_right (norm_nonneg (D * S t₀).trace))
  have hfB (t : ℝ) (ht : t ∈ J) : ‖S t‖ ≤ b ∧ ‖(N t)⁻¹‖ ≤ b ∧ ‖(D * S t).trace‖ ≤ b := by
    have hh := hm ht
    change 1 + ‖S t‖ + ‖(N t)⁻¹‖ + ‖(D * S t).trace‖ ≤ b at hh
    exact ⟨by linarith [norm_nonneg (N t)⁻¹, norm_nonneg (D * S t).trace],
      by linarith [norm_nonneg (S t), norm_nonneg (D * S t).trace],
      by linarith [norm_nonneg (S t), norm_nonneg (N t)⁻¹]⟩
  obtain ⟨a, ha, hco⟩ := uniform_coercive C D hc hJ
  let T := (d : ℝ) * ‖D‖ * b ^ 2 + b + ‖C.trace‖ + (d : ℝ) * ‖C *ᵥ x₀‖ * b
  let Q := 1 + b + (b ^ 2 + b) + T
  have hb₀ : 0 ≤ b := by linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQ₁ : 1 ≤ Q := by dsimp [Q]; linarith [sq_nonneg b]
  have hQb : b ≤ Q := by dsimp [Q]; linarith [sq_nonneg b]
  have hQh : b ^ 2 + b ≤ Q := by dsimp [Q]; linarith
  have hQt : T ≤ Q := by dsimp [Q]; linarith [sq_nonneg b]
  let B := Q * b * (1 + 2 / a)
  refine ⟨B, by dsimp [B]; positivity, fun t ht => ?_⟩
  obtain ⟨hS, hN, htr⟩ := hfB t ht
  have hcommon (x y : Vec d) (c : ℝ)
      (h : ‖c‖ ≤ Q * (1 + ‖x - flow C t *ᵥ y‖ ^ 2)) : ‖c * kernel C D t x y‖ ≤ B := by
    let r := x - flow C t *ᵥ y
    let q := quad (S t) r r
    have hgauss := gaussian_polynomial_bound ha (sq_nonneg ‖r‖) (hco t ht r)
    rw [norm_mul]
    change ‖c‖ * ‖Real.exp (-q / 2) / N t‖ ≤ B
    rw [norm_div, Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_mul_inv, ← norm_inv]
    calc
      ‖c‖ * (Real.exp (-q / 2) * ‖(N t)⁻¹‖)
          ≤ (Q * (1 + ‖r‖ ^ 2)) * (Real.exp (-q / 2) * b) := by gcongr
      _ = Q * b * ((1 + ‖r‖ ^ 2) * Real.exp (-q / 2)) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left hgauss (by positivity)
  have hv (x y : Vec d) : ‖velocity C D t x y‖ ≤ b * ‖x - flow C t *ᵥ y‖ :=
    (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  have hr₁ (r : Vec d) : ‖r‖ ≤ 1 + ‖r‖ ^ 2 := by nlinarith [sq_nonneg (‖r‖ - 1 / 2)]
  have hr₂ (r : Vec d) : ‖r‖ ^ 2 ≤ 1 + ‖r‖ ^ 2 := by linarith
  have hr₃ (r : Vec d) : 1 ≤ 1 + ‖r‖ ^ 2 := by linarith [sq_nonneg ‖r‖]
  constructor
  · intro x y
    let r := x - flow C t *ᵥ y
    let v := velocity C D t x y
    have hcoord (i : Fin d) : ‖v i‖ ≤ b * ‖r‖ := (norm_le_pi_norm v i).trans (hv x y)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [one_mul] using hcommon x y 1 (by
        calc
          ‖(1 : ℝ)‖ = 1 * 1 := by norm_num
          _ ≤ Q * (1 + ‖r‖ ^ 2) := mul_le_mul hQ₁ (hr₃ r) zero_le_one hQ.le)
    · intro i
      apply hcommon
      rw [norm_neg]
      calc
        ‖v i‖ ≤ b * ‖r‖ := hcoord i
        _ ≤ Q * (1 + ‖r‖ ^ 2) := by gcongr <;> first | exact hQb | exact hr₁ r
    · intro i j
      apply hcommon
      have hi := (opNorm_entry_le (S t) j i).trans hS
      calc
        ‖v i * v j - S t j i‖ ≤ ‖v i‖ * ‖v j‖ + ‖S t j i‖ := by
          simpa only [norm_mul] using norm_sub_le (v i * v j) (S t j i)
        _ ≤ (b * ‖r‖) * (b * ‖r‖) + b := by gcongr <;> first | exact hcoord i | exact hcoord j
        _ = b ^ 2 * ‖r‖ ^ 2 + b * 1 := by ring
        _ ≤ b ^ 2 * (1 + ‖r‖ ^ 2) + b * (1 + ‖r‖ ^ 2) := by gcongr <;> first | exact hr₂ r | exact hr₃ r
        _ = (b ^ 2 + b) * (1 + ‖r‖ ^ 2) := by ring
        _ ≤ Q * (1 + ‖r‖ ^ 2) := mul_le_mul_of_nonneg_right hQh (by positivity)
  · intro y
    apply hcommon
    let r := x₀ - flow C t *ᵥ y
    let v := velocity C D t x₀ y
    have hDv := Matrix.linfty_opNorm_mulVec D v
    have hq : ‖quad D v v‖ ≤ (d : ℝ) * ‖D‖ * b ^ 2 * ‖r‖ ^ 2 := by
      calc
        ‖quad D v v‖ ≤ (d : ℝ) * ‖v‖ * ‖D *ᵥ v‖ := dot_norm_le _ _
        _ ≤ (d : ℝ) * (b * ‖r‖) * (‖D‖ * (b * ‖r‖)) := by
          gcongr
          · exact hv x₀ y
          · exact hDv.trans (mul_le_mul_of_nonneg_left (hv x₀ y) (norm_nonneg D))
        _ = _ := by ring
    have hl := (dot_norm_le (C *ᵥ x₀) v).trans
      (mul_le_mul_of_nonneg_left (hv x₀ y) (by positivity))
    calc
      ‖rhs C D t x₀ y‖ ≤ ‖quad D v v‖ + ‖(D * S t).trace‖ + ‖C.trace‖ +
          ‖(C *ᵥ x₀) ⬝ᵥ v‖ := by
        exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      _ ≤ (d : ℝ) * ‖D‖ * b ^ 2 * ‖r‖ ^ 2 + b * 1 + ‖C.trace‖ * 1 +
          ((d : ℝ) * ‖C *ᵥ x₀‖ * b) * ‖r‖ := by
        rw [mul_one, mul_one]
        gcongr
        simpa [mul_assoc] using hl
      _ ≤ (d : ℝ) * ‖D‖ * b ^ 2 * (1 + ‖r‖ ^ 2) + b * (1 + ‖r‖ ^ 2) +
          ‖C.trace‖ * (1 + ‖r‖ ^ 2) + ((d : ℝ) * ‖C *ᵥ x₀‖ * b) * (1 + ‖r‖ ^ 2) := by
        gcongr <;> first | exact hr₁ r | exact hr₂ r | exact hr₃ r
      _ = T * (1 + ‖r‖ ^ 2) := by dsimp [T]; ring
      _ ≤ Q * (1 + ‖r‖ ^ 2) := mul_le_mul_of_nonneg_right hQt (by positivity)

lemma gradKernel_continuous_pair (C D : M d) (t : ℝ) (i : Fin d) :
    Continuous (fun p : Vec d × Vec d => gradKernel C D t p.1 p.2 i) := by
  unfold gradKernel
  exact ((continuous_apply i).comp (velocity_continuous_pair C D t)).neg.mul
    (kernel_continuous_pair C D t)

lemma hessKernel_continuous_pair (C D : M d) (t : ℝ) (i j : Fin d) :
    Continuous (fun p : Vec d × Vec d => hessKernel C D t p.1 p.2 i j) := by
  unfold hessKernel
  exact ((((continuous_apply i).comp (velocity_continuous_pair C D t)).mul
    ((continuous_apply j).comp (velocity_continuous_pair C D t))).sub continuous_const).mul
      (kernel_continuous_pair C D t)

lemma timeKernel_continuous_pair (C D : M d) (t : ℝ) :
    Continuous (fun p : Vec d × Vec d => timeKernel C D t p.1 p.2) :=
  (rhs_continuous_pair C D t).mul (kernel_continuous_pair C D t)

lemma shift_shift (x : Vec d) (i : Fin d) (s u : ℝ) :
    shift (shift x i s) i u = shift x i (s + u) := by
  unfold shift
  rw [add_smul, add_assoc]

lemma shift_derivative {f : Vec d → ℝ} {a : Vec d → ℝ} (i : Fin d)
    (h : ∀ x, HasDerivAt (fun z => f (shift x i z)) (a x) 0) (x : Vec d) (s : ℝ) :
    HasDerivAt (fun z => f (shift x i z)) (a (shift x i s)) s := by
  have hi : HasDerivAt (fun z : ℝ => z - s) 1 s := (hasDerivAt_id s).sub_const s
  have ho : HasDerivAt (fun z => f (shift (shift x i s) i z)) (a (shift x i s)) (s - s) := by
    simpa only [sub_self] using h (shift x i s)
  have hh := ho.comp (h := fun z : ℝ => z - s) s hi
  have he : (fun z => f (shift (shift x i s) i z)) ∘ (fun z => z - s) =
      fun z => f (shift x i z) := by
    funext z
    dsimp
    rw [shift_shift, show s + (z - s) = z by ring]
  change HasDerivAt ((fun z => f (shift (shift x i s) i z)) ∘ (fun z => z - s)) _ s at hh
  rw [he] at hh
  simpa using hh

set_option maxHeartbeats 1600000 in
lemma grad_solution (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef)
    (u : Vec d → ℝ) (hu : Integrable u) (x : Vec d) (i : Fin d) :
    Integrable (fun y => gradKernel C D t x y i * u y) ∧
    HasDerivAt (fun s => solution C D u t (shift x i s)) (∫ y, gradKernel C D t x y i * u y) 0 := by
  obtain ⟨B, -, hB⟩ := uniform_kernel_bounds C D x (J := {t})
    isCompact_singleton (Set.singleton_nonempty t) (by simpa using hW)
  have hb := (hB t (Set.mem_singleton t)).1
  have h := weighted_derivative
    (K := fun s y => kernel C D t (shift x i s) y)
    (K' := fun s y => gradKernel C D t (shift x i s) y i)
    (S := Set.univ) (t := 0) Filter.univ_mem (Set.mem_univ _) u hu
    (fun s _ => (kernel_continuous_pair C D t).comp (continuous_const.prodMk continuous_id))
    ((gradKernel_continuous_pair C D t i).comp (continuous_const.prodMk continuous_id))
    (fun s _ y => shift_derivative (f := fun z => kernel C D t z y)
      (a := fun z => gradKernel C D t z y i) i (fun z => kernel_spatial C D t hW z y i) x s)
    B B (fun y => (hb _ y).1) (fun s _ y => (hb _ y).2.1 i)
  simpa [shift_zero, solution] using h

set_option maxHeartbeats 1600000 in
lemma hess_solution (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef)
    (u : Vec d → ℝ) (hu : Integrable u) (x : Vec d) (i j : Fin d) :
    Integrable (fun y => hessKernel C D t x y i j * u y) ∧
    HasDerivAt (fun s => spatial (solution C D u t) j (shift x i s))
      (∫ y, hessKernel C D t x y i j * u y) 0 := by
  obtain ⟨B, -, hB⟩ := uniform_kernel_bounds C D x (J := {t})
    isCompact_singleton (Set.singleton_nonempty t) (by simpa using hW)
  have hb := (hB t (Set.mem_singleton t)).1
  have hg (z : Vec d) : spatial (solution C D u t) j z = ∫ y, gradKernel C D t z y j * u y :=
    (grad_solution C D t hW u hu z j).2.deriv
  have hk (y z : Vec d) : spatial (fun x => kernel C D t x y) j z = gradKernel C D t z y j :=
    (kernel_spatial C D t hW z y j).deriv
  have hh (y z : Vec d) :
      HasDerivAt (fun s => gradKernel C D t (shift z i s) y j) (hessKernel C D t z y i j) 0 := by
    simpa only [hk, hessKernel] using (kernel_spatial₂ C D t hW z y i j)
  have h := weighted_derivative
    (K := fun s y => gradKernel C D t (shift x i s) y j)
    (K' := fun s y => hessKernel C D t (shift x i s) y i j)
    (S := Set.univ) (t := 0) Filter.univ_mem (Set.mem_univ _) u hu
    (fun s _ => (gradKernel_continuous_pair C D t j).comp (continuous_const.prodMk continuous_id))
    ((hessKernel_continuous_pair C D t i j).comp (continuous_const.prodMk continuous_id))
    (fun s _ y => shift_derivative (f := fun z => gradKernel C D t z y j)
      (a := fun z => hessKernel C D t z y i j) i (hh y) x s)
    B B (fun y => (hb _ y).2.1 j) (fun s _ y => (hb _ y).2.2 i j)
  simpa only [hg, shift_zero] using h

set_option maxHeartbeats 500000 in
lemma time_solution (C D : M d) (hW : ∀ t > 0, (covariance C D t).PosDef)
    (u : Vec d → ℝ) (hu : Integrable u) (t : ℝ) (ht : 0 < t) (x : Vec d) :
    Integrable (fun y => timeKernel C D t x y * u y) ∧
    HasDerivAt (fun s => solution C D u s x) (∫ y, timeKernel C D t x y * u y) t := by
  let J := Set.Icc (t / 2) (t + 1)
  have ht₁ : t / 2 < t := div_lt_self ht (by norm_num)
  have ht₂ : t < t + 1 := lt_add_of_pos_right t zero_lt_one
  have htJ : t ∈ J := ⟨ht₁.le, ht₂.le⟩
  have hpos : 0 < t / 2 := div_pos ht (by norm_num)
  have hJ : ∀ s ∈ J, (covariance C D s).PosDef := by
    intro s hs
    have hs' : t / 2 ≤ s := hs.1
    exact hW s (hpos.trans_le hs')
  have hn : J ∈ 𝓝 t := Icc_mem_nhds ht₁ ht₂
  have hcomp : IsCompact J := isCompact_Icc
  obtain ⟨B, -, hB⟩ := uniform_kernel_bounds C D x hcomp ⟨t, htJ⟩ hJ
  have hp : Continuous (fun y : Vec d => (x, y)) := continuous_const.prodMk continuous_id
  have hm (s : ℝ) (_ : s ∈ J) : Continuous (fun y => kernel C D s x y) := by
    simpa only [Function.comp_def] using (kernel_continuous_pair C D s).comp hp
  have hm' : Continuous (fun y => timeKernel C D t x y) := by
    simpa only [Function.comp_def] using (timeKernel_continuous_pair C D t).comp hp
  have hdiff (s : ℝ) (hs : s ∈ J) (y : Vec d) :
      HasDerivAt (fun a => kernel C D a x y) (timeKernel C D s x y) s :=
    kernel_time C D s (hJ s hs) x y
  unfold solution
  exact weighted_derivative (K := fun s y => kernel C D s x y)
    (K' := fun s y => timeKernel C D s x y)
    hn htJ u hu hm hm' hdiff
    B B (fun y => ((hB t htJ).1 x y).1) (fun s hs y => (hB s hs).2 y)

lemma kernel_rhs (C D : M d) (t : ℝ) (x y : Vec d) :
    timeKernel C D t x y = (∑ i, ∑ j, D i j * hessKernel C D t x y i j) +
      C.trace * kernel C D t x y + ∑ i, (C *ᵥ x) i * gradKernel C D t x y i := by
  let S := (covariance C D t)⁻¹
  let v := velocity C D t x y
  let K := kernel C D t x y
  have hh (i j : Fin d) : D i j * hessKernel C D t x y i j =
      (D i j * (v i * v j) - D i j * S j i) * K := by
    change D i j * ((v i * v j - S j i) * K) = _
    ring
  have hg (i : Fin d) : (C *ᵥ x) i * gradKernel C D t x y i =
      -((C *ᵥ x) i * v i) * K := by
    change (C *ᵥ x) i * (-v i * K) = _
    ring
  have hq : (∑ i, ∑ j, D i j * (v i * v j)) = quad D v v := by
    simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
    congr 1
    ext i
    congr 1
    ext j
    ring
  have ht : (∑ i, ∑ j, D i j * S j i) = (D * S).trace := rfl
  change (quad D v v - (D * S).trace + C.trace - ((C *ᵥ x) ⬝ᵥ v)) * K = _
  simp only [hh, hg, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, hq, ht]
  change _ = (quad D v v - (D * S).trace) * K + C.trace * K + -((C *ᵥ x) ⬝ᵥ v) * K
  ring

lemma integral_add3 {f g h : Vec d → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ y, f y + g y + h y) = (∫ y, f y) + (∫ y, g y) + (∫ y, h y) := by
  calc
    (∫ y, f y + g y + h y) = (∫ y, f y + g y) + (∫ y, h y) :=
      integral_add (hf.add hg) hh
    _ = _ := by rw [integral_add hf hg]

set_option maxHeartbeats 1600000 in
lemma solution_pde (C D : M d) (hW : ∀ t > 0, (covariance C D t).PosDef)
    (u : Vec d → ℝ) (hu : Integrable u) (t : ℝ) (ht : 0 < t) (x : Vec d) :
    HasDerivAt (fun s => solution C D u s x) (pdeRHS C D (solution C D u t) x) t := by
  obtain ⟨B, -, hB⟩ := uniform_kernel_bounds C D x (J := {t})
    isCompact_singleton (Set.singleton_nonempty t) (by simpa using hW t ht)
  have hc := (kernel_continuous_pair C D t).comp
    (continuous_const.prodMk continuous_id : Continuous (fun y : Vec d => (x, y)))
  have hK : Integrable (fun y => kernel C D t x y * u y) :=
    integrable_bounded_weight hc.aestronglyMeasurable hu B
      (fun y => (((hB t (Set.mem_singleton t)).1) x y).1)
  have hG (i : Fin d) := grad_solution C D t (hW t ht) u hu x i
  have hH (i j : Fin d) := hess_solution C D t (hW t ht) u hu x i j
  have hTime := (time_solution C D hW u hu t ht x).2
  refine hTime.congr_deriv ?_
  have hG' (i : Fin d) : spatial (solution C D u t) i x = ∫ y, gradKernel C D t x y i * u y :=
    (hG i).2.deriv
  have hH' (i j : Fin d) : spatial (spatial (solution C D u t) j) i x =
      ∫ y, hessKernel C D t x y i j * u y := (hH i j).2.deriv
  have hiH (i j : Fin d) : Integrable (fun y => D i j * (hessKernel C D t x y i j * u y)) :=
    (hH i j).1.const_mul (D i j)
  have hiG (i : Fin d) : Integrable (fun y => (C *ᵥ x) i * (gradKernel C D t x y i * u y)) :=
    (hG i).1.const_mul ((C *ᵥ x) i)
  have hiHsum (i : Fin d) : Integrable (fun y => ∑ j, D i j * (hessKernel C D t x y i j * u y)) :=
    integrable_finsetSum _ (fun j _ => hiH i j)
  have hiHsum₂ : Integrable (fun y => ∑ i, ∑ j, D i j * (hessKernel C D t x y i j * u y)) :=
    integrable_finsetSum _ (fun i _ => hiHsum i)
  have hiGsum : Integrable (fun y => ∑ i, (C *ᵥ x) i * (gradKernel C D t x y i * u y)) :=
    integrable_finsetSum _ (fun i _ => hiG i)
  simp only [pdeRHS, hG', hH', solution]
  calc
    (∫ y, timeKernel C D t x y * u y) =
        ∫ y, (∑ i, ∑ j, D i j * (hessKernel C D t x y i j * u y)) +
          C.trace * (kernel C D t x y * u y) +
          ∑ i, (C *ᵥ x) i * (gradKernel C D t x y i * u y) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        dsimp only
        rw [kernel_rhs, add_mul, add_mul]
        simp only [Finset.sum_mul, mul_assoc]
    _ = _ := by
      have hh (i : Fin d) : (∫ y, ∑ j, D i j * (hessKernel C D t x y i j * u y)) =
          ∑ j, ∫ y, D i j * (hessKernel C D t x y i j * u y) :=
        integral_finsetSum _ (fun j _ => hiH i j)
      rw [integral_add3 hiHsum₂ (hK.const_mul C.trace) hiGsum,
        integral_finsetSum _ (fun i _ => hiHsum i),
        integral_finsetSum _ (fun i _ => hiG i)]
      simp_rw [hh, integral_const_mul]

def covarianceFactor (W : M d) : M d := by
  classical
  exact if h : W.PosDef then
    (h.isHermitian.eigenvectorUnitary : M d) *
      Matrix.diagonal (fun i => Real.sqrt (h.isHermitian.eigenvalues i))
  else 0

lemma covarianceFactor_mul_transpose (W : M d) (hW : W.PosDef) :
    covarianceFactor W * (covarianceFactor W)ᵀ = W := by
  classical
  unfold covarianceFactor
  rw [dif_pos hW]
  let U : M d := hW.isHermitian.eigenvectorUnitary
  let L : Fin d → ℝ := hW.isHermitian.eigenvalues
  change (U * Matrix.diagonal (fun i => Real.sqrt (L i))) *
      (U * Matrix.diagonal (fun i => Real.sqrt (L i)))ᵀ = W
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← mul_assoc, mul_assoc U,
    Matrix.diagonal_mul_diagonal]
  have hsq (i : Fin d) : Real.sqrt (L i) * Real.sqrt (L i) = L i :=
    Real.mul_self_sqrt (hW.eigenvalues_pos i).le
  simp only [hsq]
  have hs := hW.isHermitian.spectral_theorem
  simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id,
    id_eq, U, L] using hs.symm

lemma quad_of_factor (W A : M d) (hW : W.PosDef) (hA : A * Aᵀ = W) (z : Vec d) :
    quad W⁻¹ (A *ᵥ z) (A *ᵥ z) = z ⬝ᵥ z := by
  have hd : W.det = A.det ^ 2 := by rw [← hA, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have hdet : A.det ≠ 0 := by
    intro he
    have hh := hW.det_pos
    rw [hd, he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
    exact (lt_irrefl _ hh)
  have ha := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
  have hat := Matrix.mul_nonsing_inv Aᵀ (by simpa only [Matrix.det_transpose] using isUnit_iff_ne_zero.mpr hdet)
  have hI : Aᵀ * (W⁻¹ * A) = 1 := by
    rw [← hA, Matrix.mul_inv_rev, mul_assoc (Aᵀ)⁻¹, ha, mul_one, hat]
  calc
    quad W⁻¹ (A *ᵥ z) (A *ᵥ z) = (A *ᵥ z) ⬝ᵥ ((W⁻¹ * A) *ᵥ z) := by
      simp only [quad, Matrix.mulVec_mulVec]
    _ = z ⬝ᵥ Aᵀ *ᵥ ((W⁻¹ * A) *ᵥ z) := by
      rw [Matrix.dotProduct_mulVec z Aᵀ, Matrix.vecMul_transpose]
    _ = z ⬝ᵥ z := by rw [Matrix.mulVec_mulVec, hI, Matrix.one_mulVec]

def stdGauss (z : Vec d) : ℝ :=
  Real.exp (-(z ⬝ᵥ z) / 2) / ((2 * Real.pi) ^ ((d : ℝ) / 2))

lemma stdGauss_pos (z : Vec d) : 0 < stdGauss z := by
  unfold stdGauss
  positivity

lemma stdGauss_cont : Continuous (@stdGauss d) :=
  (Real.continuous_exp.comp ((continuous_dot continuous_id continuous_id).neg.div_const 2)).div_const _

lemma stdGauss_exp_prod (z : Vec d) :
    Real.exp (-(z ⬝ᵥ z) / 2) = ∏ i : Fin d, Real.exp (-(1 / 2) * (z i) ^ 2) := by
  rw [← Real.exp_sum]
  congr 1
  unfold dotProduct
  rw [← Finset.mul_sum]
  calc
    -(∑ i, z i * z i) / 2 = -(1 / 2) * ∑ i, z i * z i := by ring
    _ = -(1 / 2) * ∑ i, (z i) ^ 2 := by simp only [pow_two]

lemma stdGauss_integrable (d : ℕ) : Integrable (@stdGauss d) := by
  unfold stdGauss
  simp_rw [stdGauss_exp_prod, div_eq_mul_inv]
  exact (Integrable.fintype_prod (μ := fun _ : Fin d => volume) fun _ =>
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mul_const _

lemma stdGauss_integral (d : ℕ) : (∫ z, @stdGauss d z) = 1 := by
  unfold stdGauss
  simp_rw [stdGauss_exp_prod, div_eq_mul_inv]
  have hprod : (∫ z : Vec d, ∏ i : Fin d, Real.exp (-(1 / 2) * (z i) ^ 2)) =
      (∫ z : ℝ, Real.exp (-(1 / 2) * z ^ 2)) ^ d :=
    by simpa only [Fintype.card_fin] using
      (integral_fintype_prod_volume_eq_pow (ι := Fin d) (fun z : ℝ => Real.exp (-(1 / 2) * z ^ 2)))
  simp only [div_eq_mul_inv] at hprod
  rw [integral_mul_const, hprod]
  have hg := integral_gaussian (1 / 2)
  simp only [div_eq_mul_inv] at hg
  rw [hg]
  have hbase : 0 < (2 * Real.pi : ℝ) := by positivity
  have h : Real.sqrt (Real.pi / (1 / 2)) ^ d = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    rw [show (Real.pi / (1 / 2)) = 2 * Real.pi by ring, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
    congr 1
    ring
  simp only [div_eq_mul_inv] at h
  rw [h]
  exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hbase _).ne'

lemma kernel_change_variables (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef)
    (y : Vec d) (g : Vec d → ℝ) (hg : Continuous g) :
    let A := covarianceFactor (covariance C D t)
    let m := flow C t *ᵥ y
    (∫ x, kernel C D t x y * g x) = ∫ z, stdGauss z * g (m + A *ᵥ z) := by
  dsimp only
  let W := covariance C D t
  let A := covarianceFactor W
  let m := flow C t *ᵥ y
  let k := (2 * Real.pi) ^ ((d : ℝ) / 2)
  have hf := covarianceFactor_mul_transpose W hW
  have hd : W.det = A.det ^ 2 := by rw [← hf, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have ha : A.det ≠ 0 := by
    intro he
    have h := hW.det_pos
    rw [hd, he] at h
    norm_num at h
  have hs : Real.sqrt W.det = |A.det| := by rw [hd, Real.sqrt_sq_eq_abs]
  let F : Vec d → ℝ := fun x => kernel C D t (m + x) y * g (m + x)
  have hF : Continuous F := by
    have hm : Continuous (fun x : Vec d => m + x) := continuous_const.add continuous_id
    exact ((kernel_continuous_pair C D t).comp (hm.prodMk continuous_const)).mul (hg.comp hm)
  have hL : Continuous (Matrix.toLin' A) := (Matrix.toLin' A).continuous_of_finiteDimensional
  have he := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Vec d)))
    hL.measurable hF.stronglyMeasurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi ha, integral_smul_measure] at he
  have hfalse : (ENNReal.ofReal |A.det⁻¹|).toReal = |A.det|⁻¹ := by
    simp [abs_inv]
  rw [hfalse, smul_eq_mul] at he
  have hF' : (∫ z, F z) = ∫ x, kernel C D t x y * g x :=
    integral_add_left_eq_self (fun x => kernel C D t x y * g x) m
  rw [hF'] at he
  have hE (z : Vec d) : F (Matrix.toLin' A z) = |A.det|⁻¹ * (stdGauss z * g (m + A *ᵥ z)) := by
    have hr : m + A *ᵥ z - m = A *ᵥ z := add_sub_cancel_left _ _
    change kernel C D t (m + A *ᵥ z) y * g (m + A *ᵥ z) = _
    change Real.exp (-quad W⁻¹ (m + A *ᵥ z - m) (m + A *ᵥ z - m) / 2) /
      (k * Real.sqrt W.det) * g (m + A *ᵥ z) = _
    rw [hr, quad_of_factor W A hW hf, hs]
    unfold stdGauss
    ring
  simp_rw [hE, integral_const_mul] at he
  exact mul_left_cancel₀ (inv_ne_zero (abs_ne_zero.mpr ha)) he

lemma kernel_mass (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef) (y : Vec d) :
    (∫ x, kernel C D t x y) = 1 := by
  simpa only [mul_one, stdGauss_integral] using
    (kernel_change_variables C D t hW y (fun _ => 1) continuous_const)

lemma kernel_integrable_x (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef) (y : Vec d) :
    Integrable (fun x => kernel C D t x y) := by
  by_contra h
  have hm := kernel_mass C D t hW y
  rw [integral_undef h] at hm
  norm_num at hm

def testValue (C D : M d) (g : Vec d → ℝ) (t : ℝ) (y : Vec d) : ℝ :=
  ∫ z, stdGauss z * g (flow C t *ᵥ y + covarianceFactor (covariance C D t) *ᵥ z)

lemma kernel_nonneg (C D : M d) (t : ℝ) (hW : (covariance C D t).PosDef) (x y : Vec d) :
    0 ≤ kernel C D t x y :=
  div_nonneg (Real.exp_pos _).le (norm_const_pos C D t hW).le

lemma test_identity (C D : M d) (u : Vec d → ℝ) (hu : Integrable u) (t : ℝ)
    (hW : (covariance C D t).PosDef) (g : Vec d → ℝ) (hg : Continuous g)
    (b : ℝ) (hb : ∀ x, ‖g x‖ ≤ b) :
    (∫ x, solution C D u t x * g x) = ∫ y, u y * testValue C D g t y := by
  let μ : Measure (Vec d) := volume
  let F : Vec d × Vec d → ℝ := fun p => kernel C D t p.1 p.2 * u p.2
  have hm : AEStronglyMeasurable F (μ.prod μ) :=
    (kernel_continuous_pair C D t).aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_snd
  have hi : Integrable F (μ.prod μ) := by
    refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun y => (kernel_integrable_x C D t hW y).mul_const (u y)
    · have h (y : Vec d) : (∫ x, ‖F (x, y)‖ ∂μ) = ‖u y‖ := by
        simp only [F, norm_mul, Real.norm_of_nonneg (kernel_nonneg C D t hW _ _)]
        rw [integral_mul_const, kernel_mass C D t hW y, one_mul]
      simpa only [h] using hu.norm
  let T : Vec d × Vec d → ℝ := fun p => F p * g p.1
  have hT : Integrable T (μ.prod μ) := by
    refine (hi.norm.const_mul b).mono' (hm.mul (hg.comp continuous_fst).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun p => by
      change ‖F p * g p.1‖ ≤ b * ‖F p‖
      rw [norm_mul, mul_comm b]
      exact mul_le_mul_of_nonneg_left (hb p.1) (norm_nonneg _)
  calc
    (∫ x, solution C D u t x * g x) = ∫ x, ∫ y, T (x, y) := by
      simp only [solution, T, F, integral_mul_const]
    _ = ∫ y, ∫ x, T (x, y) := integral_integral_swap hT
    _ = ∫ y, u y * testValue C D g t y := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        have h (x : Vec d) : T (x, y) = u y * (kernel C D t x y * g x) := by
          unfold T F
          ring
        simp_rw [h, integral_const_mul, kernel_change_variables C D t hW y g hg, testValue]

lemma covariance_zero (C D : M d) : covariance C D 0 = 0 := by simp [covariance]

lemma covarianceFactor_entry_bound (W : M d) (hW : W.PosDef) (i j : Fin d) :
    ‖covarianceFactor W i j‖ ≤ Real.sqrt (W i i) := by
  let A := covarianceFactor W
  have hh : W i i = ∑ k, (A i k) ^ 2 := by
    conv_lhs => rw [← covarianceFactor_mul_transpose W hW]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two, A]
  change |A i j| ≤ Real.sqrt (W i i)
  apply Real.abs_le_sqrt
  rw [hh]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)

lemma covarianceFactor_mulVec_limit (C D : M d) (hW : ∀ t > 0, (covariance C D t).PosDef) (z : Vec d) :
    Tendsto (fun t => covarianceFactor (covariance C D t) *ᵥ z) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hcov : Tendsto (covariance C D) (𝓝 (0 : ℝ)) (𝓝 (0 : M d)) := by
    have hh := (cov_ode C D 0).continuousAt
    change Tendsto (covariance C D) (𝓝 0) (𝓝 (covariance C D 0)) at hh
    simpa only [covariance_zero] using hh
  have hentry (i j : Fin d) :
      Tendsto (fun t => covarianceFactor (covariance C D t) i j) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => Real.sqrt (covariance C D t i i))
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht
      exact covarianceFactor_entry_bound (covariance C D t) (hW t ht) i j
    · have h := (Real.continuous_sqrt.tendsto 0).comp (((entry i i).continuous.tendsto 0).comp hcov)
      have hh := h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have he (A : M d) : entry i i A = A i i := rfl
      simpa only [Function.comp_def, Real.sqrt_zero, he] using hh
  apply tendsto_pi_nhds.2
  intro i
  have hh := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ =>
    (hentry i j).mul (tendsto_const_nhds (x := z j))
  simpa [Matrix.mulVec, dotProduct] using hh

lemma mean_limit (C : M d) (y : Vec d) :
    Tendsto (fun t => flow C t *ᵥ y) (𝓝[Set.Ioi 0] 0) (𝓝 y) := by
  have hc : Continuous (flow C) :=
    continuous_iff_continuousAt.mpr fun t => (flow_deriv_left C t).continuousAt
  have h := (continuous_mulVec_entries hc (continuous_const : Continuous (fun _ : ℝ => y))).tendsto 0
  simpa only [flow_zero, Matrix.one_mulVec] using h.mono_left nhdsWithin_le_nhds

lemma testValue_measurable (C D : M d) (g : Vec d → ℝ) (hg : Continuous g) (t : ℝ) :
    StronglyMeasurable (testValue C D g t) := by
  let μ : Measure (Vec d) := volume
  have h : Continuous (fun p : Vec d × Vec d =>
      stdGauss p.2 * g (flow C t *ᵥ p.1 + covarianceFactor (covariance C D t) *ᵥ p.2)) :=
    (stdGauss_cont.comp continuous_snd).mul (hg.comp
      ((continuous_mulVec_entries continuous_const continuous_fst).add
        (continuous_mulVec_entries continuous_const continuous_snd)))
  exact h.stronglyMeasurable.integral_prod_right' (ν := μ)

lemma testValue_bound (C D : M d) (g : Vec d → ℝ) (hg : Continuous g) (b : ℝ)
    (hb : ∀ x, ‖g x‖ ≤ b) (t : ℝ) (y : Vec d) :
    ‖testValue C D g t y‖ ≤ b := by
  let a := fun z : Vec d => g (flow C t *ᵥ y + covarianceFactor (covariance C D t) *ᵥ z)
  have hc : Continuous a :=
    hg.comp (continuous_const.add (continuous_mulVec_entries continuous_const continuous_id))
  have hi := integrable_bounded_weight hc.aestronglyMeasurable (stdGauss_integrable d) b
    (fun z => hb _)
  have hh (z : Vec d) : ‖stdGauss z * a z‖ ≤ b * stdGauss z := by
    rw [norm_mul, Real.norm_of_nonneg (stdGauss_pos z).le, mul_comm b]
    exact mul_le_mul_of_nonneg_left (hb _) (stdGauss_pos z).le
  calc
    ‖testValue C D g t y‖ ≤ ∫ z, ‖stdGauss z * a z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, b * stdGauss z := integral_mono (by simpa only [mul_comm] using hi.norm)
      ((stdGauss_integrable d).const_mul b) hh
    _ = b := by rw [integral_const_mul, stdGauss_integral, mul_one]

lemma testValue_limit (C D : M d) (hW : ∀ t > 0, (covariance C D t).PosDef)
    (g : Vec d → ℝ) (hg : Continuous g) (b : ℝ) (hb : ∀ x, ‖g x‖ ≤ b) (y : Vec d) :
    Tendsto (fun t => testValue C D g t y) (𝓝[Set.Ioi 0] 0) (𝓝 (g y)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (Vec d)))
    (l := 𝓝[Set.Ioi 0] 0)
    (F := fun t z => stdGauss z * g (flow C t *ᵥ y + covarianceFactor (covariance C D t) *ᵥ z))
    (f := fun z => stdGauss z * g y) (fun z => b * stdGauss z)
    (Filter.Eventually.of_forall fun t => ((stdGauss_cont).mul (hg.comp
      (continuous_const.add (continuous_mulVec_entries continuous_const continuous_id)))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_of_nonneg (stdGauss_pos z).le, mul_comm b]
      exact mul_le_mul_of_nonneg_left (hb _) (stdGauss_pos z).le)
    ((stdGauss_integrable d).const_mul b)
    (Filter.Eventually.of_forall fun z => by
      have hh := (mean_limit C y).add (covarianceFactor_mulVec_limit C D hW z)
      have ht := (hg.tendsto (y + 0)).comp hh
      simpa [Function.comp_def] using (tendsto_const_nhds (x := stdGauss z)).mul ht)
  simpa only [testValue, integral_mul_const, stdGauss_integral, one_mul] using h

lemma solution_initial (C D : M d) (hW : ∀ t > 0, (covariance C D t).PosDef)
    (u : Vec d → ℝ) (hu : Integrable u) (g : Vec d → ℝ) (hg : Continuous g)
    (b : ℝ) (hb : ∀ x, ‖g x‖ ≤ b) :
    Tendsto (fun t => ∫ x, solution C D u t x * g x) (𝓝[Set.Ioi 0] 0) (𝓝 (∫ x, u x * g x)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (Vec d)))
    (l := 𝓝[Set.Ioi 0] 0)
    (F := fun t y => u y * testValue C D g t y) (f := fun y => u y * g y)
    (fun y => b * ‖u y‖)
    (Filter.Eventually.of_forall fun t => hu.aestronglyMeasurable.mul
      (testValue_measurable C D g hg t).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun y => by
      rw [norm_mul, mul_comm b]
      exact mul_le_mul_of_nonneg_left (testValue_bound C D g hg b hb t y) (norm_nonneg _))
    (hu.norm.const_mul b) (Filter.Eventually.of_forall fun y =>
      tendsto_const_nhds.mul (testValue_limit C D hW g hg b hb y))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht
  exact (test_identity C D u hu t (hW t ht) g hg b hb).symm

end FP

theorem OMA.solution : type_of% @OMA.S_mo_452085.main := by
  intro d C D hD hW u₀ hu₀
  constructor
  · intro t ht x
    exact ⟨fun i => (FP.grad_solution C D t (hW t ht) u₀ hu₀ x i).2.differentiableAt,
      fun i j => (FP.hess_solution C D t (hW t ht) u₀ hu₀ x i j).2.differentiableAt,
      FP.solution_pde C D hW u₀ hu₀ t ht x⟩
  · intro g hg b hb
    exact FP.solution_initial C D hW u₀ hu₀ g hg b hb
