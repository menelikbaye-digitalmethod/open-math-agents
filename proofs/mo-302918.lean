import OMAStatements.S_mo_302918

open scoped BigOperators Manifold ContDiff Matrix.Norms.Elementwise
open Filter Matrix Topology

namespace OMA.S_mo_302918

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev Coordinates (d k : ℕ) :=
  (Fin k → Fin d) → (Fin k → Fin d) → ℝ

/-- Expand the determinant in the linear combinations of the rows. -/
private theorem det_left {d k : ℕ} (L : Matrix (Fin k) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) :
    (L * A).det = ∑ u : Fin k → Fin d, (∏ i, L i (u i)) * (A.submatrix u id).det := by
  classical
  let detRows := (Matrix.detRowAlternating : (Fin k → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ).toMultilinearMap
  have h : (L * A : Fin k → Fin k → ℝ) = fun i => ∑ j, L i j • A j := by
    funext i l
    simp [Matrix.mul_apply]
  change detRows (L * A) = _
  rw [h, detRows.map_sum]
  exact Finset.sum_congr rfl fun u _ => detRows.map_smul_univ _ _

private def compressedDet {d k : ℕ} (L : Matrix (Fin k) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin k) ℝ) (C : Coordinates d k) : ℝ :=
  ∑ u : Fin k → Fin d, ∑ v : Fin k → Fin d,
    (∏ i, L i (u i)) * (∏ j, R (v j) j) * C u v

private theorem compressedDet_eq {d k : ℕ} (L : Matrix (Fin k) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin k) ℝ) (A : Square d) :
    compressedDet L R (exteriorCoordinates d k A) = ((L * A) * R).det := by
  have h (u : Fin k → Fin d) :
      ((A * R).submatrix u id).det =
        ∑ v : Fin k → Fin d, (∏ j, R (v j) j) * (A.submatrix u v).det := by
    rw [Matrix.submatrix_mul A R u id id Function.bijective_id]
    rw [← Matrix.det_transpose, Matrix.transpose_mul, det_left]
    refine Finset.sum_congr rfl fun v _ => congrArg ((∏ j, R (v j) j) * ·) ?_
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose,
      Matrix.submatrix_submatrix]
    rfl
  rw [Matrix.mul_assoc, det_left]
  simp only [compressedDet, exteriorCoordinates, h, Finset.mul_sum, mul_assoc]

/-- Cofactors of a compressed matrix are linear combinations of the exterior coordinates. -/
private def compressedAdj {d k : ℕ} (L : Matrix (Fin (k + 1)) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin (k + 1)) ℝ) (C : Coordinates d k) : Square (k + 1) :=
  fun i j => (-1) ^ (j.val + i.val) *
    compressedDet (L.submatrix j.succAbove id) (R.submatrix id i.succAbove) C

private theorem compressedAdj_eq {d k : ℕ} (L : Matrix (Fin (k + 1)) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin (k + 1)) ℝ) (A : Square d) :
    compressedAdj L R (exteriorCoordinates d k A) = ((L * A) * R).adjugate := by
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  change _ * compressedDet _ _ _ = _
  rw [compressedDet_eq, Matrix.submatrix_mul (L * A) R j.succAbove id i.succAbove
    Function.bijective_id, Matrix.submatrix_mul L A j.succAbove id id Function.bijective_id]
  rfl

private theorem smooth_det_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → Square n} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => (f y).det) x := by
  simp only [Matrix.det_apply]
  fun_prop

private theorem smooth_adj_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → Square (n + 1)} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => (f y).adjugate) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
  apply contDiffAt_const.mul (smooth_det_at _)
  apply contDiffAt_pi.mpr
  intro r
  apply contDiffAt_pi.mpr
  intro c
  exact contDiffAt_pi.mp (contDiffAt_pi.mp hf (j.succAbove r)) (i.succAbove c)

private noncomputable def signedRoot (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then x ^ (1 / (k : ℝ)) else -((-x) ^ (1 / (k : ℝ)))

private theorem signedRoot_pow {k : ℕ} (hk : Odd k) (x : ℝ) :
    signedRoot k (x ^ k) = x := by
  have hkn : (k : ℝ) ≠ 0 := by
    obtain ⟨m, hm⟩ := hk
    exact_mod_cast (show k ≠ 0 by omega)
  have hp (y : ℝ) (hy : 0 ≤ y) : (y ^ k) ^ (1 / (k : ℝ)) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    rw [show (k : ℝ) * (1 / (k : ℝ)) = 1 by field_simp, Real.rpow_one]
  unfold signedRoot
  by_cases hx : 0 < x
  · rw [if_pos (pow_pos hx _), hp x hx.le]
  · have hn : 0 ≤ -x := by linarith
    rw [if_neg (not_lt.mpr (hk.pow_nonpos (le_of_not_gt hx))), ← hk.neg_pow, hp (-x) hn, neg_neg]

private theorem signedRoot_smooth (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (signedRoot k) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · refine ((Real.contDiffAt_rpow_const_of_ne (x := -x) (p := 1 / (k : ℝ))
      (neg_ne_zero.mpr hx)).comp x
      contDiffAt_id.neg).neg.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hneg] with y hy
    exact if_neg (not_lt.mpr hy.le)
  · refine (Real.contDiffAt_rpow_const_of_ne (p := 1 / (k : ℝ)) hx).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with y hy
    exact if_pos hy

private noncomputable def readEntry {d k : ℕ} (L : Matrix (Fin (k + 1)) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin (k + 1)) ℝ) (C : Coordinates d k) : ℝ :=
  let D := compressedAdj L R C
  signedRoot k D.det * D.adjugate 0 0 / D.det

private theorem readEntry_eq {d k : ℕ} (hk : Odd k)
    (L : Matrix (Fin (k + 1)) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin (k + 1)) ℝ) (A : Square d)
    (h : (compressedAdj L R (exteriorCoordinates d k A)).det ≠ 0) :
    readEntry L R (exteriorCoordinates d k A) = ((L * A) * R) 0 0 := by
  rw [compressedAdj_eq] at h
  unfold readEntry
  rw [compressedAdj_eq]
  let B := (L * A) * R
  change signedRoot k B.adjugate.det * B.adjugate.adjugate 0 0 / B.adjugate.det = B 0 0
  have hdet : B.adjugate.det = B.det ^ k := by simp [Matrix.det_adjugate]
  have hid := congrArg (fun M : Square (k + 1) => M 0 0)
    (Matrix.det_smul_adjugate_adjugate B)
  simp only [Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, Nat.add_sub_cancel] at hid
  rw [hdet, signedRoot_pow hk, hid]
  exact mul_div_cancel_left₀ _ (hdet ▸ h)

private theorem readEntry_smooth {d k : ℕ}
    (L : Matrix (Fin (k + 1)) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin (k + 1)) ℝ) {C : Coordinates d k}
    (h : (compressedAdj L R C).det ≠ 0) :
    ContDiffAt ℝ ∞ (readEntry L R) C := by
  have hAdj : ContDiffAt ℝ ∞ (compressedAdj L R) C := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    unfold compressedAdj compressedDet
    fun_prop
  have hDet := smooth_det_at hAdj
  have h00 := contDiffAt_pi.mp (contDiffAt_pi.mp (smooth_adj_at hAdj) 0) 0
  exact ((signedRoot_smooth k h).comp C hDet |>.mul h00).div hDet h

/-- Select the given rows, adding `t` times row `i` to the first selected row. -/
private def selector {d k : ℕ} (u : Fin (k + 1) → Fin d) (i : Fin d) (t : ℝ) :
    Matrix (Fin (k + 1)) (Fin d) ℝ :=
  fun r s => (if u r = s then 1 else 0) + if r = 0 ∧ i = s then t else 0

private theorem selector_probe {d k : ℕ} (A : Square d)
    (u v : Fin (k + 1) → Fin d) (i j : Fin d) (t : ℝ) (r s : Fin (k + 1)) :
    (selector u i t * A * (selector v j t)ᵀ) r s =
      A (u r) (v s) + (if r = 0 then t * A i (v s) else 0) +
      (if s = 0 then t * A (u r) j else 0) +
      (if r = 0 ∧ s = 0 then t * t * A i j else 0) := by
  by_cases hr : r = 0 <;> by_cases hs : s = 0 <;>
    simp [selector, Matrix.mul_apply, hr, hs, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, ite_mul] <;> ring

private theorem exists_probe {d k : ℕ} (A : Square d)
    (u v : Fin (k + 1) → Fin d) (h : (A.submatrix u v).det ≠ 0) (i j : Fin d) :
    ∃ t : ℝ, 0 < t ∧
      (selector u i t * A * (selector v j t)ᵀ).det ≠ 0 ∧
      (selector u i (-t) * A * (selector v j (-t))ᵀ).det ≠ 0 := by
  let f (t : ℝ) : ℝ := (selector u i t * A * (selector v j t)ᵀ).det
  have hf : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro r s
    simp only [selector_probe]
    split_ifs <;> fun_prop
  have hzero : f 0 ≠ 0 := by
    have heq : selector u i 0 * A * (selector v j 0)ᵀ = A.submatrix u v := by
      ext r s
      simp [selector_probe]
    simpa only [f, heq] using h
  have hp := hf.continuousAt.eventually_ne hzero
  have hzNeg : (f ∘ Neg.neg) (0 : ℝ) ≠ 0 := by
    simpa only [Function.comp_apply, neg_zero] using hzero
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), f (-s) ≠ 0 :=
    (hf.comp continuous_neg).continuousAt.eventually_ne hzNeg
  exact (hp.and hn).exists_gt

private theorem localRecovery {d k : ℕ} (hk : Odd k) {A : Square d}
    (hA : rankAbove d k A) (i j : Fin d) :
    ∃ g : Coordinates d k → ℝ, ContDiffAt ℝ ∞ g (exteriorCoordinates d k A) ∧
      ∀ᶠ C in 𝓝 (exteriorCoordinates d k A),
        ∀ B : Square d, exteriorCoordinates d k B = C → g C = B i j := by
  obtain ⟨u, v, h⟩ := hA
  obtain ⟨t, ht, hp, hn⟩ := exists_probe A u v h i j
  let P (s : ℝ) := selector u i s
  let Q (s : ℝ) := (selector v j s)ᵀ
  let D (s : ℝ) (C : Coordinates d k) := (compressedAdj (P s) (Q s) C).det
  let e (s : ℝ) := readEntry (P s) (Q s)
  have hd (s : ℝ) : Continuous (D s) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro r c
    unfold compressedAdj compressedDet
    fun_prop
  have hD (s : ℝ) (hs : (P s * A * Q s).det ≠ 0) :
      D s (exteriorCoordinates d k A) ≠ 0 := by
    dsimp [D]
    rw [compressedAdj_eq, Matrix.det_adjugate]
    exact pow_ne_zero _ hs
  have h0 : (P 0 * A * Q 0).det ≠ 0 := by
    have heq : P 0 * A * Q 0 = A.submatrix u v := by
      ext r s
      simp [P, Q, selector_probe]
    rwa [heq]
  refine ⟨fun C => (e t C + e (-t) C - 2 * e 0 C) / (2 * t * t), ?_, ?_⟩
  · have hEt := readEntry_smooth (P t) (Q t) (hD t hp)
    have hEn := readEntry_smooth (P (-t)) (Q (-t)) (hD (-t) hn)
    have hE0 := readEntry_smooth (P 0) (Q 0) (hD 0 h0)
    exact ((hEt.add hEn).sub (contDiffAt_const.mul hE0)).div_const _
  · filter_upwards [(hd t).continuousAt.eventually_ne (hD t hp),
      (hd (-t)).continuousAt.eventually_ne (hD (-t) hn),
      (hd 0).continuousAt.eventually_ne (hD 0 h0)] with C hpC hnC h0C B hBC
    subst C
    simp only [e, readEntry_eq hk _ _ _ hpC, readEntry_eq hk _ _ _ hnC,
      readEntry_eq hk _ _ _ h0C, P, Q, selector_probe, if_true, eq_self, and_self,
      zero_mul, add_zero]
    field_simp [ht.ne']
    ring

end OMA.S_mo_302918

open OMA.S_mo_302918

theorem OMA.solution : type_of% @OMA.S_mo_302918.main := by
  intro d k _ _ _ hk E H M _ _ _ _ _ I lift hRank hSmooth x
  classical
  choose g hg hEq using fun i j => localRecovery hk (hRank x) i j
  let G (C : Coordinates d k) : Fin d → Fin d → ℝ := fun i j => g i j C
  have hG : ContDiffAt ℝ ∞ G (exteriorCoordinates d k (lift x)) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hg i)
  have hAll : ∀ᶠ C in 𝓝 (exteriorCoordinates d k (lift x)),
      ∀ i j, ∀ B : Square d, exteriorCoordinates d k B = C → G C i j = B i j := by
    exact Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hEq i)
  refine (hG.contMDiffAt.comp x (hSmooth x)).congr_of_eventuallyEq ?_
  filter_upwards [(hSmooth x).continuousAt.tendsto.eventually hAll] with y hy
  exact Matrix.ext fun i j => (hy i j (lift y) rfl).symm
