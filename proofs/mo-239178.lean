import OMAStatements.S_mo_239178

namespace PositiveStability

open scoped Matrix
open Polynomial

/-- If each root is in the open right half-plane, the real part of the
logarithmic derivative is nonpositive everywhere on the imaginary axis. -/
theorem logarithmic_derivative_nonpos (p : ℂ[X]) {z : ℂ} (hz : z.re = 0)
    (hp : p.eval z ≠ 0) (hroots : ∀ w, p.IsRoot w → 0 < w.re) :
    (p.derivative.eval z / p.eval z).re ≤ 0 := by
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hp]
  classical
  have hterm : ∀ w ∈ p.roots, (1 / (z - w)).re ≤ 0 := by
    intro w hw
    have hp0 : p ≠ 0 := by rintro rfl; exact hp (by simp)
    have hw' := hroots w ((Polynomial.mem_roots hp0).mp hw)
    rw [one_div, Complex.inv_re, Complex.sub_re, hz]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
  rw [show (p.roots.map fun w => 1 / (z - w)).sum.re =
      (p.roots.map fun w => (1 / (z - w)).re).sum by
    simpa [Multiset.map_map] using
      map_multiset_sum Complex.reAddGroupHom (p.roots.map fun w => 1 / (z - w))]
  have sum_nonpos (w : Multiset ℂ) (h : ∀ a ∈ w, (1 / (z - a)).re ≤ 0) :
      (w.map fun a => (1 / (z - a)).re).sum ≤ 0 := by
    induction w using Multiset.induction with
    | empty => simp
    | cons a w ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact add_nonpos (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))
  exact sum_nonpos _ hterm

abbrev N := Fin 5

def aZ : Matrix N N ℤ :=
  !![760000, 600000, 40000, 160000, 920000;
      1, 760000, 600000, 440000, 40000;
      1, 1, 720000, 880000, 160000;
      1, 1, 1, 640000, 880000;
      1, 1, 1, 1, 520000]

def gram : Matrix N N ℤ := aZᵀ * aZ
def shifted : Matrix N N ℤ := Matrix.scalar N (780000 : ℤ) - aZᵀ

/-- Clearing the Gram determinant gives an integer polynomial with the same roots
as the characteristic polynomial of the scaled matrix in the conjecture. -/
noncomputable def certMatrix : Matrix N N ℤ[X] :=
  fun i j => (X : ℤ[X]) * C (gram i j) - 2320000 * C (shifted i j)

noncomputable def certP : ℤ[X] := certMatrix.det

open Matrix

/-- Positive row weights certify that the spectral radius is below the chosen shift. -/
def weights : N → ℝ := ![1200000, 39870, 1264, 81, 10]

noncomputable def aR : Matrix N N ℝ := aZ.map (Int.castRingHom ℝ)

theorem row_bound (i : N) : ∑ j, aR i j * weights j < 780000 * weights i := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ, aR, aZ, weights, Matrix.map_apply, Matrix.cons_val]

theorem weights_pos (i : N) : 0 < weights i := by
  fin_cases i <;> norm_num [weights]

theorem aR_pos (i j : N) : 0 < aR i j := by
  fin_cases i <;> fin_cases j <;> norm_num [aR, aZ, Matrix.map_apply, Matrix.cons_val]

theorem spectrum_bound (z : ℂ) (hz : z ∈ spectrum ℂ (aR.map (algebraMap ℝ ℂ))) :
    ‖z‖ < (780000 : ℝ) := by
  classical
  let M := aR.map (algebraMap ℝ ℂ)
  have he : Module.End.HasEigenvalue M.toLin' z := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    change z ∈ spectrum ℂ (Matrix.toLinAlgEquiv' M)
    rw [AlgEquiv.spectrum_eq Matrix.toLinAlgEquiv' M]
    exact hz
  obtain ⟨v, hv, hv0⟩ := he.exists_hasEigenvector
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : N => ‖v i‖ / weights i)
  have hmax (j : N) : ‖v j‖ / weights j ≤ ‖v i‖ / weights i := by
    rw [← hi]
    exact Finset.le_sup' (fun k : N => ‖v k‖ / weights k) (Finset.mem_univ j)
  have hpos : 0 < ‖v i‖ := by
    by_contra! h
    have hz0 : ‖v i‖ = 0 := le_antisymm h (norm_nonneg _)
    apply hv0
    ext j
    have h' := hmax j
    rw [hz0, zero_div] at h'
    have hn : ‖v j‖ ≤ 0 := by simpa using (div_le_iff₀ (weights_pos j)).mp h'
    exact norm_le_zero_iff.mp hn
  have hvec : z * v i = ∑ j, M i j * v j := by
    exact (congrFun (Module.End.mem_eigenspace_iff.mp hv) i).symm
  have hvm (j : N) : ‖v j‖ ≤ weights j * (‖v i‖ / weights i) := by
    rw [mul_comm]
    exact (div_le_iff₀ (weights_pos j)).1 (hmax j)
  have hprod : ‖z‖ * ‖v i‖ < 780000 * ‖v i‖ := calc
    ‖z‖ * ‖v i‖ = ‖∑ j, M i j * v j‖ := by rw [← norm_mul, hvec]
    _ ≤ ∑ j, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, (aR i j * weights j) * (‖v i‖ / weights i) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, show ‖M i j‖ = aR i j by
        change ‖(aR i j : ℂ)‖ = _
        rw [Complex.norm_real]
        exact abs_of_pos (aR_pos i j), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hvm j) (aR_pos i j).le
    _ = (∑ j, aR i j * weights j) * (‖v i‖ / weights i) := by rw [Finset.sum_mul]
    _ < (780000 * weights i) * (‖v i‖ / weights i) :=
      mul_lt_mul_of_pos_right (row_bound i) (div_pos hpos (weights_pos i))
    _ = 780000 * ‖v i‖ := by field_simp [ne_of_gt (weights_pos i)]
  exact lt_of_mul_lt_mul_right hprod hpos.le

noncomputable def gramR : Matrix N N ℝ := aRᵀ * aR
noncomputable def shiftedR : Matrix N N ℝ := Matrix.scalar N (780000 : ℝ) - aRᵀ
noncomputable def bR : Matrix N N ℝ := gramR⁻¹ * shiftedR
noncomputable def cB : Matrix N N ℂ := bR.map Complex.ofRealHom
noncomputable def scaleB : Matrix N N ℂ := (2320000 : ℂ) • cB
noncomputable def pC : ℂ[X] := certP.map (Int.castRingHom ℂ)

set_option maxRecDepth 15000 in
theorem aZ_det_ne : aZ.det ≠ 0 := by decide +kernel

theorem aR_det_ne : aR.det ≠ 0 := by
  change ((Int.castRingHom ℝ).mapMatrix aZ).det ≠ 0
  rw [← (Int.castRingHom ℝ).map_det]
  exact Int.cast_ne_zero.mpr aZ_det_ne

theorem gramR_det_ne : gramR.det ≠ 0 := by
  simp [gramR, Matrix.det_mul, aR_det_ne]

theorem gramB : gramR * bR = shiftedR := by
  rw [bR, ← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr gramR_det_ne), one_mul]

theorem gram_cast : gram.map (Int.castRingHom ℂ) = gramR.map Complex.ofRealHom := by
  unfold gram gramR aR
  simp only [← RingHom.mapMatrix_apply, map_mul]
  congr 1

theorem shifted_cast : shifted.map (Int.castRingHom ℂ) = shiftedR.map Complex.ofRealHom := by
  unfold shifted shiftedR aR
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.scalar_apply, Matrix.ofNat_apply]

theorem eval_pC (z : ℂ) :
    pC.eval z = (gramR.map Complex.ofRealHom).det * scaleB.charpoly.eval z := by
  let G := gramR.map Complex.ofRealHom
  let D := shiftedR.map Complex.ofRealHom
  have hmul : G * cB = D := by
    simpa only [G, cB, D, ← RingHom.mapMatrix_apply, ← map_mul] using
      congrArg (Complex.ofRealHom.mapMatrix : Matrix N N ℝ →+* Matrix N N ℂ) gramB
  have left :
      pC.eval z = (z • G - (2320000 : ℂ) • D).det := by
    rw [pC, Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
    unfold certP
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [certMatrix, G, D, ← gram_cast, ← shifted_cast, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_ofNat]
  rw [left, Matrix.eval_charpoly, ← Matrix.det_mul]
  congr 1
  change z • G - (2320000 : ℂ) • D = G * (Matrix.scalar N z - scaleB)
  rw [Matrix.mul_sub, scaleB, Matrix.mul_smul, hmul]
  congr 1
  ext i j
  simp [Matrix.scalar_apply, Matrix.mul_diagonal, smul_eq_mul, mul_comm]


open scoped Pointwise

def gaussI : GaussianInt := ⟨0, 1⟩
noncomputable def gEval : ℤ[X] →+* GaussianInt :=
  Polynomial.eval₂RingHom (Int.castRingHom GaussianInt) gaussI

/-- Evaluating in dual numbers computes the value and derivative in one determinant. -/
noncomputable def jet : ℤ[X] →+* DualNumber GaussianInt where
  toFun p := ⟨gEval p, gEval p.derivative⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp [gEval]
  map_one' := by apply TrivSqZeroExt.ext <;> simp [gEval]
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · change gEval (p + q) = gEval p + gEval q
      exact map_add gEval p q
    · change gEval (p + q).derivative = gEval p.derivative + gEval q.derivative
      rw [Polynomial.derivative_add, map_add]
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · change gEval (p * q) = gEval p * gEval q
      exact map_mul gEval p q
    · change gEval (p * q).derivative =
        gEval p * gEval q.derivative + gEval p.derivative * gEval q
      rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, add_comm]

theorem jet_X : jet (X : ℤ[X]) = ⟨gaussI, 1⟩ := by
  change (⟨gEval X, gEval (derivative X)⟩ : DualNumber GaussianInt) = ⟨gaussI, 1⟩
  simp [gEval]

theorem jet_C (n : ℤ) : jet (C n) = ⟨(n : GaussianInt), 0⟩ := by
  change (⟨gEval (C n), gEval (derivative (C n))⟩ : DualNumber GaussianInt) =
    ⟨(n : GaussianInt), 0⟩
  simp only [gEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.derivative_C, Polynomial.eval₂_zero]
  rfl

def evalMatrix : Matrix N N (DualNumber GaussianInt) :=
  fun i j => ⟨gaussI * (gram i j : GaussianInt) - (2320000 : GaussianInt) *
    (shifted i j : GaussianInt), (gram i j : GaussianInt)⟩

theorem jet_det : jet certP = evalMatrix.det := by
  rw [certP, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change jet (certMatrix i j) = evalMatrix i j
  simp only [certMatrix, evalMatrix, map_sub, map_mul, map_ofNat, jet_X, jet_C]
  let g : GaussianInt := gram i j
  let d : GaussianInt := shifted i j
  apply TrivSqZeroExt.ext
  · change gaussI * g - 2320000 * d = gaussI * g - 2320000 * d
    rfl
  · change (gaussI * 0 + 1 * g) - ((2320000 : GaussianInt) * 0 + 0 * d) = g
    simp

def value : GaussianInt :=
  ⟨-167574440192730724305979284255774179542997685121809600000000,
     43530842969051508766511097793120783550770241024846400000000⟩

def slope : GaussianInt :=
  ⟨-13169543778831257303185705089917202391268910165243768000000000,
     2171260433422365769117859766486074101258336980487238400000000⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
theorem evalMatrix_det : evalMatrix.det = ⟨value, slope⟩ := by
  apply TrivSqZeroExt.ext <;> apply Zsqrtd.ext <;> decide +kernel

theorem complex_eval_transport (p : ℤ[X]) :
    (p.map (Int.castRingHom ℂ)).eval Complex.I = GaussianInt.toComplex (jet p).fst := by
  rw [Polynomial.eval_map]
  change p.eval₂ (Int.castRingHom ℂ) Complex.I =
    GaussianInt.toComplex (p.eval₂ (Int.castRingHom GaussianInt) gaussI)
  rw [Polynomial.ringHom_eval₂_intCastRingHom]
  congr 1
  simp [gaussI, GaussianInt.toComplex_def']

theorem pC_value : pC.eval Complex.I = GaussianInt.toComplex value := by
  rw [pC, complex_eval_transport, jet_det, evalMatrix_det]
  rfl

theorem pC_slope : pC.derivative.eval Complex.I = GaussianInt.toComplex slope := by
  rw [pC, Polynomial.derivative_map, complex_eval_transport]
  change GaussianInt.toComplex (jet certP).snd = GaussianInt.toComplex slope
  rw [jet_det, evalMatrix_det]
  rfl

theorem pC_nonzero : pC.eval Complex.I ≠ 0 := by
  rw [pC_value]
  intro h
  have t := congrArg Complex.re h
  norm_num [value, GaussianInt.toComplex_def'] at t

theorem positive_test : 0 < (pC.derivative.eval Complex.I / pC.eval Complex.I).re := by
  rw [pC_value, pC_slope, Complex.div_re]
  norm_num [slope, value, GaussianInt.toComplex_def', Complex.normSq_apply]

theorem disproof : ¬ (type_of% @OMA.S_mo_239178.main) := by
  intro h
  have hstable := h 5 aR 780000 aR_pos aR_det_ne spectrum_bound
  have hroots (w : ℂ) (hw : pC.IsRoot w) : 0 < w.re := by
    have hg : (gramR.map Complex.ofRealHom).det ≠ 0 := by
      change (Complex.ofRealHom.mapMatrix gramR).det ≠ 0
      rw [← Complex.ofRealHom.map_det]
      exact Complex.ofReal_ne_zero.mpr gramR_det_ne
    have he : scaleB.charpoly.IsRoot w := by
      apply Polynomial.IsRoot.def.mpr
      exact (mul_eq_zero.mp ((eval_pC w).symm.trans hw.eq_zero)).resolve_left hg
    have hw' := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr he
    rw [scaleB, spectrum.smul_eq_smul _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)] at hw'
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hw'
    have hs : Matrix.scalar N (780000 : ℝ) = (780000 : ℝ) • (1 : Matrix N N ℝ) := by
      ext i j
      by_cases h : i = j <;>
        simp [h, Matrix.scalar_apply, Matrix.smul_apply]
    have hz'' := hz
    rw [cB, bR, gramR, shiftedR, hs] at hz''
    have hz' : 0 < z.re := hstable z hz''
    simpa [smul_eq_mul, Complex.mul_re] using (mul_pos (by norm_num : (0 : ℝ) < 2320000) hz')
  exact (not_lt_of_ge (logarithmic_derivative_nonpos pC Complex.I_re pC_nonzero hroots)) positive_test

end PositiveStability

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239178.main) := PositiveStability.disproof
