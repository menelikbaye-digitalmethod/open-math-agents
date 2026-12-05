import OMAStatements.S_mo_409175

-- Problem: mo-409175 (statement written in this run, statements/mo-409175.lean)
-- Credit: @julianibarz

namespace OMA.Polar409175

open Matrix Filter Topology
open scoped ComplexOrder Matrix.Norms.Operator
open OMA.S_mo_409175

open scoped Matrix.Norms.L2Operator MatrixOrder in
private lemma product_trace_pos (X Y : M) (hX : X.PosDef) (hY : Y.PosDef) :
    0 < (X * Y).trace.re := by
  let B := CFC.sqrt X
  have hBB : B * B = X := by
    simpa only [B, pow_two] using CFC.sq_sqrt X hX.posSemidef.nonneg
  have hB : Bᴴ = B := (CFC.sqrt_nonneg X).posSemidef.isHermitian.eq
  have hBu : IsUnit B := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hx := hX.isUnit
    rw [← hBB, isUnit_iff_isUnit_det, det_mul, isUnit_iff_ne_zero] at hx
    exact (mul_ne_zero_iff.mp hx).1
  have hp := hY.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hBu)
  have ht := (Complex.lt_def.mp hp.trace_pos).1
  simpa only [hB, trace_mul_comm (B * Y) B, ← Matrix.mul_assoc, hBB, Complex.zero_re] using ht

private lemma two_by_two (A : M) : A * A = A.trace • A - A.det • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two,
      Matrix.smul_apply, Matrix.sub_apply] <;> ring

private lemma skew_data (C : M) (hc : Cᴴ = -C) (ht : C.trace = 0) :
    0 ≤ C.det.re ∧ C.det = (C.det.re : ℂ) ∧ (C.det.re = 0 → C = 0) := by
  have hs : Cᴴ * C = C.det • (1 : M) := by
    rw [hc, neg_mul, two_by_two, ht]
    simp
  have hp := (posSemidef_conjTranspose_mul_self C).diag_nonneg (i := (0 : Fin 2))
  rw [hs] at hp
  have hd : 0 ≤ C.det := by simpa [Matrix.smul_apply] using hp
  have hd' := Complex.le_def.mp hd
  have hr : C.det = (C.det.re : ℂ) := Complex.ext rfl (by simpa using hd'.2.symm)
  refine ⟨hd'.1, hr, fun h => ?_⟩
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [hs, hr, h]
  simp

private lemma polar_core (A C : M) (t s r : ℝ)
    (hC : C = A - Aᴴ) (hc : Cᴴ = -C) (ht : A.trace = (t : ℂ))
    (hd : 0 < A.det.re) (hdr : A.det = (A.det.re : ℂ))
    (hCsq : C * C = -((s : ℂ)^2 • (1 : M))) (hr : 0 < r)
    (hrsq : r^2 = t^2 + s^2) :
    IsPolarFactor (r⁻¹ • (t • (1 : M) + C)) A := by
  let W := r⁻¹ • (t • (1 : M) + C)
  have hw : W = (r⁻¹ : ℂ) • ((t : ℂ) • (1 : M) + C) := by
    change ((↑(r⁻¹ : ℝ) : ℂ) • ((t : ℂ) • (1 : M) + C)) = _
    rw [Complex.ofReal_inv]
  have hwstar : Wᴴ = (r⁻¹ : ℂ) • ((t : ℂ) • (1 : M) - C) := by
    rw [hw, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hc, sub_eq_add_neg]
    simp
  have hprod : ((t : ℂ) • (1 : M) + C) * ((t : ℂ) • (1 : M) - C) =
      ((t : ℂ)^2 + (s : ℂ)^2) • (1 : M) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, hCsq, add_smul, pow_two]
    abel
  have hwunit : W * Wᴴ = 1 := by
    rw [hwstar, hw, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hprod, smul_smul]
    have hsq := congrArg (fun x : ℝ => (x : ℂ)) hrsq
    push_cast at hsq
    rw [← hsq]
    have hnr : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hsc : (r : ℂ)⁻¹ * (r : ℂ)⁻¹ * (r : ℂ)^2 = 1 := by field_simp
    rw [hsc, one_smul]
  have hp : (Wᴴ * A).PosDef := by
    rw [hwstar, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hC, Matrix.sub_mul,
      two_by_two, ht]
    have he : (t : ℂ) • A - ((t : ℂ) • A - A.det • (1 : M) - Aᴴ * A) =
        A.det • (1 : M) + Aᴴ * A := by abel
    rw [he, hdr]
    rw [← Complex.ofReal_inv]
    change (r⁻¹ • (A.det.re • (1 : M) + Aᴴ * A)).PosDef
    exact ((PosDef.one.smul hd).add_posSemidef (posSemidef_conjTranspose_mul_self A)).smul
      (inv_pos.mpr hr)
  exact ⟨mem_unitaryGroup_iff.mpr hwunit, Wᴴ * A, hp, by rw [← Matrix.mul_assoc, hwunit, Matrix.one_mul]⟩

private lemma exp_involution (J : M) (hJ : J.IsHermitian) (hJ2 : J * J = 1) (a : ℝ) :
    NormedSpace.exp (((a : ℂ) * Complex.I) • J) =
      (Real.cos a : ℂ) • (1 : M) + ((Real.sin a : ℂ) * Complex.I) • J := by
  let f := (Unitary.conjStarAlgAut ℂ M hJ.eigenvectorUnitary).toAlgEquiv
  let d : Fin 2 → ℂ := fun i => hJ.eigenvalues i
  have hf : f (diagonal d) = J := hJ.spectral_theorem.symm
  have hd2 : diagonal d * diagonal d = (1 : M) := by
    apply f.injective
    calc
      f (diagonal d * diagonal d) = f (diagonal d) * f (diagonal d) := map_mul f _ _
      _ = 1 := by rw [hf, hJ2]
      _ = f 1 := (map_one f).symm
  have hd (i : Fin 2) : d i = 1 ∨ d i = -1 := by
    have hh := congrArg (fun B : M => B i i) hd2
    rw [diagonal_mul_diagonal, diagonal_apply_eq, Matrix.one_apply_eq] at hh
    exact (sq_eq_one_iff.mp (by simpa [pow_two] using hh))
  have he (i : Fin 2) :
      NormedSpace.exp (((a : ℂ) * Complex.I) * d i) =
        (Real.cos a : ℂ) + ((Real.sin a : ℂ) * Complex.I) * d i := by
    rw [← Complex.exp_eq_exp_ℂ]
    rcases hd i with h | h
    · simpa [h] using Complex.exp_ofReal_mul_I a
    · rw [h]
      convert Complex.exp_ofReal_mul_I (-a) using 1 <;>
        simp [Real.cos_neg, Real.sin_neg, neg_mul]
  have he' := NormedSpace.map_exp f
    (show Continuous f from f.toLinearMap.continuous_of_finiteDimensional)
    (((a : ℂ) * Complex.I) • diagonal d)
  have hdiag :
      NormedSpace.exp (((a : ℂ) * Complex.I) • diagonal d) =
        (Real.cos a : ℂ) • 1 + ((Real.sin a : ℂ) * Complex.I) • diagonal d := by
    rw [← diagonal_smul, Matrix.exp_diagonal, smul_one_eq_diagonal, ← diagonal_smul]
    change _ = diagonal (fun _ => (Real.cos a : ℂ)) +
      diagonal (fun i => ((Real.sin a : ℂ) * Complex.I) * d i)
    rw [diagonal_add (fun _ : Fin 2 => (Real.cos a : ℂ))
      (fun i => ((Real.sin a : ℂ) * Complex.I) * d i)]
    congr 1
    funext i
    simpa only [Pi.coe_exp, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using he i
  calc
    _ = NormedSpace.exp (f (((a : ℂ) * Complex.I) • diagonal d)) := by
      rw [map_smul, hf]
    _ = f (NormedSpace.exp (((a : ℂ) * Complex.I) • diagonal d)) := he'.symm
    _ = _ := by rw [hdiag, map_add, map_smul, map_smul, map_one, hf]

private lemma angle_values (t s r : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hr : 0 < r) (hr2 : r^2 = t^2 + s^2) :
    Real.cos (Real.arctan (s / t)) = t / r ∧
      Real.sin (Real.arctan (s / t)) / s = r⁻¹ := by
  have h : Real.sqrt (1 + (s / t)^2) = r / t := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    field_simp [ht.ne']
    nlinarith
  rw [Real.cos_arctan, Real.sin_arctan, h]
  constructor <;> field_simp [ht.ne', hs.ne', hr.ne']

private lemma log_core (C : M) (t s r : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hr : 0 < r) (hr2 : r^2 = t^2 + s^2)
    (hc : Cᴴ = -C) (hC2 : C * C = -((s : ℂ)^2 • (1 : M))) :
    let a := Real.arctan (s/t)
    let H := (-Complex.I) • ((a/s) • C)
    H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = r⁻¹ • (t • (1 : M) + C) ∧
      H * H = a^2 • (1 : M) := by
  dsimp only
  let a := Real.arctan (s/t)
  let J : M := (-Complex.I / (s : ℂ)) • C
  have hJ : J.IsHermitian := by
    change Jᴴ = J
    dsimp only [J]
    rw [conjTranspose_smul, hc, smul_neg, ← neg_smul]
    congr 1
    simp [neg_div]
  have hsi : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hJ2 : J * J = 1 := by
    dsimp only [J]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hC2, smul_neg, smul_smul, ← neg_smul]
    have hh : -((-Complex.I / (s : ℂ)) * (-Complex.I / (s : ℂ)) * (s : ℂ) ^ 2) = 1 := by
      field_simp [hsi]
      linear_combination -Complex.I_mul_I
    rw [hh, one_smul]
  have hH : (-Complex.I) • ((a/s) • C) = (a : ℂ) • J := by
    change (-Complex.I) • (((a/s : ℝ) : ℂ) • C) = _
    dsimp only [J]
    rw [smul_smul, smul_smul, Complex.ofReal_div]
    congr 1
    ring
  change ((-Complex.I) • ((a/s) • C)).IsHermitian ∧
    NormedSpace.exp (Complex.I • (-Complex.I) • ((a/s) • C)) = r⁻¹ • (t • (1 : M) + C) ∧
    ((-Complex.I) • ((a/s) • C)) * ((-Complex.I) • ((a/s) • C)) = a^2 • (1 : M)
  rw [hH]
  refine ⟨?_, ?_, ?_⟩
  · simpa using hJ.smul (show IsSelfAdjoint (a : ℂ) by simp [IsSelfAdjoint])
  · obtain ⟨hcos, hsin⟩ := angle_values t s r ht hs hr hr2
    change Real.cos a = t/r at hcos
    change Real.sin a / s = r⁻¹ at hsin
    rw [smul_smul, mul_comm Complex.I, exp_involution J hJ hJ2]
    conv_lhs => rhs; rw [show J = (-Complex.I / (s : ℂ)) • C from rfl, smul_smul]
    have hco : (Real.cos a : ℂ) = (r⁻¹ : ℂ) * (t : ℂ) := by
      exact_mod_cast (show Real.cos a = r⁻¹ * t by rw [hcos, div_eq_inv_mul])
    have hso : (Real.sin a : ℂ) * Complex.I * (-Complex.I / (s : ℂ)) = (r⁻¹ : ℂ) := by
      rw [show (Real.sin a : ℂ) * Complex.I * (-Complex.I / (s : ℂ)) =
        ((Real.sin a : ℂ) / (s : ℂ)) * (-(Complex.I * Complex.I)) by ring]
      rw [Complex.I_mul_I]
      simpa using congrArg (fun x : ℝ => (x : ℂ)) hsin
    change _ = ((↑(r⁻¹ : ℝ) : ℂ)) • ((t : ℂ) • (1 : M) + C)
    rw [Complex.ofReal_inv]
    rw [hco, hso, smul_add, smul_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJ2]
    change _ = ((a^2 : ℝ) : ℂ) • (1 : M)
    push_cast
    rw [pow_two]

private theorem formula : TwoDimensionalFormula := by
  intro X Y hX hY
  let A := X * Y
  let C := matrixComm X Y
  let t := A.trace.re
  let s := Real.sqrt C.det.re
  let r := Real.sqrt (t^2+s^2)
  let a := Real.arctan (s/t)
  let W := r⁻¹ • (t • (1 : M) + C)
  let H := (-Complex.I) • ((a/s) • C)
  change 0 < t ∧ 0 ≤ s ∧ IsPolarFactor W A ∧ H.IsHermitian ∧
    NormedSpace.exp (Complex.I • H) = W ∧ H * H = a^2 • (1 : M) ∧
    0 ≤ a ∧ a < Real.pi/2 ∧ (s = 0 → C = 0 ∧ W = 1 ∧ H = 0)
  have hAstar : Aᴴ = Y * X := by
    simp only [A, conjTranspose_mul, hX.isHermitian.eq, hY.isHermitian.eq]
  have hC : C = A - Aᴴ := by rw [hAstar]; rfl
  have hc : Cᴴ = -C := by simp only [hC, conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
  have htr : Aᴴ.trace = A.trace := by rw [hAstar, trace_mul_comm]
  have ht : A.trace = (t : ℂ) := by
    have hi := congrArg (fun z : ℂ => z.im) (htr.symm.trans (trace_conjTranspose A))
    have hi' : A.trace.im = -A.trace.im := hi
    exact Complex.ext rfl (by change A.trace.im = 0; linarith)
  have hpos : 0 < t := product_trace_pos X Y hX hY
  have hCt : C.trace = 0 := by rw [hC, trace_sub, htr, sub_self]
  obtain ⟨hCd0, hCd, hCzero⟩ := skew_data C hc hCt
  have hdetX := Complex.lt_def.mp hX.det_pos
  have hdetY := Complex.lt_def.mp hY.det_pos
  have hdetimX : X.det.im = 0 := hdetX.2.symm
  have hdetimY : Y.det.im = 0 := hdetY.2.symm
  have hdetpos : 0 < A.det.re := by
    rw [show A = X * Y from rfl, det_mul, Complex.mul_re, hdetimX, zero_mul, sub_zero]
    exact mul_pos hdetX.1 hdetY.1
  have hdet : A.det = (A.det.re : ℂ) := by
    refine Complex.ext rfl ?_
    simp only [A, det_mul, Complex.mul_im, hdetimX, hdetimY, mul_zero, zero_mul,
      add_zero, Complex.ofReal_im]
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = C.det.re := Real.sq_sqrt hCd0
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r^2 = t^2+s^2 := Real.sq_sqrt (by positivity)
  have hCsq : C * C = -((s : ℂ)^2 • (1 : M)) := by
    rw [two_by_two C, hCt, zero_smul, zero_sub, hCd, ← hs2, Complex.ofReal_pow]
  have hz (h : s = 0) : C = 0 ∧ W = 1 ∧ H = 0 := by
    have hc0 := hCzero (by simpa [h] using hs2.symm)
    have hr' : r = t := by simp [r, h, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
    refine ⟨hc0, ?_, ?_⟩
    · simp [W, hr', hc0, smul_smul, inv_mul_cancel₀ hpos.ne']
    · simp [H, hc0]
  have hlog : H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = W ∧ H * H = a^2 • (1 : M) := by
    by_cases hs0 : s = 0
    · obtain ⟨_, hw, hh⟩ := hz hs0
      simp [hw, hh, a, hs0, NormedSpace.exp_zero]
    · exact log_core C t s r hpos (lt_of_le_of_ne hs (Ne.symm hs0)) hr hr2 hc hCsq
  exact ⟨hpos, hs, polar_core A C t s r hC hc ht hdetpos hdet hCsq hr hr2,
    hlog.1, hlog.2.1, hlog.2.2, Real.arctan_nonneg.mpr (div_nonneg hs hpos.le),
    Real.arctan_lt_pi_div_two _, hz⟩

private def D : M := diagonal ![2, 1]
private def S : M := !![1, 1; 1, 2]

private lemma pdD : D.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num [Complex.lt_def]

private lemma pdS : S.PosDef := by
  let L : M := !![1, 0; 1, 1]
  have hL : Function.Injective L.vecMul := by
    rw [vecMul_injective_iff_isUnit, isUnit_iff_isUnit_det]
    simp [L, det_fin_two]
  convert PosDef.mul_conjTranspose_self L hL using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [S, L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

private noncomputable def k (n : ℕ) : ℝ := (n : ℝ) + 1

private lemma k_pos (n : ℕ) : 0 < k n := by unfold k; positivity

private lemma k_inv_limit : Tendsto (fun n => (k n)⁻¹) atTop (𝓝 0) := by
  exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

private lemma scale_comm (X Y : M) (r : ℝ) :
    matrixComm X (r • Y) = r • matrixComm X Y := by
  simp only [matrixComm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma scale_normal (A : M) (r : ℝ) :
    normalComm (r • A) = (r*r) • normalComm A := by
  simp only [normalComm, matrixComm, conjTranspose_smul, star_trivial, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, smul_sub]

private lemma sequence_one (hFormula : TwoDimensionalFormula) :
    ∃ (X Y : ℕ → M) (W : M), W ≠ 1 ∧
      (∀ n, (X n).PosDef ∧ (Y n).PosDef ∧ IsPolarFactor W (X n * Y n)) ∧
      Tendsto (fun n => matrixComm (X n) (Y n)) atTop (𝓝 0) ∧
      Tendsto (fun n => normalComm (X n * Y n)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun _ : ℕ => W) atTop (𝓝 1) ∧
      (∃ H₀ : M, H₀.IsHermitian ∧ NormedSpace.exp (Complex.I • H₀) = W) ∧
      ∀ H : ℕ → M, (∀ n, NormedSpace.exp (Complex.I • H n) = W) →
        ¬ Tendsto H atTop (𝓝 0) := by
  let A := D * S
  let C := matrixComm D S
  let t := A.trace.re
  let s := Real.sqrt C.det.re
  let a := Real.arctan (s/t)
  let W := (Real.sqrt (t^2+s^2))⁻¹ • (t • (1 : M) + C)
  let H₀ := (-Complex.I) • ((a/s) • C)
  have h : IsPolarFactor W A ∧ H₀.IsHermitian ∧ NormedSpace.exp (Complex.I • H₀) = W := by
    exact ⟨(hFormula D S pdD pdS).2.2.1, (hFormula D S pdD pdS).2.2.2.1,
      (hFormula D S pdD pdS).2.2.2.2.1⟩
  obtain ⟨⟨hW, P, hP, hA⟩, hH, he⟩ := h
  have hw : W ≠ 1 := by
    intro hw
    have hh : Aᴴ = A := by
      rw [hA, hw, Matrix.one_mul]
      exact hP.isHermitian.eq
    have hh' := congrArg (fun B : M => (B 0 1).re) hh
    norm_num [A, D, S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.diagonal] at hh'
  refine ⟨fun _ => D, fun n => (k n)⁻¹ • S, W, hw, ?_, ?_, ?_, ?_, ⟨H₀, hH, he⟩, ?_⟩
  · intro n
    have hs := inv_pos.mpr (k_pos n)
    refine ⟨pdD, pdS.smul hs, hW, (k n)⁻¹ • P, hP.smul hs, ?_⟩
    rw [Matrix.mul_smul, Matrix.mul_smul]
    exact congrArg (fun B : M => (k n)⁻¹ • B) hA
  · simpa only [scale_comm, zero_smul] using k_inv_limit.smul_const C
  · simpa only [Matrix.mul_smul, scale_normal, zero_mul, zero_smul] using
      (k_inv_limit.mul k_inv_limit).smul_const (normalComm A)
  · intro hlim
    exact hw (tendsto_nhds_unique tendsto_const_nhds hlim)
  · intro H hExp hlim
    have h' := (hlim.const_smul Complex.I).exp
    simp only [smul_zero, NormedSpace.exp_zero] at h'
    exact hw (tendsto_nhds_unique tendsto_const_nhds (h'.congr hExp))

private lemma sequence_two :
    ∃ X Y : ℕ → M, (∀ n, (X n).PosDef ∧ (Y n).PosDef) ∧
      Tendsto (fun n => matrixComm (X n) (Y n)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n => normalComm (X n * Y n)) atTop (𝓝 0) := by
  let Y : ℕ → M := fun n => k n • D + (k n)⁻¹ • S
  refine ⟨fun _ => D, Y, fun n => ⟨pdD, (pdD.smul (k_pos n)).add_posSemidef
    (pdS.smul (inv_pos.mpr (k_pos n))).posSemidef⟩, ?_, ?_⟩
  · have he (n : ℕ) : matrixComm D (Y n) = (k n)⁻¹ • matrixComm D S := by
      simp only [Y, matrixComm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, add_sub_add_left_eq_sub, smul_sub]
    simpa only [he, zero_smul] using k_inv_limit.smul_const (matrixComm D S)
  · intro h
    have hEntry : Continuous (fun B : M => (B 0 1).re) := by fun_prop
    have hlim := (hEntry.tendsto 0).comp h
    have he (n : ℕ) : (normalComm (D * Y n) 0 1).re = -3 := by
      have hn : k n ≠ 0 := (k_pos n).ne'
      let v := k n
      have hDD : D * D = !![4, 0; 0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
      have hDS : D * S = !![2, 2; 1, 2] := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [D, S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
      have hprod : D * Y n = !![↑(4*v+v⁻¹*2), ↑(v⁻¹*2); ↑(v⁻¹), ↑(v+v⁻¹*2)] := by
        change D * (v • D + v⁻¹ • S) = _
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hDD, hDS]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
        ring
      rw [hprod]
      simp only [normalComm, matrixComm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← Complex.ofReal_sub, Complex.ofReal_re]
      have hv : v ≠ 0 := hn
      field_simp [hv]
      ring
    have hh : Tendsto (fun _ : ℕ => (-3 : ℝ)) atTop (𝓝 0) := by
      change Tendsto (fun n => (normalComm (D * Y n) 0 1).re) atTop (𝓝 0) at hlim
      simpa only [he] using hlim
    have := tendsto_nhds_unique tendsto_const_nhds hh
    norm_num at this

private abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

private lemma pd_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u v w : ℂ) :
    let L : M3 := !![1, 0, 0; u, 1, 0; v, w, 1]
    (L * diagonal (![a, b, c] : Fin 3 → ℂ) * Lᴴ).PosDef := by
  dsimp only
  apply PosDef.mul_mul_conjTranspose_same
  · apply PosDef.diagonal
    intro i
    fin_cases i <;> simpa [Complex.lt_def]
  · rw [vecMul_injective_iff_isUnit, isUnit_iff_isUnit_det]
    simp [det_fin_three]

private theorem three : ThreeDimensionalFailure := by
  let X : M3 := diagonal ![1/5, 7/5, 1]
  let Y : M3 := !![91, 16, 1; 16, 37/7, 1; 1, 1, 4]
  let W : M3 := !![4/5, -3/5, 0; 3/5, 4/5, 0; 0, 0, 1]
  let P : M3 := !![28, 7, 1; 7, 4, 1; 1, 1, 4]
  have hX : X.PosDef := by
    apply PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.lt_def]
  have hY : Y.PosDef := by
    have h := pd_three 91 (225/91) (26/7) (by norm_num) (by norm_num) (by norm_num)
      (16/91) (1/91) (1/3)
    dsimp only at h
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Y, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, Matrix.conjTranspose_apply, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Fin.ext_iff, Complex.conj_ofNat]
  have hP : P.PosDef := by
    have h := pd_three 28 (9/4) (26/7) (by norm_num) (by norm_num) (by norm_num)
      (1/4) (1/28) (1/3)
    dsimp only at h
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, Matrix.conjTranspose_apply, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Fin.ext_iff, Complex.conj_ofNat]
  have hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [W, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Fin.ext_iff, Complex.conj_ofNat]
  have hA : X * Y = W * P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, Y, W, P, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Fin.ext_iff, Complex.conj_ofNat]
  refine ⟨X, Y, W, P, hX, hY, hW, hP, hA, ?_⟩
  intro z hz
  let C : M3 := X * Y - Y * X
  have hc : Commute C (Complex.I • (z • C)) := by
    change C * (Complex.I • (z • C)) = (Complex.I • (z • C)) * C
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hc := hc.exp_right
  rw [show NormedSpace.exp (Complex.I • (z • C)) = W from hz] at hc
  have hC : C = !![0, -96/5, -4/5; 96/5, 0, 2/5; 4/5, -2/5, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C, X, Y, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal,
        Matrix.sub_apply, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Fin.ext_iff]
  rw [hC] at hc
  have hn := congrArg (fun A : M3 => (A 0 2).re) hc.eq
  norm_num [W, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail,
    Matrix.cons_val_two, Fin.ext_iff] at hn

end OMA.Polar409175

theorem OMA.solution : type_of% @OMA.S_mo_409175.main := by
  exact ⟨Polar409175.sequence_one Polar409175.formula, Polar409175.sequence_two,
    Polar409175.formula, Polar409175.three⟩
