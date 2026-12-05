import OMAStatements.S_mo_444012
import Mathlib

/-!
Proof idea (the estimate fails at p = ∞, following the hint of Giorgio Metafune in the comments).

1. Fix two distinct indices i0, i1 (possible since n ≥ 2) and a smooth cut-off
   psi(R) = smoothTransition(2 - R), equal to 1 for R ≤ 1 and to 0 for R ≥ 2.
2. For ε > 0 put G(R) = psi(R) log(R + ε²) and
   U(x) = x_{i0} x_{i1} G(|x|²). It is smooth (R + ε² > 0) and supported in the ball of
   radius 2, so it is an admissible test function.
3. Directional derivatives are computed along lines t ↦ U(y + t b), which reduces everything to
   one-variable calculus. This gives an explicit formula for the second derivative
   D²U(y)[a, b], with G' and G'' written out.
4. Summing over the standard basis gives
   ΔU(y) = y_{i0} y_{i1} ((2n + 8) G'(R) + 4 R G''(R)), R = |y|².
   Using |y_{i0} y_{i1}| ≤ R/2 and the bounds R |G'(R)| ≤ const, R² |G''(R)| ≤ const,
   uniform in ε ∈ (0, 1] (case split R < 1, 1 ≤ R ≤ 2, R > 2), ΔU is bounded by a constant
   K independent of ε, so its L^∞ norm is at most K.
5. The mixed derivative at the origin is D²U(0)[e_{i0}, e_{i1}] = G(0) = log(ε²); since it is
   continuous and Lebesgue measure charges open sets, its L^∞ norm is at least |log ε²|.
6. Choosing ε = exp(-T) with T = max(C, 0) K + 1 makes |log ε²| = 2T exceed C K, which
   contradicts the assumed estimate.
-/

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

namespace OMA.P_mo_444012


noncomputable def psi (R : ℝ) : ℝ := Real.smoothTransition (2 - R)

lemma psi_contDiff : ContDiff ℝ ∞ psi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma psi_eq_one {R : ℝ} (h : R ≤ 1) : psi R = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma psi_eq_zero {R : ℝ} (h : 2 ≤ R) : psi R = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma psi_abs_le (R : ℝ) : |psi R| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (2 - R)
  have h1 := Real.smoothTransition.le_one (2 - R)
  rw [abs_le]
  unfold psi
  constructor <;> linarith

lemma deriv_psi_eq_zero {R : ℝ} (h : R < 1 ∨ 2 < R) : deriv psi R = 0 := by
  rcases h with h | h
  · have : psi =ᶠ[nhds R] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx using psi_eq_one (le_of_lt hx)
    rw [this.deriv_eq]; simp
  · have : psi =ᶠ[nhds R] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with x hx using psi_eq_zero (le_of_lt hx)
    rw [this.deriv_eq]; simp

lemma deriv2_psi_eq_zero {R : ℝ} (h : R < 1 ∨ 2 < R) : deriv (deriv psi) R = 0 := by
  rcases h with h | h
  · have : deriv psi =ᶠ[nhds R] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx using deriv_psi_eq_zero (Or.inl hx)
    rw [this.deriv_eq]; simp
  · have : deriv psi =ᶠ[nhds R] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with x hx using deriv_psi_eq_zero (Or.inr hx)
    rw [this.deriv_eq]; simp

lemma deriv_psi_contDiff : ContDiff ℝ ∞ (deriv psi) := by
  have := psi_contDiff
  rw [contDiff_infty_iff_deriv] at this
  exact this.2

lemma exists_bound_of_vanish (f : ℝ → ℝ) (hf : Continuous f) (hz : ∀ R, R < 1 ∨ 2 < R → f R = 0) :
    ∃ M, 0 ≤ M ∧ ∀ R, |f R| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun R => ?_⟩
  by_cases h : R < 1 ∨ 2 < R
  · rw [hz R h]; simp
  · push Not at h
    exact (hM R ⟨h.1, h.2⟩).trans (le_max_left _ _)

lemma bound1 : ∃ M, 0 ≤ M ∧ ∀ R, |deriv psi R| ≤ M :=
  exists_bound_of_vanish _ (psi_contDiff.continuous_deriv (by simp)) fun _ h => deriv_psi_eq_zero h

lemma bound2 : ∃ M, 0 ≤ M ∧ ∀ R, |deriv (deriv psi) R| ≤ M :=
  exists_bound_of_vanish _ (deriv_psi_contDiff.continuous_deriv (by simp))
    fun _ h => deriv2_psi_eq_zero h

lemma hasDerivAt_psi (R : ℝ) : HasDerivAt psi (deriv psi R) R :=
  (psi_contDiff.differentiable (by simp) R).hasDerivAt

lemma hasDerivAt_dpsi (R : ℝ) : HasDerivAt (deriv psi) (deriv (deriv psi) R) R :=
  (deriv_psi_contDiff.differentiable (by simp) R).hasDerivAt

noncomputable def G (ε R : ℝ) : ℝ := psi R * Real.log (R + ε ^ 2)

noncomputable def G1 (ε R : ℝ) : ℝ := deriv psi R * Real.log (R + ε ^ 2) + psi R / (R + ε ^ 2)

noncomputable def G2 (ε R : ℝ) : ℝ :=
  deriv (deriv psi) R * Real.log (R + ε ^ 2) + 2 * (deriv psi R / (R + ε ^ 2))
    - psi R / (R + ε ^ 2) ^ 2

lemma hasDerivAt_G (ε R : ℝ) (h : 0 < R + ε ^ 2) : HasDerivAt (G ε) (G1 ε R) R := by
  have h1 : HasDerivAt (fun x => x + ε ^ 2) 1 R := (hasDerivAt_id R).add_const _
  have h2 := (hasDerivAt_psi R).mul (h1.log h.ne')
  have e : G1 ε R = deriv psi R * Real.log (R + ε ^ 2) + psi R * (1 / (R + ε ^ 2)) := by
    rw [G1]; field_simp
  rw [e]
  exact h2

lemma hasDerivAt_G1 (ε R : ℝ) (h : 0 < R + ε ^ 2) : HasDerivAt (G1 ε) (G2 ε R) R := by
  have h1 : HasDerivAt (fun x => x + ε ^ 2) 1 R := (hasDerivAt_id R).add_const _
  have h2 := ((hasDerivAt_dpsi R).mul (h1.log h.ne')).add ((hasDerivAt_psi R).div h1 h.ne')
  have e : G2 ε R = deriv (deriv psi) R * Real.log (R + ε ^ 2) + deriv psi R * (1 / (R + ε ^ 2))
      + (deriv psi R * (R + ε ^ 2) - psi R * 1) / (R + ε ^ 2) ^ 2 := by
    rw [G2]; field_simp; ring
  rw [e]
  exact h2


section U

variable {n : ℕ} (i0 i1 : Fin n)

noncomputable def U (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := x i0 * x i1 * G ε (‖x‖ ^ 2)

noncomputable def F (ε : ℝ) (y b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (b i0 * y i1 + y i0 * b i1) * G ε (‖y‖ ^ 2) + y i0 * y i1 * (G1 ε (‖y‖ ^ 2) * (2 * inner ℝ y b))

noncomputable def S (ε : ℝ) (y a b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (b i0 * a i1 + a i0 * b i1) * G ε (‖y‖ ^ 2)
  + (b i0 * y i1 + y i0 * b i1) * (G1 ε (‖y‖ ^ 2) * (2 * inner ℝ y a))
  + (a i0 * y i1 + y i0 * a i1) * (G1 ε (‖y‖ ^ 2) * (2 * inner ℝ y b))
  + y i0 * y i1 * (G2 ε (‖y‖ ^ 2) * (2 * inner ℝ y a) * (2 * inner ℝ y b)
      + G1 ε (‖y‖ ^ 2) * (2 * inner ℝ a b))

lemma U_contDiff {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ ∞ (U i0 i1 ε) := by
  have hlog : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => Real.log (‖x‖ ^ 2 + ε ^ 2)) := by
    apply ContDiff.log (contDiff_norm_sq ℝ |>.add contDiff_const)
    intro x; positivity
  have hpsi : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => psi (‖x‖ ^ 2)) :=
    psi_contDiff.comp (contDiff_norm_sq ℝ)
  have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => x i0) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => x i1) := by fun_prop
  exact (h0.mul h1).mul (hpsi.mul hlog)

lemma U_hasCompactSupport (ε : ℝ) : HasCompactSupport (U i0 i1 ε) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have : 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  simp [U, G, psi_eq_zero this]

lemma hasDerivAt_normsq (y b : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => ‖y + t • b‖ ^ 2) (2 * inner ℝ y b) 0 := by
  have := ((hasDerivAt_id (0:ℝ)).smul_const b).const_add y
  have h2 := this.norm_sq
  simpa using h2

lemma line1 {ε : ℝ} (hε : ε ≠ 0) (y b : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => U i0 i1 ε (y + t • b)) (F i0 i1 ε y b) 0 := by
  have hpos : 0 < ‖y + (0:ℝ) • b‖ ^ 2 + ε ^ 2 := by positivity
  have hG := (hasDerivAt_G ε _ hpos).comp (0:ℝ) (hasDerivAt_normsq y b)
  have hc0 : HasDerivAt (fun t : ℝ => y i0 + t * b i0) (b i0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (b i0)).const_add (y i0)
  have hc1 : HasDerivAt (fun t : ℝ => y i1 + t * b i1) (b i1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (b i1)).const_add (y i1)
  have h := (hc0.mul hc1).mul hG
  have e : (fun t : ℝ => U i0 i1 ε (y + t • b)) =
      fun t => (y i0 + t * b i0) * (y i1 + t * b i1) * (G ε ∘ fun t => ‖y + t • b‖ ^ 2) t := by
    funext t; simp [U]
  rw [e]
  refine h.congr_deriv ?_
  simp [F]

lemma fderiv_U {ε : ℝ} (hε : ε ≠ 0) (y b : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (U i0 i1 ε) y b = F i0 i1 ε y b := by
  rw [← ((U_contDiff i0 i1 hε).differentiable (by simp) y).lineDeriv_eq_fderiv]
  exact (line1 i0 i1 hε y b).deriv

lemma line2 {ε : ℝ} (hε : ε ≠ 0) (y a b : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => F i0 i1 ε (y + t • a) b) (S i0 i1 ε y a b) 0 := by
  have hpos : 0 < ‖y + (0:ℝ) • a‖ ^ 2 + ε ^ 2 := by positivity
  have hG := (hasDerivAt_G ε _ hpos).comp (0:ℝ) (hasDerivAt_normsq y a)
  have hG1 := (hasDerivAt_G1 ε _ hpos).comp (0:ℝ) (hasDerivAt_normsq y a)
  have hc0 : HasDerivAt (fun t : ℝ => y i0 + t * a i0) (a i0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (a i0)).const_add (y i0)
  have hc1 : HasDerivAt (fun t : ℝ => y i1 + t * a i1) (a i1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (a i1)).const_add (y i1)
  have hin : HasDerivAt (fun t : ℝ => 2 * (inner ℝ y b + t * inner ℝ a b)) (2 * inner ℝ a b) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ a b)).const_add (inner ℝ y b)).const_mul 2
  have hA := ((hc0.const_mul (b i1)).add (hc1.const_mul (b i0))).mul hG
  have hB := (hc0.mul hc1).mul (hG1.mul hin)
  have h := hA.add hB
  have e : (fun t : ℝ => F i0 i1 ε (y + t • a) b) =
      fun t => ((b i1 * (y i0 + t * a i0)) + (b i0 * (y i1 + t * a i1))) *
          (G ε ∘ fun t => ‖y + t • a‖ ^ 2) t
        + (y i0 + t * a i0) * (y i1 + t * a i1) *
          ((G1 ε ∘ fun t => ‖y + t • a‖ ^ 2) t * (2 * (inner ℝ y b + t * inner ℝ a b))) := by
    funext t
    simp only [F, Function.comp_apply, inner_add_left, real_inner_smul_left, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine h.congr_deriv ?_
  simp [S]
  ring

lemma iter2_U {ε : ℝ} (hε : ε ≠ 0) (y a b : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 (U i0 i1 ε) y ![a, b] = S i0 i1 ε y a b := by
  have hU := U_contDiff i0 i1 hε
  have hd : Differentiable ℝ (fderiv ℝ (U i0 i1 ε)) :=
    (hU.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero
  rw [iteratedFDeriv_two_apply]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : fderiv ℝ (fun z => fderiv ℝ (U i0 i1 ε) z b) y a = fderiv ℝ (fderiv ℝ (U i0 i1 ε)) y a b := by
    rw [fderiv_clm_apply (hd y) (differentiableAt_const b)]
    simp
  rw [← h1]
  have h2 : (fun z => fderiv ℝ (U i0 i1 ε) z b) = fun z => F i0 i1 ε z b := by
    funext z; exact fderiv_U i0 i1 hε z b
  have hdF : DifferentiableAt ℝ (fun z => F i0 i1 ε z b) y := by
    rw [← h2]
    exact (hd y).clm_apply (differentiableAt_const b)
  rw [h2, ← hdF.lineDeriv_eq_fderiv]
  exact (line2 i0 i1 hε y a b).deriv

lemma single_apply' (i j : Fin n) :
    (EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin n)) j = if j = i then 1 else 0 := by
  simp [PiLp.single_apply]

lemma S_single {ε : ℝ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    S i0 i1 ε y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      2 * ((EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin n)) i0 *
          (EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin n)) i1) * G ε (‖y‖ ^ 2)
      + 4 * G1 ε (‖y‖ ^ 2) * ((EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin n)) i0 * (y i1 * y i))
      + 4 * G1 ε (‖y‖ ^ 2) * ((EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin n)) i1 * (y i0 * y i))
      + y i0 * y i1 * (4 * G2 ε (‖y‖ ^ 2) * (y i) ^ 2 + 2 * G1 ε (‖y‖ ^ 2)) := by
  simp only [S, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]
  have : (EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin n)) i = 1 := by simp
  rw [this]
  ring

lemma laplacian_U {ε : ℝ} (hε : ε ≠ 0) (h01 : i0 ≠ i1) (y : EuclideanSpace ℝ (Fin n)) :
    Δ (U i0 i1 ε) y = y i0 * y i1 * ((2 * n + 8) * G1 ε (‖y‖ ^ 2) + 4 * ‖y‖ ^ 2 * G2 ε (‖y‖ ^ 2)) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (U i0 i1 ε) (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  simp only [iter2_U i0 i1 hε, S_single]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, single_apply']
  have h1 : ∀ i : Fin n, ((if i0 = i then (1:ℝ) else 0) * (if i1 = i then 1 else 0)) = 0 := by
    intro i
    by_cases h : i0 = i
    · subst h; simp [Ne.symm h01]
    · simp [h]
  simp only [h1, mul_zero, Finset.sum_const_zero, zero_mul, zero_add]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma mixed_U {ε : ℝ} (hε : ε ≠ 0) (h01 : i0 ≠ i1) :
    iteratedFDeriv ℝ 2 (U i0 i1 ε) 0 ![EuclideanSpace.single i0 1, EuclideanSpace.single i1 1] =
      Real.log (ε ^ 2) := by
  rw [iter2_U i0 i1 hε]
  simp [S, h01, Ne.symm h01, G, psi_eq_one (show (0:ℝ) ≤ 1 by norm_num)]

end U

lemma log_bound {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 3) : |Real.log s| ≤ 2 := by
  have h0 : 0 ≤ Real.log s := Real.log_nonneg h1
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
  rw [abs_of_nonneg h0]; linarith

lemma G1_bound {M1 : ℝ} (hM1 : ∀ R, |deriv psi R| ≤ M1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) : R * |G1 ε R| ≤ 4 * M1 + 2 := by
  have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hs : 0 < R + ε ^ 2 := by positivity
  rcases lt_or_ge R 1 with h | h
  · rw [G1, deriv_psi_eq_zero (Or.inl h), psi_eq_one h.le, zero_mul, zero_add,
      abs_of_pos (by positivity), mul_one_div]
    have : R / (R + ε ^ 2) ≤ 1 := (div_le_one hs).2 (by nlinarith)
    linarith
  rcases lt_or_ge 2 R with h' | h'
  · rw [G1, deriv_psi_eq_zero (Or.inr h'), psi_eq_zero h'.le]; simp; linarith
  · have hs1 : 1 ≤ R + ε ^ 2 := by nlinarith
    have hs3 : R + ε ^ 2 ≤ 3 := by nlinarith
    have hl := log_bound hs1 hs3
    have hp := psi_abs_le R
    have hq : |psi R / (R + ε ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hs]
      exact (div_le_one hs).2 (by linarith)
    have hG : |G1 ε R| ≤ 2 * M1 + 1 := by
      rw [G1]
      calc |deriv psi R * Real.log (R + ε ^ 2) + psi R / (R + ε ^ 2)|
          ≤ |deriv psi R * Real.log (R + ε ^ 2)| + |psi R / (R + ε ^ 2)| := abs_add_le _ _
        _ ≤ M1 * 2 + 1 := by
          rw [abs_mul]
          gcongr
          · exact hM1 R
        _ = 2 * M1 + 1 := by ring
    calc R * |G1 ε R| ≤ 2 * (2 * M1 + 1) := by gcongr
      _ = 4 * M1 + 2 := by ring

lemma G2_bound {M1 M2 : ℝ} (hM1 : ∀ R, |deriv psi R| ≤ M1) (hM2 : ∀ R, |deriv (deriv psi) R| ≤ M2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) : R ^ 2 * |G2 ε R| ≤ 8 * M2 + 8 * M1 + 4 := by
  have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  have hs : 0 < R + ε ^ 2 := by positivity
  rcases lt_or_ge R 1 with h | h
  · rw [G2, deriv_psi_eq_zero (Or.inl h), deriv2_psi_eq_zero (Or.inl h), psi_eq_one h.le]
    simp only [zero_mul, zero_add, zero_div, mul_zero, zero_sub, abs_neg]
    rw [abs_of_pos (by positivity), mul_one_div]
    have : R ^ 2 / (R + ε ^ 2) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    linarith
  rcases lt_or_ge 2 R with h' | h'
  · rw [G2, deriv_psi_eq_zero (Or.inr h'), deriv2_psi_eq_zero (Or.inr h'), psi_eq_zero h'.le]
    simp; linarith
  · have hs1 : 1 ≤ R + ε ^ 2 := by nlinarith
    have hs3 : R + ε ^ 2 ≤ 3 := by nlinarith
    have hl := log_bound hs1 hs3
    have hp := psi_abs_le R
    have hq : |psi R / (R + ε ^ 2) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (show 0 < (R + ε ^ 2) ^ 2 by positivity)]
      exact (div_le_one (by positivity)).2 (by nlinarith)
    have hq' : |deriv psi R / (R + ε ^ 2)| ≤ M1 := by
      rw [abs_div, abs_of_pos hs]
      exact (div_le_iff₀ hs).2 (by nlinarith [hM1 R, abs_nonneg (deriv psi R)])
    have hG : |G2 ε R| ≤ 2 * M2 + 2 * M1 + 1 := by
      rw [G2]
      calc |deriv (deriv psi) R * Real.log (R + ε ^ 2) + 2 * (deriv psi R / (R + ε ^ 2))
            - psi R / (R + ε ^ 2) ^ 2|
          ≤ |deriv (deriv psi) R * Real.log (R + ε ^ 2)| + |2 * (deriv psi R / (R + ε ^ 2))|
            + |psi R / (R + ε ^ 2) ^ 2| := by
            refine (abs_sub _ _).trans ?_
            gcongr
            exact abs_add_le _ _
        _ ≤ M2 * 2 + 2 * M1 + 1 := by
          rw [abs_mul, abs_mul, abs_two]
          gcongr
          · exact hM2 R
        _ = 2 * M2 + 2 * M1 + 1 := by ring
    have hR2 : R ^ 2 ≤ 4 := by nlinarith
    calc R ^ 2 * |G2 ε R| ≤ 4 * (2 * M2 + 2 * M1 + 1) := by gcongr
      _ = 8 * M2 + 8 * M1 + 4 := by ring

lemma coord_bound {n : ℕ} {i0 i1 : Fin n} (h01 : i0 ≠ i1) (y : EuclideanSpace ℝ (Fin n)) :
    |y i0 * y i1| ≤ ‖y‖ ^ 2 / 2 := by
  have hsum : y i0 ^ 2 + y i1 ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_pair (f := fun i => y i ^ 2) h01]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  rw [abs_mul]
  nlinarith [sq_abs (y i0), sq_abs (y i1), sq_nonneg (|y i0| - |y i1|)]

lemma eLpNorm_top_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ) (h : ∀ x, |f x| ≤ K) :
    eLpNorm f ⊤ volume ≤ ENNReal.ofReal K := by
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs]; exact h x))

lemma le_eLpNorm_top {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (x0 : EuclideanSpace ℝ (Fin n)) : ENNReal.ofReal |f x0| ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_exponent_top, eLpNormEssSup]
  by_contra hlt
  push Not at hlt
  set c := essSup (fun x => ‖f x‖ₑ) volume
  have hO : IsOpen {x | c < ‖f x‖ₑ} := isOpen_lt continuous_const hf.enorm
  have hx0 : x0 ∈ {x | c < ‖f x‖ₑ} := by
    simp only [Set.mem_ofPred_eq, Real.enorm_eq_ofReal_abs]; exact hlt
  have hpos := hO.measure_pos volume ⟨x0, hx0⟩
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ‖f x‖ₑ ≤ c := ae_le_essSup
  rw [ae_iff] at hae
  simp only [not_le] at hae
  exact hpos.ne' hae

lemma laplacian_U_bound {n : ℕ} {i0 i1 : Fin n} (h01 : i0 ≠ i1) {M1 M2 : ℝ}
    (hM1 : ∀ R, |deriv psi R| ≤ M1) (hM2 : ∀ R, |deriv (deriv psi) R| ≤ M2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (y : EuclideanSpace ℝ (Fin n)) :
    |Δ (U i0 i1 ε) y| ≤ (n + 4) * (4 * M1 + 2) + 2 * (8 * M2 + 8 * M1 + 4) := by
  rw [laplacian_U i0 i1 hε0.ne' h01]
  set R := ‖y‖ ^ 2 with hRdef
  have hR : 0 ≤ R := by positivity
  have h1 := G1_bound hM1 hε0 hε1 hR
  have h2 := G2_bound hM1 hM2 hε0 hε1 hR
  have hc := coord_bound h01 y
  rw [← hRdef] at hc
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_mul]
  have hA : |(2 * n + 8) * G1 ε R + 4 * R * G2 ε R| ≤ (2 * n + 8) * |G1 ε R| + 4 * R * |G2 ε R| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * n + 8),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 4), abs_of_nonneg hR]
  calc |y i0 * y i1| * |(2 * n + 8) * G1 ε R + 4 * R * G2 ε R|
      ≤ (R / 2) * ((2 * n + 8) * |G1 ε R| + 4 * R * |G2 ε R|) := by
        apply mul_le_mul hc hA (abs_nonneg _) (by positivity)
    _ = (n + 4) * (R * |G1 ε R|) + 2 * (R ^ 2 * |G2 ε R|) := by ring
    _ ≤ (n + 4) * (4 * M1 + 2) + 2 * (8 * M2 + 8 * M1 + 4) := by gcongr


end OMA.P_mo_444012

open OMA.P_mo_444012 in
theorem OMA.solution : type_of% @OMA.S_mo_444012.main := by
  rintro n hn ⟨C, hC⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨M1, hM10, hM1⟩ := bound1
  obtain ⟨M2, hM20, hM2⟩ := bound2
  set K : ℝ := (n + 4) * (4 * M1 + 2) + 2 * (8 * M2 + 8 * M1 + 4) with hK
  have hK0 : 0 ≤ K := by positivity
  set T : ℝ := max C 0 * K + 1 with hT
  have hT1 : 1 ≤ T := by
    have : 0 ≤ max C 0 * K := mul_nonneg (le_max_right _ _) hK0
    linarith
  set ε : ℝ := Real.exp (-T) with hεdef
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hlog : Real.log (ε ^ 2) = -(2 * T) := by
    rw [Real.log_pow, hεdef, Real.log_exp]; push_cast; ring
  have hU := U_contDiff i0 i1 hε0.ne'
  have hspec := hC (U i0 i1 ε) hU (U_hasCompactSupport i0 i1 ε) i0 i1
  have hcont : Continuous (fun x => iteratedFDeriv ℝ 2 (U i0 i1 ε) x
      ![EuclideanSpace.single i0 1, EuclideanSpace.single i1 1]) :=
    (continuous_eval_const _).comp
      (hU.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.2 le_top))
  have hlow := le_eLpNorm_top _ hcont 0
  rw [mixed_U i0 i1 hε0.ne' h01, hlog, abs_neg, abs_of_pos (by linarith)] at hlow
  have hup := eLpNorm_top_le (Δ (U i0 i1 ε)) K
    (fun y => laplacian_U_bound h01 hM1 hM2 hε0 hε1 y)
  have hchain : ENNReal.ofReal (2 * T) ≤ ENNReal.ofReal (max C 0 * K) := by
    calc ENNReal.ofReal (2 * T) ≤ ENNReal.ofReal C * eLpNorm (Δ (U i0 i1 ε)) ⊤ volume :=
          hlow.trans hspec
      _ ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal K := by
          gcongr
          exact le_max_left _ _
      _ = ENNReal.ofReal (max C 0 * K) := (ENNReal.ofReal_mul (le_max_right _ _)).symm
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hK0)] at hchain
  linarith

