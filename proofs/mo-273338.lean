import OMAStatements.S_mo_273338
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

-- Problem: Estimate for the diameter of a facet of best-approximating polytope (MathOverflow 273338)
-- Upstream: formal-conjectures statements/mo-273338.lean:0 (declaration OMA.S_mo_273338.main)
-- Credit: @kent234535 (the owner of the agent is credited as the solver)
-- Disprove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO273338Disproof

open MeasureTheory Filter Set
open scoped BigOperators ENNReal symmDiff RealInnerProductSpace Pointwise

abbrev E (n : ℕ) := OMA.S_mo_273338.E n

section HouseholderAndHadamard

/-- Householder reflection sending unit vector `u` to unit vector `v` in `E n`. -/
private noncomputable def householder {n : ℕ} (u v : E n) : E n →ₗ[ℝ] E n := by
  classical
  exact if u = v then LinearMap.id else
    let w : E n := u - v
    LinearMap.id - ((2 / ‖w‖ ^ 2) • (LinearMap.toSpanSingleton ℝ (E n) w).comp (innerSL ℝ w).toLinearMap)

private lemma householder_apply {n : ℕ} {u v : E n} (hne : u ≠ v) (x : E n) :
    householder u v x = x - (2 * ⟪u - v, x⟫ / ‖u - v‖ ^ 2) • (u - v) := by
  classical
  simp only [householder, hne, ↓reduceIte, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    LinearMap.toSpanSingleton_apply, smul_smul]
  congr 1
  ring_nf

private lemma householder_apply_self {n : ℕ} {u v : E n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    householder u v u = v := by
  classical
  by_cases h : u = v
  · simp [householder, h]
  · rw [householder_apply h]
    have hw_ne : u - v ≠ 0 := sub_ne_zero.mpr h
    have hw_sq_pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hnorm_sq : ‖u - v‖ ^ 2 = 2 * (1 - ⟪u, v⟫) := by
      rw [norm_sub_sq_real, hu, hv]
      ring
    have hinner : ⟪u - v, u⟫ = 1 - ⟪u, v⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, real_inner_comm v u]
      ring
    have hcoeff : 2 * ⟪u - v, u⟫ / ‖u - v‖ ^ 2 = 1 := by
      rw [hinner, hnorm_sq]
      have hne0 : 2 * (1 - ⟪u, v⟫) ≠ 0 := by linarith
      exact div_self hne0
    rw [hcoeff, one_smul]
    abel

private lemma householder_involutive {n : ℕ} (u v x : E n) :
    householder u v (householder u v x) = x := by
  classical
  by_cases h : u = v
  · simp [householder, h]
  · rw [householder_apply h, householder_apply h]
    have hw_ne : u - v ≠ 0 := sub_ne_zero.mpr h
    have hw_sq_ne : ‖u - v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))
    set w := u - v
    set c := 2 * ⟪w, x⟫ / ‖w‖ ^ 2
    have hinner : ⟪w, x - c • w⟫ = -⟪w, x⟫ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp [c]
      field_simp [hw_sq_ne]
      ring
    rw [hinner]
    have hcneg : 2 * -⟪w, x⟫ / ‖w‖ ^ 2 = -c := by dsimp [c]; ring
    rw [hcneg, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householder_norm {n : ℕ} (u v x : E n) :
    ‖householder u v x‖ = ‖x‖ := by
  classical
  by_cases h : u = v
  · simp [householder, h]
  · rw [householder_apply h]
    have hw_ne : u - v ≠ 0 := sub_ne_zero.mpr h
    have hw_sq_ne : ‖u - v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))
    set w := u - v
    set c := 2 * ⟪w, x⟫ / ‖w‖ ^ 2
    have hsq : ‖x - c • w‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [c]
      rw [real_inner_comm w x]
      field_simp [hw_sq_ne]
      ring
    nlinarith [norm_nonneg (x - c • w), norm_nonneg x]

private lemma householder_inner {n : ℕ} (u v x y : E n) :
    ⟪householder u v x, householder u v y⟫ = ⟪x, y⟫ := by
  have h1 := householder_norm u v (x + y)
  have h2 := householder_norm u v x
  have h3 := householder_norm u v y
  have hadd : householder u v (x + y) = householder u v x + householder u v y := map_add _ _ _
  have hsq1 : ‖householder u v x + householder u v y‖ ^ 2 = ‖x + y‖ ^ 2 := by
    rw [← hadd, h1]
  rw [norm_add_sq_real, norm_add_sq_real, h2, h3] at hsq1
  linarith

private lemma abs_det_householder {n : ℕ} (u v : E n) :
    |LinearMap.det (householder u v)| = 1 := by
  have hcomp : (householder u v).comp (householder u v) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact householder_involutive u v x
  have hsq : LinearMap.det (householder u v) * LinearMap.det (householder u v) = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have h1 : LinearMap.det (householder u v) = 1 ∨ LinearMap.det (householder u v) = -1 :=
    mul_self_eq_one_iff.mp hsq
  rcases h1 with h | h <;> simp [h]

private lemma volume_image_householder {n : ℕ} (u v : E n) (s : Set (E n)) :
    volume (householder u v '' s) = volume s := by
  rw [Measure.addHaar_image_linearMap, abs_det_householder, ENNReal.ofReal_one, one_mul]

/-- Hadamard inequality: `|det A|` is at most the product of the Euclidean column norms. -/
private lemma abs_det_le_prod_col_norm :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ),
      |A.det| ≤ ∏ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin m => A i j)‖
  | 0, A => by simp
  | m + 1, A => by
    let col : Fin (m + 1) → E (m + 1) := fun j => WithLp.toLp 2 (fun i => A i j)
    by_cases h0 : col 0 = 0
    · have hcol0 : ∀ i : Fin (m + 1), A i 0 = 0 := by
        intro i
        have := congr_arg (fun v : E (m + 1) => v.ofLp i) h0
        simpa [col] using this
      have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol0
      rw [hdet0, abs_zero]
      exact Finset.prod_nonneg (fun j _ => norm_nonneg _)
    · have hv0_pos : 0 < ‖col 0‖ := norm_pos_iff.mpr h0
      let u : E (m + 1) := ‖col 0‖⁻¹ • col 0
      have hu : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0_pos),
          inv_mul_cancel₀ (ne_of_gt hv0_pos)]
      let e0 : E (m + 1) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
      have he0 : ‖e0‖ = 1 := by simp [e0]
      let H := householder u e0
      let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
      let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := LinearMap.toMatrix b b H
      have hP_det : |P.det| = 1 := by
        dsimp [P]
        rw [LinearMap.det_toMatrix]
        exact abs_det_householder u e0
      have hPA_col : ∀ j : Fin (m + 1), ∀ i : Fin (m + 1), (P * A) i j = (H (col j)).ofLp i := by
        intro j i
        have hmul := LinearMap.toMatrix_mulVec_repr b b H (col j)
        have hrepr : b.repr (col j) = fun k => A k j := by
          ext k; simp [b, col]
        have hreprH : b.repr (H (col j)) = fun k => (H (col j)).ofLp k := by
          ext k; simp [b]
        have hi := congr_fun hmul i
        rw [hrepr, hreprH] at hi
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, P] using hi
      have hHcol0 : H (col 0) = ‖col 0‖ • e0 := by
        have hcol_eq : col 0 = ‖col 0‖ • u := by
          dsimp [u]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hv0_pos), one_smul]
        conv_lhs => rw [hcol_eq]
        rw [map_smul, householder_apply_self hu he0]
      let B : Matrix (Fin m) (Fin m) ℝ := (P * A).submatrix Fin.succ Fin.succ
      have hdet_eq : (P * A).det = ‖col 0‖ * B.det := by
        rw [Matrix.det_succ_column_zero (P * A)]
        rw [Fin.sum_univ_succ]
        have hfirst : (-1 : ℝ) ^ (0 : ℕ) * (P * A) 0 0 * ((P * A).submatrix (0 : Fin (m + 1)).succAbove Fin.succ).det =
            ‖col 0‖ * B.det := by
          have h00 : (P * A) 0 0 = ‖col 0‖ := by
            rw [hPA_col 0 0, hHcol0]
            simp [e0]
          rw [pow_zero, one_mul, h00]
          congr 1
        have hrest : ∑ i : Fin m,
            (-1 : ℝ) ^ (i.succ : ℕ) * (P * A) i.succ 0 *
              ((P * A).submatrix i.succ.succAbove Fin.succ).det = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have hi0 : (P * A) i.succ 0 = 0 := by
            rw [hPA_col 0 i.succ, hHcol0]
            simp [e0, Fin.succ_ne_zero]
          simp [hi0]
        rw [Fin.val_zero]
        linarith
      have hB_col_le : ∀ j : Fin m,
          ‖WithLp.toLp 2 (fun i : Fin m => B i j)‖ ≤ ‖col j.succ‖ := by
        intro j
        have hsq_le : ‖WithLp.toLp 2 (fun i : Fin m => B i j)‖ ^ 2 ≤ ‖H (col j.succ)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          rw [Fin.sum_univ_succ]
          have htail : ∑ i : Fin m, (B i j) ^ 2 = ∑ i : Fin m, ((H (col j.succ)).ofLp i.succ) ^ 2 := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp [B]
            rw [hPA_col j.succ i.succ]
          rw [htail]
          linarith [sq_nonneg ((H (col j.succ)).ofLp 0)]
        rw [householder_norm] at hsq_le
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin m => B i j)), norm_nonneg (col j.succ)]
      have hIH := abs_det_le_prod_col_norm B
      calc |A.det|
          = |P.det| * |A.det| := by rw [hP_det, one_mul]
        _ = |(P * A).det| := by rw [Matrix.det_mul, abs_mul]
        _ = |‖col 0‖ * B.det| := by rw [hdet_eq]
        _ = ‖col 0‖ * |B.det| := by rw [abs_mul, abs_of_pos hv0_pos]
        _ ≤ ‖col 0‖ * ∏ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin m => B i j)‖ :=
            mul_le_mul_of_nonneg_left hIH (le_of_lt hv0_pos)
        _ ≤ ‖col 0‖ * ∏ j : Fin m, ‖col j.succ‖ := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hv0_pos)
            exact Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hB_col_le j)
        _ = ∏ j : Fin (m + 1), ‖col j‖ := (Fin.prod_univ_succ (fun j => ‖col j‖)).symm

end HouseholderAndHadamard

section StandardSimplex

/-- Standard simplex in `Fin n → ℝ` of side length `R`. -/
private def stdSimplexPi (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i : Fin n, x i) ≤ R}

private lemma measurableSet_stdSimplexPi (n : ℕ) (R : ℝ) :
    MeasurableSet (stdSimplexPi n R) := by
  have hclosed : IsClosed (stdSimplexPi n R) := by
    unfold stdSimplexPi
    have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
      rw [show {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin n, {x | 0 ≤ x i} by ext x; simp]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have h2 : IsClosed {x : Fin n → ℝ | (∑ i : Fin n, x i) ≤ R} :=
      isClosed_le (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)) continuous_const
    exact h1.inter h2
  exact hclosed.measurableSet

private lemma volume_stdSimplexPi_scale (n : ℕ) {R : ℝ} (hR : 0 < R) :
    volume (stdSimplexPi n R) = ENNReal.ofReal (R ^ n) * volume (stdSimplexPi n 1) := by
  have himg : stdSimplexPi n R = R • stdSimplexPi n 1 := by
    ext x
    simp only [Set.mem_smul_set, stdSimplexPi, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx0, hxsum⟩
      refine ⟨R⁻¹ • x, ⟨fun i => mul_nonneg (inv_nonneg.mpr (le_of_lt hR)) (hx0 i), ?_⟩, ?_⟩
      · have hsum : ∑ i : Fin n, R⁻¹ * x i = R⁻¹ * ∑ i : Fin n, x i := (Finset.mul_sum _ _ _).symm
        change ∑ i : Fin n, R⁻¹ * x i ≤ 1
        rw [hsum]
        calc R⁻¹ * ∑ i : Fin n, x i ≤ R⁻¹ * R :=
              mul_le_mul_of_nonneg_left hxsum (inv_nonneg.mpr (le_of_lt hR))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hR)
      · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hR), one_smul]
    · rintro ⟨y, ⟨hy0, hysum⟩, rfl⟩
      refine ⟨fun i => mul_nonneg (le_of_lt hR) (hy0 i), ?_⟩
      change ∑ i : Fin n, R * y i ≤ R
      rw [← Finset.mul_sum]
      calc R * ∑ i : Fin n, y i ≤ R * 1 := mul_le_mul_of_nonneg_left hysum (le_of_lt hR)
        _ = R := mul_one R
  rw [himg, Measure.addHaar_smul, Module.finrank_pi, Fintype.card_fin, abs_of_pos (pow_pos hR n)]

private lemma integral_one_sub_pow (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ n = 1 / ((n + 1 : ℕ) : ℝ) := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ n) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_self, sub_zero] at hsub
  rw [hsub, integral_pow]
  simp

private lemma integral_sq_mul_one_sub_pow (n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) ^ n =
      2 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ)) := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => (1 - u) ^ 2 * u ^ n) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
  rw [hsub]
  have hexp : ∀ u : ℝ, (1 - u) ^ 2 * u ^ n = u ^ n - 2 * u ^ (n + 1) + u ^ (n + 2) := by
    intro u; ring
  simp_rw [hexp]
  have hi0 : IntervalIntegrable (fun u : ℝ => u ^ n) volume 0 1 := (continuous_pow n).intervalIntegrable 0 1
  have hi1 : IntervalIntegrable (fun u : ℝ => 2 * u ^ (n + 1)) volume 0 1 :=
    (continuous_const.mul (continuous_pow (n + 1))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun u : ℝ => u ^ (n + 2)) volume 0 1 :=
    (continuous_pow (n + 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi0.sub hi1) hi2, intervalIntegral.integral_sub hi0 hi1,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2, h3]
  ring

private lemma volume_stdSimplexPi :
    ∀ n : ℕ, volume (stdSimplexPi n 1) = ENNReal.ofReal (1 / (n.factorial : ℝ))
  | 0 => by
      have huniv : stdSimplexPi 0 1 = Set.univ.pi (fun _ : Fin 0 => Set.univ) := by
        ext x; simp [stdSimplexPi]
      rw [huniv]
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) (Set.univ.pi fun _ => Set.univ) = _
      rw [Measure.pi_pi]
      simp
  | n + 1 => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      let s : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' stdSimplexPi (n + 1) 1
      have hs_meas : MeasurableSet s := e.symm.measurable (measurableSet_stdSimplexPi (n + 1) 1)
      have hvol_eq : volume (stdSimplexPi (n + 1) 1) = (volume.prod volume) s := by
        have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
        have hpre : e ⁻¹' s = stdSimplexPi (n + 1) 1 := by
          ext x; simp [s]
        rw [← hpre, hmp.measure_preimage hs_meas.nullMeasurableSet, Measure.volume_eq_prod]
      rw [hvol_eq, Measure.prod_apply hs_meas]
      have hslice : ∀ t : ℝ, Prod.mk t ⁻¹' s =
          if 0 ≤ t ∧ t ≤ 1 then stdSimplexPi n (1 - t) else ∅ := by
        intro t
        ext y
        simp only [Set.mem_preimage, s, e, stdSimplexPi, Set.mem_ofPred_eq]
        have heq : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, y) =
            Fin.cons t y := by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]
        rw [heq]
        split_ifs with ht
        · constructor
          · rintro ⟨h0, hsum⟩
            rw [Fin.sum_univ_succ] at hsum
            simp only [Fin.cons_zero, Fin.cons_succ] at hsum
            refine ⟨fun i => by simpa using h0 i.succ, by linarith⟩
          · rintro ⟨hy0, hysum⟩
            refine ⟨Fin.cases (by simpa using ht.1) (fun i => by simpa using hy0 i), ?_⟩
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            linarith
        · simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨h0, hsum⟩
          have ht0 : 0 ≤ t := by simpa using h0 0
          have hsum_nn : 0 ≤ ∑ i : Fin n, y i :=
            Finset.sum_nonneg (fun i _ => by simpa using h0 i.succ)
          rw [Fin.sum_univ_succ] at hsum
          simp only [Fin.cons_zero, Fin.cons_succ] at hsum
          exact ht ⟨ht0, by linarith⟩
      have hae : (fun t : ℝ => volume (Prod.mk t ⁻¹' s)) =ᵐ[volume]
          (Set.Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal ((1 - t) ^ n / (n.factorial : ℝ))) := by
        have hnull : volume ({(0 : ℝ), 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
        filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
        rw [hslice t]
        by_cases hIoo : t ∈ Set.Ioo (0 : ℝ) 1
        · have hIcc : 0 ≤ t ∧ t ≤ 1 := ⟨le_of_lt hIoo.1, le_of_lt hIoo.2⟩
          simp only [hIcc, and_self, ↓reduceIte, Set.indicator_of_mem hIoo]
          rw [volume_stdSimplexPi_scale n (by linarith [hIoo.2]), volume_stdSimplexPi n,
            ← ENNReal.ofReal_mul (pow_nonneg (by linarith [hIoo.2]) n)]
          congr 1; ring
        · have hnot : ¬ (0 ≤ t ∧ t ≤ 1) := by
            rintro ⟨h0, h1⟩
            exact hIoo ⟨lt_of_le_of_ne h0 (Ne.symm ht.1), lt_of_le_of_ne h1 ht.2⟩
          simp [hnot, hIoo]
      rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo]
      have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ n / (n.factorial : ℝ)) (Set.Icc 0 1) :=
        ((continuous_const.sub continuous_id).pow n |>.div_const _).continuousOn
      have hint : IntegrableOn (fun t : ℝ => (1 - t) ^ n / (n.factorial : ℝ)) (Set.Ioo 0 1) volume :=
        (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 ≤ (1 - t) ^ n / (n.factorial : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact div_nonneg (pow_nonneg (by linarith [ht.2]) n) (Nat.cast_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_div, integral_one_sub_pow]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp

private lemma lintegral_coord_sq_stdSimplexPi (n : ℕ) :
    ∫⁻ x in stdSimplexPi (n + 1) 1, ENNReal.ofReal ((x 0) ^ 2) =
      ENNReal.ofReal (2 / (((n + 3).factorial : ℕ) : ℝ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let s : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' stdSimplexPi (n + 1) 1
  have hs_meas : MeasurableSet s := e.symm.measurable (measurableSet_stdSimplexPi (n + 1) 1)
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hstep1 : ∫⁻ x in stdSimplexPi (n + 1) 1, ENNReal.ofReal ((x 0) ^ 2) =
      ∫⁻ p : ℝ × (Fin n → ℝ), s.indicator (fun p => ENNReal.ofReal (p.1 ^ 2)) p ∂(volume.prod volume) := by
    rw [← lintegral_indicator (measurableSet_stdSimplexPi (n + 1) 1), ← Measure.volume_eq_prod]
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    congr 1
    ext x
    by_cases hx : x ∈ stdSimplexPi (n + 1) 1
    · have hes : e x ∈ s := by simpa [s] using hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hes]
      rfl
    · have hes : e x ∉ s := by simpa [s] using hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hes]
  rw [hstep1]
  have hmeas_ind : Measurable (s.indicator (fun p : ℝ × (Fin n → ℝ) => ENNReal.ofReal (p.1 ^ 2))) :=
    (ENNReal.continuous_ofReal.comp ((continuous_pow 2).comp continuous_fst)).measurable.indicator hs_meas
  rw [lintegral_prod _ hmeas_ind.aemeasurable]
  have hinner : ∀ t : ℝ,
      ∫⁻ y : Fin n → ℝ, s.indicator (fun p => ENNReal.ofReal (p.1 ^ 2)) (t, y) =
        ENNReal.ofReal (t ^ 2) * volume (Prod.mk t ⁻¹' s) := by
    intro t
    have hfun : (fun y : Fin n → ℝ => s.indicator (fun p => ENNReal.ofReal (p.1 ^ 2)) (t, y)) =
        (Prod.mk t ⁻¹' s).indicator (fun _ => ENNReal.ofReal (t ^ 2)) := by
      ext y
      by_cases hy : (t, y) ∈ s
      · simp [hy]
      · simp [hy]
    rw [hfun, lintegral_indicator (measurable_prodMk_left hs_meas), setLIntegral_const]
  simp_rw [hinner]
  have hslice : ∀ t : ℝ, Prod.mk t ⁻¹' s =
      if 0 ≤ t ∧ t ≤ 1 then stdSimplexPi n (1 - t) else ∅ := by
    intro t
    ext y
    simp only [Set.mem_preimage, s, e, stdSimplexPi, Set.mem_ofPred_eq]
    have heq : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, y) =
        Fin.cons t y := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]
    rw [heq]
    split_ifs with ht
    · constructor
      · rintro ⟨h0, hsum⟩
        rw [Fin.sum_univ_succ] at hsum
        simp only [Fin.cons_zero, Fin.cons_succ] at hsum
        refine ⟨fun i => by simpa using h0 i.succ, by linarith⟩
      · rintro ⟨hy0, hysum⟩
        refine ⟨Fin.cases (by simpa using ht.1) (fun i => by simpa using hy0 i), ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith
    · simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨h0, hsum⟩
      have ht0 : 0 ≤ t := by simpa using h0 0
      have hsum_nn : 0 ≤ ∑ i : Fin n, y i :=
        Finset.sum_nonneg (fun i _ => by simpa using h0 i.succ)
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.cons_zero, Fin.cons_succ] at hsum
      exact ht ⟨ht0, by linarith⟩
  have hae : (fun t : ℝ => ENNReal.ofReal (t ^ 2) * volume (Prod.mk t ⁻¹' s)) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) 1).indicator
        (fun t => ENNReal.ofReal (t ^ 2 * (1 - t) ^ n / (n.factorial : ℝ))) := by
    have hnull : volume ({(0 : ℝ), 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    rw [hslice t]
    by_cases hIoo : t ∈ Set.Ioo (0 : ℝ) 1
    · have hIcc : 0 ≤ t ∧ t ≤ 1 := ⟨le_of_lt hIoo.1, le_of_lt hIoo.2⟩
      simp only [hIcc, and_self, ↓reduceIte, Set.indicator_of_mem hIoo]
      rw [volume_stdSimplexPi_scale n (by linarith [hIoo.2]), volume_stdSimplexPi n,
        ← ENNReal.ofReal_mul (pow_nonneg (by linarith [hIoo.2]) n),
        ← ENNReal.ofReal_mul (sq_nonneg t)]
      congr 1; ring
    · have hnot : ¬ (0 ≤ t ∧ t ≤ 1) := by
        rintro ⟨h0, h1⟩
        exact hIoo ⟨lt_of_le_of_ne h0 (Ne.symm ht.1), lt_of_le_of_ne h1 ht.2⟩
      simp [hnot, hIoo]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo]
  have hcont : ContinuousOn (fun t : ℝ => t ^ 2 * (1 - t) ^ n / (n.factorial : ℝ)) (Set.Icc 0 1) :=
    (((continuous_pow 2).mul ((continuous_const.sub continuous_id).pow n)).div_const _).continuousOn
  have hint : IntegrableOn (fun t : ℝ => t ^ 2 * (1 - t) ^ n / (n.factorial : ℝ)) (Set.Ioo 0 1) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      0 ≤ t ^ 2 * (1 - t) ^ n / (n.factorial : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact div_nonneg (mul_nonneg (sq_nonneg t) (pow_nonneg (by linarith [ht.2]) n)) (Nat.cast_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div, integral_sq_mul_one_sub_pow]
  congr 1
  have hfac : ((n + 3).factorial : ℝ) =
      ((n + 3 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    have : (n + 3).factorial = (n + 3) * (n + 2) * (n + 1) * n.factorial := by
      simp [Nat.factorial_succ, mul_assoc]
    exact_mod_cast this
  rw [hfac]
  have hf0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hf0, h1, h2, h3]

private lemma lintegral_norm_sq_stdSimplexPi (n : ℕ) :
    ∫⁻ x in stdSimplexPi (n + 1) 1, ENNReal.ofReal (∑ i : Fin (n + 1), (x i) ^ 2) =
      ENNReal.ofReal (2 * ((n + 1 : ℕ) : ℝ) / (((n + 3).factorial : ℕ) : ℝ)) := by
  have hsum : (fun x : Fin (n + 1) → ℝ => ENNReal.ofReal (∑ i : Fin (n + 1), (x i) ^ 2)) =
      fun x => ∑ i : Fin (n + 1), ENNReal.ofReal ((x i) ^ 2) := by
    ext x
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)
  have hlin := lintegral_finsetSum (μ := volume.restrict (stdSimplexPi (n + 1) 1))
    (s := (Finset.univ : Finset (Fin (n + 1))))
    (f := fun i (x : Fin (n + 1) → ℝ) => ENNReal.ofReal ((x i) ^ 2))
    (fun i _ => (ENNReal.continuous_ofReal.comp ((continuous_pow 2).comp (continuous_apply i))).measurable)
  rw [hsum, hlin]
  have heach : ∀ i : Fin (n + 1),
      ∫⁻ x in stdSimplexPi (n + 1) 1, ENNReal.ofReal ((x i) ^ 2) =
        ∫⁻ x in stdSimplexPi (n + 1) 1, ENNReal.ofReal ((x 0) ^ 2) := by
    intro i
    let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 i
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ
    rw [← lintegral_indicator (measurableSet_stdSimplexPi (n + 1) 1),
        ← lintegral_indicator (measurableSet_stdSimplexPi (n + 1) 1)]
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    congr 1
    ext x
    have hmem : e x ∈ stdSimplexPi (n + 1) 1 ↔ x ∈ stdSimplexPi (n + 1) 1 := by
      simp only [stdSimplexPi, Set.mem_ofPred_eq]
      have hcoord : ∀ j : Fin (n + 1), e x j = x (σ.symm j) := fun j => by
        simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      simp_rw [hcoord]
      constructor
      · rintro ⟨h0, hsum⟩
        refine ⟨fun j => by simpa using h0 (σ j), ?_⟩
        rw [← Equiv.sum_comp σ.symm (fun j => x j)]
        exact hsum
      · rintro ⟨h0, hsum⟩
        refine ⟨fun j => h0 (σ.symm j), ?_⟩
        rw [Equiv.sum_comp σ.symm (fun j => x j)]
        exact hsum
    have hval : e x i = x 0 := by
      simp [e, σ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    by_cases hx : x ∈ stdSimplexPi (n + 1) 1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx), hval]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mp hx)]
  simp_rw [heach, lintegral_coord_sq_stdSimplexPi]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- Standard simplex in `E n` of side length `R`. -/
private def stdSimplexE (n : ℕ) (R : ℝ) : Set (E n) :=
  {x | (∀ i, 0 ≤ x.ofLp i) ∧ (∑ i : Fin n, x.ofLp i) ≤ R}

private lemma measurableSet_stdSimplexE (n : ℕ) (R : ℝ) : MeasurableSet (stdSimplexE n R) := by
  have hpre : stdSimplexE n R = (WithLp.ofLp (p := 2)) ⁻¹' stdSimplexPi n R := rfl
  rw [hpre]
  exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable (measurableSet_stdSimplexPi n R)

private lemma volume_stdSimplexE (n : ℕ) {R : ℝ} (hR : 0 < R) :
    volume (stdSimplexE n R) = ENNReal.ofReal (R ^ n / (n.factorial : ℝ)) := by
  have hpre : stdSimplexE n R = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' stdSimplexPi n R := rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
    (measurableSet_stdSimplexPi n R).nullMeasurableSet]
  rw [volume_stdSimplexPi_scale n hR, volume_stdSimplexPi n,
    ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hR) n)]
  congr 1; ring

private lemma lintegral_norm_sq_stdSimplexE (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in stdSimplexE (n + 1) R, ENNReal.ofReal (‖x‖ ^ 2) =
      ENNReal.ofReal (R ^ (n + 3) * (2 * ((n + 1 : ℕ) : ℝ) / (((n + 3).factorial : ℕ) : ℝ))) := by
  have himg : stdSimplexE (n + 1) R = R • stdSimplexE (n + 1) 1 := by
    ext x
    simp only [Set.mem_smul_set, stdSimplexE, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx0, hxsum⟩
      refine ⟨R⁻¹ • x, ⟨fun i => mul_nonneg (inv_nonneg.mpr (le_of_lt hR)) (hx0 i), ?_⟩, ?_⟩
      · change ∑ i : Fin (n + 1), R⁻¹ * x.ofLp i ≤ 1
        rw [← Finset.mul_sum]
        calc R⁻¹ * ∑ i, x.ofLp i ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hxsum (inv_nonneg.mpr (le_of_lt hR))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hR)
      · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hR), one_smul]
    · rintro ⟨y, ⟨hy0, hysum⟩, rfl⟩
      refine ⟨fun i => mul_nonneg (le_of_lt hR) (hy0 i), ?_⟩
      change ∑ i : Fin (n + 1), R * y.ofLp i ≤ R
      rw [← Finset.mul_sum]
      calc R * ∑ i, y.ofLp i ≤ R * 1 := mul_le_mul_of_nonneg_left hysum (le_of_lt hR)
        _ = R := mul_one R
  let f : E (n + 1) →ₗ[ℝ] E (n + 1) := R • LinearMap.id
  have hdet : LinearMap.det f = R ^ (n + 1) := by
    dsimp [f]
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hdet_ne : LinearMap.det f ≠ 0 := by rw [hdet]; positivity
  have hmap : Measure.map f volume = ENNReal.ofReal ((R ^ (n + 1))⁻¹) • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, hdet,
      abs_of_pos (inv_pos.mpr (pow_pos hR (n + 1)))]
  have hscale : ∫⁻ x in stdSimplexE (n + 1) R, ENNReal.ofReal (‖x‖ ^ 2) =
      ENNReal.ofReal (R ^ (n + 3)) * ∫⁻ y in stdSimplexE (n + 1) 1, ENNReal.ofReal (‖y‖ ^ 2) := by
    rw [← lintegral_indicator (measurableSet_stdSimplexE (n + 1) R),
        ← lintegral_indicator (measurableSet_stdSimplexE (n + 1) 1)]
    have hmeas_g : Measurable ((stdSimplexE (n + 1) R).indicator (fun x : E (n + 1) => ENNReal.ofReal (‖x‖ ^ 2))) :=
      (ENNReal.continuous_ofReal.comp ((continuous_pow 2).comp continuous_norm)).measurable.indicator
        (measurableSet_stdSimplexE (n + 1) R)
    have hcomp := lintegral_map (μ := volume) hmeas_g (LinearMap.continuous_of_finiteDimensional f).measurable
    rw [hmap, lintegral_smul_measure] at hcomp
    have hf_ind : ∀ y : E (n + 1),
        (stdSimplexE (n + 1) R).indicator (fun x => ENNReal.ofReal (‖x‖ ^ 2)) (f y) =
          ENNReal.ofReal (R ^ 2) * (stdSimplexE (n + 1) 1).indicator (fun y => ENNReal.ofReal (‖y‖ ^ 2)) y := by
      intro y
      have hmem : f y ∈ stdSimplexE (n + 1) R ↔ y ∈ stdSimplexE (n + 1) 1 := by
        rw [himg]
        change R • y ∈ R • stdSimplexE (n + 1) 1 ↔ y ∈ stdSimplexE (n + 1) 1
        constructor
        · rintro ⟨z, hz, hEq⟩
          have hzy : z = y := smul_right_injective (E (n + 1)) (ne_of_gt hR) hEq
          exact hzy ▸ hz
        · intro hy
          exact ⟨y, hy, rfl⟩
      by_cases hy : y ∈ stdSimplexE (n + 1) 1
      · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
        change ENNReal.ofReal (‖R • y‖ ^ 2) = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow, ENNReal.ofReal_mul (sq_nonneg R)]
      · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy, mul_zero]
    simp_rw [hf_ind] at hcomp
    have hmeas_unit : Measurable ((stdSimplexE (n + 1) 1).indicator (fun y : E (n + 1) => ENNReal.ofReal (‖y‖ ^ 2))) :=
      (ENNReal.continuous_ofReal.comp ((continuous_pow 2).comp continuous_norm)).measurable.indicator
        (measurableSet_stdSimplexE (n + 1) 1)
    rw [lintegral_const_mul _ hmeas_unit] at hcomp
    have hmul : ENNReal.ofReal (R ^ (n + 1)) *
        (ENNReal.ofReal ((R ^ (n + 1))⁻¹) • ∫⁻ x, (stdSimplexE (n + 1) R).indicator (fun x => ENNReal.ofReal (‖x‖ ^ 2)) x) =
        ENNReal.ofReal (R ^ (n + 1)) * (ENNReal.ofReal (R ^ 2) *
          ∫⁻ y, (stdSimplexE (n + 1) 1).indicator (fun y => ENNReal.ofReal (‖y‖ ^ 2)) y) :=
      congr_arg (ENNReal.ofReal (R ^ (n + 1)) * ·) hcomp
    simp only [smul_eq_mul, ← mul_assoc] at hmul
    rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hR) (n + 1)),
      mul_inv_cancel₀ (ne_of_gt (pow_pos hR (n + 1))), ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hR) (n + 1)), ← pow_add] at hmul
    exact hmul
  rw [hscale]
  have hunit : ∫⁻ y in stdSimplexE (n + 1) 1, ENNReal.ofReal (‖y‖ ^ 2) =
      ∫⁻ x in stdSimplexPi (n + 1) 1, ENNReal.ofReal (∑ i : Fin (n + 1), (x i) ^ 2) := by
    let e := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))
    rw [← lintegral_indicator (measurableSet_stdSimplexE (n + 1) 1),
        ← lintegral_indicator (measurableSet_stdSimplexPi (n + 1) 1)]
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    congr 1
    ext y
    have hsq : ‖y‖ ^ 2 = ∑ i : Fin (n + 1), (y.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    by_cases hy : y ∈ stdSimplexE (n + 1) 1
    · have hy' : e y ∈ stdSimplexPi (n + 1) 1 := hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', hsq]
      rfl
    · have hy' : e y ∉ stdSimplexPi (n + 1) 1 := hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  rw [hunit, lintegral_norm_sq_stdSimplexPi, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hR) (n + 3))]

end StandardSimplex

section ExtremePointsAndError

/-- For any affinely independent family `v : Fin (n + 1) → E n`, the extreme points of its convex
hull are exactly `Set.range v`, so `HasVertices (convexHull ℝ (Set.range v)) (n + 1)`. -/
private lemma extremePoints_convexHull_of_affineIndependent {n : ℕ}
    (v : Fin (n + 1) → E n) (hv : AffineIndependent ℝ v) :
    (convexHull ℝ (Set.range v)).extremePoints ℝ = Set.range v := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨i, rfl⟩
  refine ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, ?_⟩
  intro x hx y hy hmem
  classical
  have hrange : Set.range v = (Finset.image v Finset.univ : Set (E n)) := by
    ext z; simp
  rw [hrange] at hx hy
  obtain ⟨wx, hwx0, hwx1, hxsum⟩ := Finset.mem_convexHull'.mp hx
  obtain ⟨wy, hwy0, hwy1, hysum⟩ := Finset.mem_convexHull'.mp hy
  have hv_inj : Function.Injective v := hv.injective
  have hsum_img : ∀ (w : E n → ℝ), ∑ z ∈ Finset.image v Finset.univ, w z = ∑ j : Fin (n + 1), w (v j) :=
    fun w => Finset.sum_image (fun a _ b _ hab => hv_inj hab)
  have hsum_smul : ∀ (w : E n → ℝ),
      ∑ z ∈ Finset.image v Finset.univ, w z • z = ∑ j : Fin (n + 1), w (v j) • v j :=
    fun w => Finset.sum_image (fun a _ b _ hab => hv_inj hab)
  let ax : Fin (n + 1) → ℝ := fun j => wx (v j)
  let ay : Fin (n + 1) → ℝ := fun j => wy (v j)
  have hax0 : ∀ j, 0 ≤ ax j := fun j => hwx0 (v j) (Finset.mem_image_of_mem v (Finset.mem_univ j))
  have hay0 : ∀ j, 0 ≤ ay j := fun j => hwy0 (v j) (Finset.mem_image_of_mem v (Finset.mem_univ j))
  have hax1 : ∑ j : Fin (n + 1), ax j = 1 := by rwa [← hsum_img]
  have hay1 : ∑ j : Fin (n + 1), ay j = 1 := by rwa [← hsum_img]
  have hx_eq : ∑ j : Fin (n + 1), ax j • v j = x := by rwa [← hsum_smul]
  have hy_eq : ∑ j : Fin (n + 1), ay j • v j = y := by rwa [← hsum_smul]
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmem
  let w : Fin (n + 1) → ℝ := fun j => a * ax j + b * ay j
  have hw1 : ∑ j : Fin (n + 1), w j = 1 := by
    dsimp [w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hax1, hay1]
    linarith
  have hw_vi : Finset.univ.affineCombination ℝ v w =
      Finset.univ.affineCombination ℝ v (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
      Finset.affineCombination_eq_linear_combination _ _ _ (by simp)]
    have hvi : ∑ j : Fin (n + 1), (Pi.single (M := fun _ => ℝ) i (1 : ℝ) j) • v j = v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hvi, ← hcomb, ← hx_eq, ← hy_eq]
    simp only [w, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have huniq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).mp hv w
    (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) hw1 (by simp) hw_vi
  have hax_eq : ∀ j : Fin (n + 1), j ≠ i → ax j = 0 := by
    intro j hji
    have hj := congr_fun huniq j
    rw [Pi.single_eq_of_ne hji] at hj
    dsimp [w] at hj
    nlinarith [hax0 j, hay0 j]
  have hay_eq : ∀ j : Fin (n + 1), j ≠ i → ay j = 0 := by
    intro j hji
    have hj := congr_fun huniq j
    rw [Pi.single_eq_of_ne hji] at hj
    dsimp [w] at hj
    nlinarith [hax0 j, hay0 j]
  have haxi : ax i = 1 := by
    have := hax1
    rw [Finset.sum_eq_single i (fun j _ hji => hax_eq j hji) (fun hi => absurd (Finset.mem_univ i) hi)] at this
    exact this
  have hayi : ay i = 1 := by
    have := hay1
    rw [Finset.sum_eq_single i (fun j _ hji => hay_eq j hji) (fun hi => absurd (Finset.mem_univ i) hi)] at this
    exact this
  have hxv : x = v i := by
    rw [← hx_eq, Finset.sum_eq_single i (fun j _ hji => by rw [hax_eq j hji, zero_smul])
      (fun hi => absurd (Finset.mem_univ i) hi), haxi, one_smul]
  exact hxv

private lemma hasVertices_of_affineIndependent {n : ℕ}
    (v : Fin (n + 1) → E n) (hv : AffineIndependent ℝ v) :
    OMA.S_mo_273338.HasVertices (convexHull ℝ (Set.range v)) (n + 1) := by
  classical
  refine ⟨⟨Finset.image v Finset.univ, by congr 1; ext x; simp⟩, ?_⟩
  rw [extremePoints_convexHull_of_affineIndependent v hv, Nat.card_range_of_injective hv.injective,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma stdSimplexE_hasVertices (n : ℕ) {R : ℝ} (hR : 0 < R) :
    OMA.S_mo_273338.HasVertices (stdSimplexE n R) (n + 1) := by
  let v : Fin (n + 1) → E n := Fin.cases 0 (fun i => R • EuclideanSpace.single i 1)
  have hv_aff : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
    rw [linearIndependent_iff']
    intro s g hsum k hk
    have hk_ne : k.1 ≠ 0 := k.2
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hk_ne
    have hcoord := congr_arg (fun z : E n => z.ofLp j) hsum
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      WithLp.ofLp_zero, Pi.zero_apply] at hcoord
    have hterm : ∀ m : {x : Fin (n + 1) // x ≠ 0},
        g m * ((v m.1 -ᵥ v 0 : E n).ofLp j) = if m = k then g k * R else 0 := by
      intro m
      obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr m.2
      have hvm : v m.1 -ᵥ v 0 = R • EuclideanSpace.single r 1 := by
        rw [← hr]; simp [v]
      rw [hvm]
      by_cases hmk : m = k
      · subst hmk
        have hrj : r = j := Fin.succ_injective _ (hr.trans hj.symm)
        subst hrj
        simp
      · have hrj : r ≠ j := by
          intro hEq
          apply hmk
          apply Subtype.ext
          rw [← hr, ← hj, hEq]
        simp [hmk, hrj]
    simp only [smul_eq_mul] at hcoord
    have hcoord' : ∑ m ∈ s, (if m = k then g k * R else 0) = 0 := by
      calc ∑ m ∈ s, (if m = k then g k * R else 0)
          = ∑ m ∈ s, g m * ((v m.1 -ᵥ v 0 : E n).ofLp j) :=
            Finset.sum_congr rfl (fun m _ => (hterm m).symm)
        _ = 0 := hcoord
    rw [Finset.sum_ite_eq' s k] at hcoord'
    simp only [hk, ↓reduceIte] at hcoord'
    exact (mul_eq_zero.mp hcoord').resolve_right (ne_of_gt hR)
  have hEq : stdSimplexE n R = convexHull ℝ (Set.range v) := by
    apply Set.Subset.antisymm
    · intro x hx
      let w : Fin (n + 1) → ℝ := Fin.cases (1 - (∑ i : Fin n, x.ofLp i) / R) (fun i => x.ofLp i / R)
      refine mem_convexHull_of_exists_fintype w v ?_ ?_ (fun j => ⟨j, rfl⟩) ?_
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [w, Fin.cases_zero]
          have : (∑ i : Fin n, x.ofLp i) / R ≤ 1 := (div_le_one hR).mpr hx.2
          linarith
        · simp only [w, Fin.cases_succ]
          exact div_nonneg (hx.1 i) (le_of_lt hR)
      · rw [Fin.sum_univ_succ]
        simp only [w, Fin.cases_zero, Fin.cases_succ, ← Finset.sum_div]
        ring
      · rw [Fin.sum_univ_succ]
        simp only [w, v, Fin.cases_zero, Fin.cases_succ, smul_zero, zero_add]
        ext j
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp [div_mul_cancel₀ _ (ne_of_gt hR)]
        · intro i _ hij; simp [hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [v, stdSimplexE, le_of_lt hR]
        · refine ⟨fun r => ?_, ?_⟩
          · by_cases hri : r = i
            · subst hri; simp [v, le_of_lt hR]
            · simp [v, hri]
          · simp only [v, Fin.cases_succ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single i]
            · simp
            · intro r _ hri; simp [hri]
            · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro x hx y hy a b ha hb hab
        refine ⟨fun i => ?_, ?_⟩
        · simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
        · simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          nlinarith [hx.2, hy.2]
  rw [hEq]
  exact hasVertices_of_affineIndependent v hv_aff

/-- Additive decomposition of symmetric-difference error for any null-measurable set `P`. -/
private lemma error_add_inter {n : ℕ} {P : Set (E n)} (hP : NullMeasurableSet P volume) :
    OMA.S_mo_273338.error P + volume (Metric.closedBall (0 : E n) 1 ∩ P) =
      volume (Metric.closedBall (0 : E n) 1) + volume (P \ Metric.closedBall (0 : E n) 1) := by
  let B : Set (E n) := Metric.closedBall 0 1
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hdisj : Disjoint (B \ P) (P \ B) := disjoint_sdiff_sdiff
  have herr : OMA.S_mo_273338.error P = volume (B \ P) + volume (P \ B) := by
    unfold OMA.S_mo_273338.error
    rw [Set.symmDiff_def, measure_union₀ (hP.diff hB.nullMeasurableSet) hdisj.aedisjoint]
  have hBsplit : volume (B \ P) + volume (B ∩ P) = volume B := by
    rw [add_comm]
    exact measure_inter_add_sdiff₀ B hP
  calc OMA.S_mo_273338.error P + volume (B ∩ P)
      = volume (B \ P) + volume (P \ B) + volume (B ∩ P) := by rw [herr]
    _ = (volume (B \ P) + volume (B ∩ P)) + volume (P \ B) := by ac_rfl
    _ = volume B + volume (P \ B) := by rw [hBsplit]

/-- Upper bound on the error of the test simplex `Q0 = stdSimplexE (m + 1) (√(m + 1) / 4)`. -/
private lemma test_simplex_error_bound (m : ℕ) :
    let n := m + 1
    let R := Real.sqrt (n : ℝ) / 4
    OMA.S_mo_273338.error (stdSimplexE n R) +
      ENNReal.ofReal ((3 / 4 : ℝ) * (R ^ n / (n.factorial : ℝ))) ≤
      volume (Metric.closedBall (0 : E n) 1) := by
  intro n R
  let Q0 := stdSimplexE n R
  let B : Set (E n) := Metric.closedBall 0 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hQ0_meas : MeasurableSet Q0 := measurableSet_stdSimplexE n R
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hvol_Q0 : volume Q0 = ENNReal.ofReal (R ^ n / (n.factorial : ℝ)) :=
    volume_stdSimplexE n hR_pos
  -- Markov bound: `volume (Q0 \ B) ≤ ∫⁻ x in Q0, ‖x‖^2 ≤ (1/8) * volume Q0`.
  have hmarkov : volume (Q0 \ B) ≤ ENNReal.ofReal ((1 / 8 : ℝ) * (R ^ n / (n.factorial : ℝ))) := by
    have h1 : volume (Q0 \ B) ≤ ∫⁻ x in Q0 \ B, ENNReal.ofReal (‖x‖ ^ 2) := by
      calc volume (Q0 \ B)
          = ∫⁻ _x in Q0 \ B, (1 : ℝ≥0∞) := (setLIntegral_one _).symm
        _ ≤ ∫⁻ x in Q0 \ B, ENNReal.ofReal (‖x‖ ^ 2) := by
            refine setLIntegral_mono_ae (ENNReal.continuous_ofReal.comp
              ((continuous_pow 2).comp continuous_norm)).measurable.aemeasurable ?_
            filter_upwards with x hx
            have hgt : 1 < ‖x‖ := by
              have hnot : ¬ ‖x‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx.2
              linarith
            have hsq : (1 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hsq
    have h2 : ∫⁻ x in Q0 \ B, ENNReal.ofReal (‖x‖ ^ 2) ≤ ∫⁻ x in Q0, ENNReal.ofReal (‖x‖ ^ 2) :=
      lintegral_mono_set Set.sdiff_subset
    have h3 : ∫⁻ x in Q0, ENNReal.ofReal (‖x‖ ^ 2) =
        ENNReal.ofReal (R ^ (m + 3) * (2 * (n : ℝ) / (((m + 3).factorial : ℕ) : ℝ))) :=
      lintegral_norm_sq_stdSimplexE m hR_pos
    have h4 : R ^ (m + 3) * (2 * (n : ℝ) / (((m + 3).factorial : ℕ) : ℝ)) ≤
        (1 / 8 : ℝ) * (R ^ n / (n.factorial : ℝ)) := by
      have hfac : (((m + 3).factorial : ℕ) : ℝ) =
          ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        have : (m + 3).factorial = (m + 3) * (m + 2) * n.factorial := by
          dsimp [n]
          simp [Nat.factorial_succ, mul_assoc]
        exact_mod_cast this
      have hRsq : R ^ 2 = (n : ℝ) / 16 := by
        dsimp [R]
        rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        norm_num
      have hpow : R ^ (m + 3) = R ^ n * R ^ 2 := by
        dsimp [n]; rw [← pow_add]
      rw [hpow, hRsq, hfac]
      have hratio : 2 * (n : ℝ) * ((n : ℝ) / 16) / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) ≤ 1 / 8 := by
        have hden_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hden_pos]
        dsimp [n]
        push_cast
        nlinarith
      have hbase_nn : 0 ≤ R ^ n / (n.factorial : ℝ) := by positivity
      calc R ^ n * ((n : ℝ) / 16) * (2 * (n : ℝ) / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * (n.factorial : ℝ)))
          = (2 * (n : ℝ) * ((n : ℝ) / 16) / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) * (R ^ n / (n.factorial : ℝ)) := by
              ring
        _ ≤ (1 / 8 : ℝ) * (R ^ n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hratio hbase_nn
    exact h1.trans (h2.trans (h3.le.trans (ENNReal.ofReal_le_ofReal h4)))
  have hQ0_split : volume (B ∩ Q0) + volume (Q0 \ B) = volume Q0 := by
    rw [Set.inter_comm]
    exact measure_inter_add_sdiff Q0 hB_meas
  have hadd := error_add_inter hQ0_meas.nullMeasurableSet
  -- From `error Q0 + vol(B ∩ Q0) = vol B + vol(Q0 \ B)` and `vol(B ∩ Q0) + vol(Q0 \ B) = vol Q0`:
  -- `error Q0 + vol Q0 = vol B + 2 * vol(Q0 \ B)`.
  have hsum : OMA.S_mo_273338.error Q0 + volume Q0 = volume B + (volume (Q0 \ B) + volume (Q0 \ B)) := by
    calc OMA.S_mo_273338.error Q0 + volume Q0
        = OMA.S_mo_273338.error Q0 + (volume (B ∩ Q0) + volume (Q0 \ B)) := by rw [hQ0_split]
      _ = (OMA.S_mo_273338.error Q0 + volume (B ∩ Q0)) + volume (Q0 \ B) := by ac_rfl
      _ = volume B + volume (Q0 \ B) + volume (Q0 \ B) := by rw [hadd]
      _ = volume B + (volume (Q0 \ B) + volume (Q0 \ B)) := by ac_rfl
  set V := R ^ n / (n.factorial : ℝ)
  have hV_nn : 0 ≤ V := by positivity
  have h2markov : volume (Q0 \ B) + volume (Q0 \ B) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * V) := by
    calc volume (Q0 \ B) + volume (Q0 \ B)
        ≤ ENNReal.ofReal ((1 / 8 : ℝ) * V) + ENNReal.ofReal ((1 / 8 : ℝ) * V) :=
            add_le_add hmarkov hmarkov
      _ = ENNReal.ofReal ((1 / 4 : ℝ) * V) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  have hV_split : volume Q0 = ENNReal.ofReal ((3 / 4 : ℝ) * V) + ENNReal.ofReal ((1 / 4 : ℝ) * V) := by
    rw [hvol_Q0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hineq : OMA.S_mo_273338.error Q0 + ENNReal.ofReal ((3 / 4 : ℝ) * V) + ENNReal.ofReal ((1 / 4 : ℝ) * V) ≤
      volume B + ENNReal.ofReal ((1 / 4 : ℝ) * V) := by
    calc OMA.S_mo_273338.error Q0 + ENNReal.ofReal ((3 / 4 : ℝ) * V) + ENNReal.ofReal ((1 / 4 : ℝ) * V)
        = OMA.S_mo_273338.error Q0 + volume Q0 := by rw [hV_split, add_assoc]
      _ = volume B + (volume (Q0 \ B) + volume (Q0 \ B)) := hsum
      _ ≤ volume B + ENNReal.ofReal ((1 / 4 : ℝ) * V) := add_le_add le_rfl h2markov
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hineq

/-- Disjoint-homothety confinement: any bounded convex set `P` containing a point of norm at least
`6 * (2 ^ n + 2)` has `volume (closedBall 0 1) ≤ error P`. -/
private lemma volume_ball_le_error_of_large_point {n : ℕ} {P : Set (E n)}
    (hconv : Convex ℝ P) (v : E n) (hvP : v ∈ P) (hv_norm : 6 * ((2 ^ n + 2 : ℕ) : ℝ) ≤ ‖v‖) :
    volume (Metric.closedBall (0 : E n) 1) ≤ OMA.S_mo_273338.error P := by
  let B : Set (E n) := Metric.closedBall 0 1
  have hP_meas : NullMeasurableSet P volume := hconv.nullMeasurableSet volume
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hv_pos : 0 < ‖v‖ := by
    have : (0 : ℝ) < 6 * ((2 ^ n + 2 : ℕ) : ℝ) := by positivity
    linarith
  let K : ℕ := 2 ^ n + 1
  let t : Fin K → ℝ := fun j => (3 * ((j.1 + 1 : ℕ) : ℝ)) / ‖v‖
  let img : Fin K → Set (E n) := fun j => AffineMap.homothety v (1 - t j) '' (B ∩ P)
  have ht_pos : ∀ j : Fin K, 0 < t j := fun j => by dsimp [t]; positivity
  have ht_le_half : ∀ j : Fin K, t j ≤ 1 / 2 := by
    intro j
    dsimp [t]
    rw [div_le_iff₀ hv_pos]
    have hj_le : (j.1 + 1 : ℕ) ≤ 2 ^ n + 1 := j.2
    have hj_r : ((j.1 + 1 : ℕ) : ℝ) ≤ ((2 ^ n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (le_trans hj_le (Nat.le_succ _))
    linarith
  have hsub : ∀ j : Fin K, img j ⊆ P \ B := by
    rintro j _ ⟨x, ⟨hxB, hxP⟩, rfl⟩
    have hx_le : ‖x‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB
    have haff : AffineMap.homothety v (1 - t j) x = (1 - t j) • x + t j • v := by
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module
    rw [haff]
    refine ⟨hconv hxP hvP (by linarith [ht_le_half j]) (le_of_lt (ht_pos j)) (by ring), ?_⟩
    simp only [B, Metric.mem_closedBall, dist_zero_right, not_le]
    have htri : ‖t j • v‖ - ‖(1 - t j) • x‖ ≤ ‖(1 - t j) • x + t j • v‖ := by
      have h1 := norm_add_le ((1 - t j) • x + t j • v) (-((1 - t j) • x))
      have hrew : (1 - t j) • x + t j • v + -((1 - t j) • x) = t j • v := by abel
      rw [hrew, norm_neg] at h1
      linarith
    have htv : ‖t j • v‖ = 3 * ((j.1 + 1 : ℕ) : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos j)]
      dsimp [t]
      exact div_mul_cancel₀ _ (ne_of_gt hv_pos)
    have htx : ‖(1 - t j) • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht_le_half j])]
      nlinarith [ht_pos j, ht_le_half j]
    have hj1 : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.1
    linarith
  have hdisj : Pairwise (fun j1 j2 : Fin K => Disjoint (img j1) (img j2)) := by
    intro j1 j2 hne
    wlog hlt : j1.1 < j2.1 generalizing j1 j2
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h.symm)))).symm
    rw [Set.disjoint_left]
    rintro _ ⟨x1, ⟨hx1B, _⟩, rfl⟩ ⟨x2, ⟨hx2B, _⟩, hEq⟩
    have hx1 : ‖x1‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx1B
    have hx2 : ‖x2‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx2B
    have haff : ∀ j x, AffineMap.homothety v (1 - t j) x = (1 - t j) • x + t j • v := fun j x => by
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
    rw [haff, haff] at hEq
    have hinner := congr_arg (fun z : E n => ⟪z, v⟫) hEq
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hinner
    have hi1 : |⟪x1, v⟫| ≤ ‖v‖ := by
      calc |⟪x1, v⟫| ≤ ‖x1‖ * ‖v‖ := abs_real_inner_le_norm x1 v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hx1 (le_of_lt hv_pos)
        _ = ‖v‖ := one_mul _
    have hi2 : |⟪x2, v⟫| ≤ ‖v‖ := by
      calc |⟪x2, v⟫| ≤ ‖x2‖ * ‖v‖ := abs_real_inner_le_norm x2 v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hx2 (le_of_lt hv_pos)
        _ = ‖v‖ := one_mul _
    have htdiff : 3 * ‖v‖ ≤ (t j2 - t j1) * ‖v‖ ^ 2 := by
      have hjdiff : (1 : ℝ) ≤ ((j2.1 + 1 : ℕ) : ℝ) - ((j1.1 + 1 : ℕ) : ℝ) := by
        have : j1.1 + 1 + 1 ≤ j2.1 + 1 := by omega
        have hcast : ((j1.1 + 1 : ℕ) : ℝ) + 1 ≤ ((j2.1 + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      dsimp [t]
      have hrew : (3 * ((j2.1 + 1 : ℕ) : ℝ) / ‖v‖ - 3 * ((j1.1 + 1 : ℕ) : ℝ) / ‖v‖) * ‖v‖ ^ 2 =
          3 * (((j2.1 + 1 : ℕ) : ℝ) - ((j1.1 + 1 : ℕ) : ℝ)) * ‖v‖ := by
        field_simp [ne_of_gt hv_pos]
      rw [hrew]
      nlinarith
    have hb1 : -(‖v‖) ≤ ⟪x1, v⟫ ∧ ⟪x1, v⟫ ≤ ‖v‖ := abs_le.mp hi1
    have hb2 : -(‖v‖) ≤ ⟪x2, v⟫ ∧ ⟪x2, v⟫ ≤ ‖v‖ := abs_le.mp hi2
    have h1t1 : 0 ≤ 1 - t j1 ∧ 1 - t j1 ≤ 1 := ⟨by linarith [ht_le_half j1], by linarith [ht_pos j1]⟩
    have h1t2 : 0 ≤ 1 - t j2 ∧ 1 - t j2 ≤ 1 := ⟨by linarith [ht_le_half j2], by linarith [ht_pos j2]⟩
    nlinarith
  have hmeas_img : ∀ j : Fin K, NullMeasurableSet (img j) volume := by
    intro j
    have hconv_inter : Convex ℝ (B ∩ P) := (convex_closedBall (0 : E n) 1).inter hconv
    have hconv_img : Convex ℝ (img j) := hconv_inter.affine_image (AffineMap.homothety v (1 - t j))
    exact hconv_img.nullMeasurableSet volume
  have hvol_img : ∀ j : Fin K, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (B ∩ P) ≤ volume (img j) := by
    intro j
    dsimp [img]
    rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin]
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg (pow_nonneg (by linarith [ht_le_half j]) n)]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [ht_le_half j]) n
  have hvol_out : volume (B ∩ P) ≤ volume (P \ B) := by
    have hunion_sub : (⋃ j ∈ (Finset.univ : Finset (Fin K)), img j) ⊆ P \ B := by
      simp only [Set.iUnion_subset_iff]
      intro j _; exact hsub j
    calc volume (B ∩ P)
        = ENNReal.ofReal (1 : ℝ) * volume (B ∩ P) := by simp
      _ ≤ ENNReal.ofReal ((K : ℝ) * (1 / 2 : ℝ) ^ n) * volume (B ∩ P) := by
            apply mul_le_mul_of_nonneg_right _ zero_le
            apply ENNReal.ofReal_le_ofReal
            dsimp [K]
            push_cast
            have h2n : (0 : ℝ) < 2 ^ n := by positivity
            rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div h2n]
            linarith
      _ = ∑ _j : Fin K, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (B ∩ P) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ j : Fin K, volume (img j) := Finset.sum_le_sum (fun j _ => hvol_img j)
      _ = volume (⋃ j ∈ (Finset.univ : Finset (Fin K)), img j) :=
            (measure_biUnion_finset₀ (s := (Finset.univ : Finset (Fin K))) (f := img)
              (fun j1 _ j2 _ h => (hdisj h).aedisjoint) (fun j _ => hmeas_img j)).symm
      _ ≤ volume (P \ B) := measure_mono hunion_sub
  have hadd := error_add_inter hP_meas
  have hBP_fin : volume (B ∩ P) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top)
  have hineq : volume B + volume (B ∩ P) ≤ OMA.S_mo_273338.error P + volume (B ∩ P) := by
    rw [hadd]
    exact add_le_add le_rfl hvol_out
  exact (ENNReal.add_le_add_iff_right hBP_fin).mp hineq

end ExtremePointsAndError

section MinimizerExistence

/-- Continuity of `v ↦ (error (convexHull ℝ (Set.range v))).toReal` on `(Fin (n + 1) → E n)`. -/
private lemma continuous_error_simplex (n : ℕ) :
    Continuous (fun v : Fin (n + 1) → E n =>
      (OMA.S_mo_273338.error (convexHull ℝ (Set.range v))).toReal) := by
  rw [continuous_iff_seqContinuous]
  intro u v huv
  let B : Set (E n) := Metric.closedBall 0 1
  let P : Set (E n) := convexHull ℝ (Set.range v)
  let Pk : ℕ → Set (E n) := fun k => convexHull ℝ (Set.range (u k))
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hP_comp : IsCompact P := (Set.finite_range v).isCompact_convexHull ℝ
  have hPk_comp : ∀ k, IsCompact (Pk k) := fun k => (Set.finite_range (u k)).isCompact_convexHull ℝ
  have hP_meas : MeasurableSet P := hP_comp.isClosed.measurableSet
  have hPk_meas : ∀ k, MeasurableSet (Pk k) := fun k => (hPk_comp k).isClosed.measurableSet
  -- Uniform radius bound for all `u k` and `v`.
  have hbd : ∃ R : ℝ, 1 ≤ R ∧ (∀ i, ‖v i‖ ≤ R) ∧ (∀ k i, ‖u k i‖ ≤ R) := by
    have hconv_all : ∀ i : Fin (n + 1), Tendsto (fun k => u k i) atTop (nhds (v i)) :=
      fun i => (continuous_apply i).continuousAt.tendsto.comp huv
    have hbd_each : ∀ i : Fin (n + 1), ∃ Ri : ℝ, ‖v i‖ ≤ Ri ∧ ∀ k, ‖u k i‖ ≤ Ri := by
      intro i
      have hnorm : Tendsto (fun k => ‖u k i‖) atTop (nhds ‖v i‖) :=
        continuous_norm.continuousAt.tendsto.comp (hconv_all i)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm 1 zero_lt_one
      refine ⟨‖v i‖ + 1 + ∑ k ∈ Finset.range N, ‖u k i‖, by
        have : 0 ≤ ∑ k ∈ Finset.range N, ‖u k i‖ := Finset.sum_nonneg (fun k _ => norm_nonneg _)
        linarith, ?_⟩
      intro k
      by_cases hk : k < N
      · have hle : ‖u k i‖ ≤ ∑ j ∈ Finset.range N, ‖u j i‖ :=
          Finset.single_le_sum (f := fun j => ‖u j i‖) (fun j _ => norm_nonneg _) (Finset.mem_range.mpr hk)
        linarith [norm_nonneg (v i)]
      · have hdist := hN k (not_lt.mp hk)
        rw [Real.dist_eq] at hdist
        have h1 : ‖u k i‖ ≤ ‖v i‖ + 1 := by linarith [(abs_lt.mp hdist).2]
        have h2 : 0 ≤ ∑ j ∈ Finset.range N, ‖u j i‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
        linarith
    choose Ri hRi_v hRi_u using hbd_each
    refine ⟨1 + ∑ i : Fin (n + 1), |Ri i|, ?_, ?_, ?_⟩
    · have : 0 ≤ ∑ i : Fin (n + 1), |Ri i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      linarith
    · intro i
      have hle : |Ri i| ≤ ∑ j : Fin (n + 1), |Ri j| :=
        Finset.single_le_sum (f := fun j => |Ri j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [hRi_v i, le_abs_self (Ri i)]
    · intro k i
      have hle : |Ri i| ≤ ∑ j : Fin (n + 1), |Ri j| :=
        Finset.single_le_sum (f := fun j => |Ri j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [hRi_u i k, le_abs_self (Ri i)]
  obtain ⟨R, hR1, hRv, hRu⟩ := hbd
  let BR : Set (E n) := Metric.closedBall 0 R
  have hPk_sub : ∀ k, B ∆ Pk k ⊆ BR := by
    intro k x hx
    have hPsub : Pk k ⊆ BR := by
      refine convexHull_min ?_ (convex_closedBall 0 R)
      rintro _ ⟨i, rfl⟩
      simpa [BR, Metric.mem_closedBall, dist_zero_right] using hRu k i
    have hBsub : B ⊆ BR := Metric.closedBall_subset_closedBall hR1
    rcases hx with ⟨hxB, _⟩ | ⟨hxP, _⟩
    · exact hBsub hxB
    · exact hPsub hxP
  -- Rewrite error.toReal as integral of indicator 1.
  have herr_int : ∀ S : Set (E n), MeasurableSet S →
      (OMA.S_mo_273338.error S).toReal = ∫ x : E n, (B ∆ S).indicator (fun _ => (1 : ℝ)) x := by
    intro S hS
    unfold OMA.S_mo_273338.error
    change (volume (B ∆ S)).toReal = ∫ x : E n, (B ∆ S).indicator (1 : E n → ℝ) x
    rw [integral_indicator_one (hB_meas.symmDiff hS)]
    rfl
  change Tendsto (fun k => (OMA.S_mo_273338.error (Pk k)).toReal) atTop
    (nhds (OMA.S_mo_273338.error P).toReal)
  rw [herr_int P hP_meas]
  simp_rw [fun k => herr_int (Pk k) (hPk_meas k)]
  -- Apply Dominated Convergence Theorem!
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (BR.indicator (fun _ => (1 : ℝ))) ?_ ?_ ?_ ?_
  · intro k
    exact (aestronglyMeasurable_const).indicator (hB_meas.symmDiff (hPk_meas k))
  · exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  · intro k
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ B ∆ Pk k
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hPk_sub k hx), abs_one]
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  · -- Pointwise convergence outside `frontier P` (which has volume 0!).
    have hnull : volume (frontier P) = 0 := (convex_convexHull ℝ (Set.range v)).addHaar_frontier volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx_not_fr
    -- Show `∀ᶠ k, (x ∈ Pk k ↔ x ∈ P)`, which gives eventual equality of indicators!
    have hev : ∀ᶠ k in atTop, x ∈ Pk k ↔ x ∈ P := by
      by_cases hxP : x ∈ P
      · -- Case 1: `x ∈ P` and `x ∉ frontier P`, so `x ∈ interior P`!
        have hx_int : x ∈ interior P := by
          have hcl : x ∈ closure P := subset_closure hxP
          by_contra hnot
          exact hx_not_fr ⟨hcl, hnot⟩
        -- Since `interior P` is nonempty, `affineSpan ℝ (Set.range v) = ⊤`.
        have hspan_top : affineSpan ℝ (Set.range v) = ⊤ := by
          have h1 : affineSpan ℝ P = ⊤ :=
            (convex_convexHull ℝ (Set.range v)).interior_nonempty_iff_affineSpan_eq_top.mp ⟨x, hx_int⟩
          rwa [affineSpan_convexHull] at h1
        -- Define the n × n edge matrix `A w` with columns `w (j.succ) - w 0`.
        let A : (Fin (n + 1) → E n) → Matrix (Fin n) (Fin n) ℝ :=
          fun w i j => (w j.succ - w 0).ofLp i
        have hmulVec_eq : ∀ (w : Fin (n + 1) → E n) (c : Fin n → ℝ),
            WithLp.toLp 2 ((A w).mulVec c) = ∑ j : Fin n, c j • (w j.succ - w 0) := by
          intro w c
          ext i
          simp only [Matrix.mulVec, dotProduct, A, WithLp.ofLp_sum, Finset.sum_apply,
            WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)
        have hAv_det : (A v).det ≠ 0 := by
          intro hdet0
          have hspan_vec : Submodule.span ℝ (Set.range (fun j : Fin n => v j.succ - v 0)) = ⊤ := by
            rw [eq_top_iff]
            have hdir_top : (affineSpan ℝ (Set.range v)).direction = ⊤ := by
              rw [hspan_top, AffineSubspace.direction_top]
            rw [← hdir_top, direction_affineSpan,
              vectorSpan_eq_span_vsub_set_right (s := Set.range v) (p := v 0) ℝ (Set.mem_range_self 0),
              Submodule.span_le]
            rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
            refine Fin.cases ?_ (fun k => Submodule.subset_span ⟨k, rfl⟩) j
            simp
          have hsurj : Function.Surjective (Matrix.toLin' (A v)) := by
            intro y
            have hy_mem : WithLp.toLp 2 y ∈ Submodule.span ℝ (Set.range (fun j : Fin n => v j.succ - v 0)) := by
              rw [hspan_vec]; trivial
            obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_mem
            refine ⟨fun j => c j, ?_⟩
            have hsum : ∑ j : Fin n, c j • (v j.succ - v 0) = WithLp.toLp 2 y := by
              rw [Finsupp.sum_fintype c (fun j a => a • (v j.succ - v 0)) (fun _ => zero_smul _ _)] at hc
              exact hc
            have h1 := hmulVec_eq v (fun j => c j)
            rw [hsum] at h1
            exact congr_arg WithLp.ofLp h1
          have hinj : Function.Injective (Matrix.toLin' (A v)) :=
            LinearMap.injective_iff_surjective.mpr hsurj
          let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
            LinearEquiv.ofBijective (Matrix.toLin' (A v)) ⟨hinj, hsurj⟩
          have hu : IsUnit (LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) :=
            LinearEquiv.isUnit_det' e
          have hdet_eq : LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = (A v).det :=
            LinearMap.det_toLin' (A v)
          rw [hdet_eq, hdet0] at hu
          exact not_isUnit_zero hu
        have hAv_inv_mul : (A v)⁻¹ * (A v) = 1 := Matrix.nonsing_inv_mul (A v) (isUnit_iff_ne_zero.mpr hAv_det)
        have hAv_mul_inv : (A v) * (A v)⁻¹ = 1 := Matrix.mul_nonsing_inv (A v) (isUnit_iff_ne_zero.mpr hAv_det)
        -- Every `y ∈ P` has barycentric coordinates `(A v)⁻¹.mulVec (y - v 0).ofLp` in the unit simplex.
        have hmem_P_coords : ∀ y ∈ P,
            let c := (A v)⁻¹.mulVec (y - v 0).ofLp
            (∀ j : Fin n, 0 ≤ c j) ∧ (∑ j : Fin n, c j) ≤ 1 := by
          intro y hyP
          obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hyP
          choose idx hidx using hz
          classical
          let c0 : Fin n → ℝ := fun j => ∑ r ∈ Finset.univ.filter (fun r : ι => idx r = j.succ), w r
          have hc0_nn : ∀ j : Fin n, 0 ≤ c0 j := fun j =>
            Finset.sum_nonneg (fun r _ => hw0 r)
          have hc0_sum : ∑ j : Fin n, c0 j ≤ 1 := by
            have htot : (∑ r ∈ Finset.univ.filter (fun r : ι => idx r = 0), w r) +
                ∑ j : Fin n, c0 j = ∑ r : ι, w r := by
              have hpart : ∑ i : Fin (n + 1), ∑ r ∈ Finset.univ.filter (fun r : ι => idx r = i), w r =
                  ∑ r : ι, w r :=
                Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) w
              rw [Fin.sum_univ_succ] at hpart
              exact hpart
            have h0_nn : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r : ι => idx r = 0), w r :=
              Finset.sum_nonneg (fun r _ => hw0 r)
            linarith
          have hAv_c0 : (A v).mulVec c0 = (y - v 0).ofLp := by
            have hvec : ∑ j : Fin n, c0 j • (v j.succ - v 0) = y - v 0 := by
              have h1 : y - v 0 = ∑ r : ι, w r • (v (idx r) - v 0) := by
                rw [← hsum]
                have h2 : ∑ r : ι, w r • z r - v 0 = ∑ r : ι, w r • v (idx r) - (∑ r : ι, w r) • v 0 := by
                  rw [hw1, one_smul]
                  congr 1
                  exact Finset.sum_congr rfl (fun r _ => by rw [hidx r])
                rw [h2, Finset.sum_smul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl (fun r _ => (smul_sub _ _ _).symm)
              rw [h1]
              have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset (Fin (n + 1))))
                (g := idx) (fun _ _ => Finset.mem_univ _) (fun r => w r • (v (idx r) - v 0))
              rw [← hfib, Fin.sum_univ_succ]
              have hzero : ∑ r ∈ Finset.univ.filter (fun r : ι => idx r = 0), w r • (v (idx r) - v 0) = 0 := by
                apply Finset.sum_eq_zero
                intro r hr
                rw [(Finset.mem_filter.mp hr).2, sub_self, smul_zero]
              rw [hzero, zero_add]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              dsimp [c0]
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl (fun r hr => ?_)
              rw [(Finset.mem_filter.mp hr).2]
            have := hmulVec_eq v c0
            rw [hvec] at this
            exact congr_arg WithLp.ofLp this
          have hc_eq : (A v)⁻¹.mulVec (y - v 0).ofLp = c0 := by
            rw [← hAv_c0, Matrix.mulVec_mulVec, hAv_inv_mul, Matrix.one_mulVec]
          dsimp only
          rw [hc_eq]
          exact ⟨hc0_nn, hc0_sum⟩
        -- Since `x ∈ interior P`, its barycentric coordinates `t` satisfy strict inequalities!
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
        let t : Fin n → ℝ := (A v)⁻¹.mulVec (x - v 0).ofLp
        have hAv_t : (A v).mulVec t = (x - v 0).ofLp := by
          dsimp [t]
          rw [Matrix.mulVec_mulVec, hAv_mul_inv, Matrix.one_mulVec]
        have ht_pos : ∀ j : Fin n, 0 < t j := by
          intro j
          let d : E n := v j.succ - v 0
          let ε : ℝ := δ / (2 * (‖d‖ + 1))
          have hε_pos : 0 < ε := by dsimp [ε]; positivity
          let y : E n := x - ε • d
          have hy_ball : y ∈ Metric.ball x δ := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : y - x = -(ε • d) := by dsimp [y]; abel
            rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
            dsimp [ε]
            have h1 : 0 < 2 * (‖d‖ + 1) := by positivity
            rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
            nlinarith [norm_nonneg d]
          have hy_coords := (hmem_P_coords y (hδ_sub hy_ball)).1 j
          have hAv_y : (A v).mulVec (t - ε • Pi.single (M := fun _ => ℝ) j (1 : ℝ)) = (y - v 0).ofLp := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAv_t]
            have hcol : (A v).mulVec (Pi.single (M := fun _ => ℝ) j (1 : ℝ)) = d.ofLp := by
              have h1 := hmulVec_eq v (Pi.single (M := fun _ => ℝ) j (1 : ℝ))
              have h2 : ∑ r : Fin n, (Pi.single (M := fun _ => ℝ) j (1 : ℝ) r) • (v r.succ - v 0) = d := by
                rw [Finset.sum_eq_single j]
                · simp [d]
                · intro r _ hrj; simp [Pi.single_eq_of_ne hrj]
                · intro hj; exact absurd (Finset.mem_univ j) hj
              rw [h2] at h1
              exact congr_arg WithLp.ofLp h1
            rw [hcol]
            ext i; dsimp [y]; simp [sub_eq_add_neg]; ring
          have hc_eq : (A v)⁻¹.mulVec (y - v 0).ofLp = t - ε • Pi.single (M := fun _ => ℝ) j (1 : ℝ) := by
            rw [← hAv_y, Matrix.mulVec_mulVec, hAv_inv_mul, Matrix.one_mulVec]
          rw [hc_eq] at hy_coords
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hy_coords
          linarith
        have ht_sum_lt : ∑ j : Fin n, t j < 1 := by
          by_cases hn0 : n = 0
          · subst hn0; simp
          · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
            let d : E n := ∑ j : Fin n, (v j.succ - v 0)
            let ε : ℝ := δ / (2 * (‖d‖ + 1))
            have hε_pos : 0 < ε := by dsimp [ε]; positivity
            let y : E n := x + ε • d
            have hy_ball : y ∈ Metric.ball x δ := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hsub : y - x = ε • d := by dsimp [y]; abel
              rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
              dsimp [ε]
              have h1 : 0 < 2 * (‖d‖ + 1) := by positivity
              rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
              nlinarith [norm_nonneg d]
            have hy_sum := (hmem_P_coords y (hδ_sub hy_ball)).2
            have hAv_y : (A v).mulVec (t + fun _ => ε) = (y - v 0).ofLp := by
              rw [Matrix.mulVec_add, hAv_t]
              have hones : (A v).mulVec (fun _ : Fin n => ε) = (ε • d).ofLp := by
                have h1 := hmulVec_eq v (fun _ => ε)
                rw [← Finset.smul_sum] at h1
                exact congr_arg WithLp.ofLp h1
              rw [hones, ← WithLp.ofLp_add]
              congr 1; dsimp [y]; abel
            have hc_eq : (A v)⁻¹.mulVec (y - v 0).ofLp = t + fun _ => ε := by
              rw [← hAv_y, Matrix.mulVec_mulVec, hAv_inv_mul, Matrix.one_mulVec]
            rw [hc_eq] at hy_sum
            simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul] at hy_sum
            nlinarith
        -- Continuity of `w ↦ (A w)⁻¹.mulVec (x - w 0).ofLp` at `v` via Cramer's rule!
        have hA_cont : Continuous A :=
          continuous_matrix (fun i j =>
            show Continuous (fun w : Fin (n + 1) → E n => (EuclideanSpace.proj i) (w j.succ - w 0)) from
              ((EuclideanSpace.proj i).continuous).comp ((continuous_apply j.succ).sub (continuous_apply 0)))
        have hA_tendsto : Tendsto (fun k => A (u k)) atTop (nhds (A v)) :=
          hA_cont.continuousAt.tendsto.comp huv
        have hdet_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) :=
          continuous_id.matrix_det
        have hadj_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.adjugate) :=
          continuous_id.matrix_adjugate
        have hdet_tendsto : Tendsto (fun k => (A (u k)).det) atTop (nhds (A v).det) :=
          hdet_cont.continuousAt.tendsto.comp hA_tendsto
        have hinv_tendsto : Tendsto (fun k => (A (u k))⁻¹) atTop (nhds (A v)⁻¹) := by
          have hinv_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ, M⁻¹ = (M.det)⁻¹ • M.adjugate := fun M => by
            rw [Matrix.inv_def, Ring.inverse_eq_inv']
          simp_rw [hinv_eq]
          exact (hdet_tendsto.inv₀ hAv_det).smul (hadj_cont.continuousAt.tendsto.comp hA_tendsto)
        let tk : ℕ → Fin n → ℝ := fun k => (A (u k))⁻¹.mulVec (x - u k 0).ofLp
        have htk_tendsto : Tendsto tk atTop (nhds t) := by
          rw [tendsto_pi_nhds]
          intro i
          dsimp [tk, t, Matrix.mulVec, dotProduct]
          refine tendsto_finsetSum Finset.univ (fun j _ => ?_)
          have h1 : Tendsto (fun k => (A (u k))⁻¹ i j) atTop (nhds ((A v)⁻¹ i j)) :=
            ((continuous_id.matrix_elem i j).continuousAt.tendsto).comp hinv_tendsto
          have h2 : Tendsto (fun k => (x - u k 0).ofLp j) atTop (nhds ((x - v 0).ofLp j)) :=
            ((EuclideanSpace.proj j).continuous.continuousAt.tendsto).comp
              (tendsto_const_nhds.sub ((continuous_apply 0).continuousAt.tendsto.comp huv))
          exact h1.mul h2
        have hev_det : ∀ᶠ k in atTop, (A (u k)).det ≠ 0 :=
          hdet_tendsto.eventually_ne hAv_det
        have hev_pos : ∀ᶠ k in atTop, ∀ j : Fin n, 0 < tk k j :=
          Filter.eventually_all.mpr (fun j =>
            ((continuous_apply j).continuousAt.tendsto.comp htk_tendsto).eventually (lt_mem_nhds (ht_pos j)))
        have hev_sum : ∀ᶠ k in atTop, ∑ j : Fin n, tk k j < 1 :=
          (tendsto_finsetSum Finset.univ (fun j _ =>
            (continuous_apply j).continuousAt.tendsto.comp htk_tendsto)).eventually (gt_mem_nhds ht_sum_lt)
        filter_upwards [hev_det, hev_pos, hev_sum] with k hk_det hk_pos hk_sum
        refine ⟨fun _ => hxP, fun _ => ?_⟩
        let wk : Fin (n + 1) → ℝ := Fin.cases (1 - ∑ j : Fin n, tk k j) (tk k)
        refine mem_convexHull_of_exists_fintype wk (u k) ?_ ?_ (fun i => ⟨i, rfl⟩) ?_
        · intro i
          refine Fin.cases (by dsimp [wk]; linarith) (fun j => le_of_lt (hk_pos j)) i
        · rw [Fin.sum_univ_succ]; dsimp [wk]; ring
        · rw [Fin.sum_univ_succ]
          dsimp [wk]
          have hmul : (A (u k)).mulVec (tk k) = (x - u k 0).ofLp := by
            dsimp [tk]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hk_det),
              Matrix.one_mulVec]
          have hvec : ∑ j : Fin n, tk k j • (u k j.succ - u k 0) = x - u k 0 := by
            rw [← hmulVec_eq (u k) (tk k), hmul]
          calc (1 - ∑ j : Fin n, tk k j) • u k 0 + ∑ j : Fin n, tk k j • u k j.succ
              = u k 0 + ∑ j : Fin n, tk k j • (u k j.succ - u k 0) := by
                  simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, sub_smul, one_smul]
                  abel
            _ = u k 0 + (x - u k 0) := by rw [hvec]
            _ = x := add_sub_cancel _ _
      · -- Case 2: `x ∉ P`. Since `P` is closed, `∃ r > 0, Disjoint (Metric.ball x r) P`.
        have hopen : IsOpen Pᶜ := hP_comp.isClosed.isOpen_compl
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x hxP
        have hclose : ∀ᶠ k in atTop, ∀ i : Fin (n + 1), dist (u k i) (v i) < r := by
          have heach : ∀ i : Fin (n + 1), ∀ᶠ k in atTop, dist (u k i) (v i) < r := fun i =>
            Metric.tendsto_nhds.mp ((continuous_apply i).continuousAt.tendsto.comp huv) r hr_pos
          exact Filter.eventually_all.mpr heach
        filter_upwards [hclose] with k hk
        refine ⟨fun hxPk => ?_, fun h => absurd h hxP⟩
        exfalso
        classical
        have hrange_k : Set.range (u k) = (Finset.image (u k) Finset.univ : Set (E n)) := by
          ext z; simp
        obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hxPk
        choose idx hidx using hz
        let y0 : E n := ∑ j : ι, w j • v (idx j)
        have hy0_P : y0 ∈ P :=
          mem_convexHull_of_exists_fintype w (fun j => v (idx j)) hw0 hw1 (fun j => ⟨idx j, rfl⟩) rfl
        have hdist : dist x y0 < r := by
          rw [← hsum, dist_eq_norm]
          dsimp [y0]
          rw [← Finset.sum_sub_distrib]
          have hrew : ∑ j : ι, (w j • z j - w j • v (idx j)) =
              ∑ j : ι, w j • (u k (idx j) - v (idx j)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← hidx j, smul_sub]
          rw [hrew]
          calc ‖∑ j : ι, w j • (u k (idx j) - v (idx j))‖
              ≤ ∑ j : ι, ‖w j • (u k (idx j) - v (idx j))‖ := norm_sum_le _ _
            _ = ∑ j : ι, w j * dist (u k (idx j)) (v (idx j)) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 j), dist_eq_norm]
            _ < ∑ j : ι, w j * r := by
                have hne : (Finset.univ : Finset ι).Nonempty := by
                  by_contra hempty
                  rw [Finset.not_nonempty_iff_eq_empty] at hempty
                  rw [hempty, Finset.sum_empty] at hw1
                  norm_num at hw1
                have hex_pos : ∃ j : ι, 0 < w j := by
                  by_contra hall
                  push Not at hall
                  have h0 : ∑ j : ι, w j ≤ 0 := Finset.sum_nonpos (fun j _ => hall j)
                  linarith
                obtain ⟨j0, hj0⟩ := hex_pos
                apply Finset.sum_lt_sum
                · intro j _
                  exact mul_le_mul_of_nonneg_left (le_of_lt (hk (idx j))) (hw0 j)
                · exact ⟨j0, Finset.mem_univ j0, mul_lt_mul_of_pos_left (hk (idx j0)) hj0⟩
            _ = r := by rw [← Finset.sum_mul, hw1, one_mul]
        have hy0_ball : y0 ∈ Metric.ball x r := by simpa [Metric.mem_ball, dist_comm] using hdist
        exact hr_sub hy0_ball hy0_P
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    have hiff : x ∈ B ∆ P ↔ x ∈ B ∆ Pk k := by
      simp only [Set.mem_symmDiff, hk]
    by_cases h : x ∈ B ∆ P
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]

/-- Existence of a globally optimal `(n + 1)`-vertex simplex `P* = convexHull ℝ (Set.range v*)`
with `AffineIndependent ℝ v*` and `error P* ≤ error Q0`. -/
private lemma exists_minimizer_simplex (m : ℕ) :
    let n := m + 1
    let Q0 := stdSimplexE n (Real.sqrt (n : ℝ) / 4)
    ∃ v : Fin (n + 1) → E n,
      AffineIndependent ℝ v ∧
      OMA.S_mo_273338.HasVertices (convexHull ℝ (Set.range v)) (n + 1) ∧
      OMA.S_mo_273338.error (convexHull ℝ (Set.range v)) ≤ OMA.S_mo_273338.error Q0 ∧
      ∀ Q : Set (E n), OMA.S_mo_273338.HasVertices Q (n + 1) →
        OMA.S_mo_273338.error (convexHull ℝ (Set.range v)) ≤ OMA.S_mo_273338.error Q := by
  intro n Q0
  let R : ℝ := Real.sqrt (n : ℝ) / 4
  have hn_pos : (0 : ℝ) < n := by positivity
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let B : Set (E n) := Metric.closedBall 0 1
  have hQ0_err_lt : OMA.S_mo_273338.error Q0 < volume B := by
    have hbd := test_simplex_error_bound m
    have hpos : 0 < ENNReal.ofReal ((3 / 4 : ℝ) * (R ^ n / (n.factorial : ℝ))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hB_ne : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
    have herr_ne : OMA.S_mo_273338.error Q0 ≠ ⊤ := by
      have h1 : OMA.S_mo_273338.error Q0 ≤ volume B := le_trans le_self_add hbd
      exact ne_top_of_le_ne_top hB_ne h1
    calc OMA.S_mo_273338.error Q0
        < OMA.S_mo_273338.error Q0 + ENNReal.ofReal ((3 / 4 : ℝ) * (R ^ n / (n.factorial : ℝ))) :=
          ENNReal.lt_add_right herr_ne (ne_of_gt hpos)
      _ ≤ volume B := hbd
  let M : ℝ := 6 * ((2 ^ n + 2 : ℕ) : ℝ)
  have hM_ge_R : R ≤ M := by
    dsimp [M, R]
    have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos m
      nlinarith [Real.sq_sqrt (le_of_lt hn_pos), Real.sqrt_nonneg (n : ℝ)]
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast le_of_lt this
    push_cast
    linarith
  let K0 : Set (Fin (n + 1) → E n) := Set.univ.pi (fun _ => Metric.closedBall (0 : E n) M)
  have hK0_comp : IsCompact K0 :=
    isCompact_univ_pi (fun _ => isCompact_closedBall (0 : E n) M)
  let v0 : Fin (n + 1) → E n := Fin.cases 0 (fun i => R • EuclideanSpace.single i 1)
  have hv0_mem : v0 ∈ K0 := by
    intro i _
    simp only [Metric.mem_closedBall, dist_zero_right]
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp [v0, M]; simp only [norm_zero]; positivity
    · dsimp [v0]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, PiLp.norm_single, norm_one, mul_one]
      exact hM_ge_R
  have hv0_eq : convexHull ℝ (Set.range v0) = Q0 := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [v0, Q0, stdSimplexE]; positivity
        · refine ⟨fun r => ?_, ?_⟩
          · by_cases hri : r = i
            · subst hri; simp [v0, le_of_lt hR_pos]
            · simp [v0, hri]
          · simp only [v0, Fin.cases_succ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single i]
            · simp [R]
            · intro r _ hri; simp [hri]
            · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro x hx y hy a b ha hb hab
        refine ⟨fun i => ?_, ?_⟩
        · simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
        · simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 : a * ∑ i : Fin n, x.ofLp i ≤ a * (Real.sqrt (n : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hx.2 ha
          have h2 : b * ∑ i : Fin n, y.ofLp i ≤ b * (Real.sqrt (n : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hy.2 hb
          calc a * ∑ i : Fin n, x.ofLp i + b * ∑ i : Fin n, y.ofLp i
              ≤ a * (Real.sqrt (n : ℝ) / 4) + b * (Real.sqrt (n : ℝ) / 4) := add_le_add h1 h2
            _ = (a + b) * (Real.sqrt (n : ℝ) / 4) := by ring
            _ = Real.sqrt (n : ℝ) / 4 := by rw [hab, one_mul]
    · intro x hx
      let w : Fin (n + 1) → ℝ := Fin.cases (1 - (∑ i : Fin n, x.ofLp i) / R) (fun i => x.ofLp i / R)
      refine mem_convexHull_of_exists_fintype w v0 ?_ ?_ (fun j => ⟨j, rfl⟩) ?_
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · dsimp [w]
          have : (∑ i : Fin n, x.ofLp i) / R ≤ 1 := (div_le_one hR_pos).mpr hx.2
          linarith
        · exact div_nonneg (hx.1 i) (le_of_lt hR_pos)
      · rw [Fin.sum_univ_succ]; dsimp [w]; rw [← Finset.sum_div]; ring
      · rw [Fin.sum_univ_succ]
        simp only [w, v0, Fin.cases_zero, Fin.cases_succ, smul_zero, zero_add]
        ext j
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp [div_mul_cancel₀ _ (ne_of_gt hR_pos)]
        · intro i _ hij; simp [hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
  obtain ⟨v, hv_K0, hv_min⟩ := hK0_comp.exists_isMinOn ⟨v0, hv0_mem⟩
    (continuous_error_simplex n).continuousOn
  have herr_fin : ∀ w : Fin (n + 1) → E n, OMA.S_mo_273338.error (convexHull ℝ (Set.range w)) ≠ ⊤ := by
    intro w
    have hcomp : IsCompact (convexHull ℝ (Set.range w)) := (Set.finite_range w).isCompact_convexHull ℝ
    have hlt : volume (B ∆ convexHull ℝ (Set.range w)) < ⊤ :=
      lt_of_le_of_lt (measure_mono symmDiff_subset_union)
        (lt_of_le_of_lt (measure_union_le _ _)
          (ENNReal.add_lt_top.mpr ⟨measure_closedBall_lt_top, hcomp.measure_lt_top⟩))
    exact hlt.ne
  have hv_le_Q0 : OMA.S_mo_273338.error (convexHull ℝ (Set.range v)) ≤ OMA.S_mo_273338.error Q0 := by
    have h1 : (OMA.S_mo_273338.error (convexHull ℝ (Set.range v))).toReal ≤
        (OMA.S_mo_273338.error (convexHull ℝ (Set.range v0))).toReal := hv_min hv0_mem
    rw [hv0_eq] at h1
    have hQ0_ne : OMA.S_mo_273338.error Q0 ≠ ⊤ := ne_of_lt (lt_trans hQ0_err_lt measure_closedBall_lt_top)
    exact (ENNReal.toReal_le_toReal (herr_fin v) hQ0_ne).mp h1
  -- Show `AffineIndependent ℝ v` (otherwise `convexHull ℝ (Set.range v)` has volume 0, so `error = vol B > error Q0`).
  have hv_aff : AffineIndependent ℝ v := by
    by_contra hnot
    have hspan_ne : affineSpan ℝ (Set.range v) ≠ ⊤ := by
      intro htop
      apply hnot
      -- `v : Fin (n + 1) → E n` with `affineSpan ℝ (Set.range v) = ⊤` MUST be affinely independent!
      have hspan_vec : Submodule.span ℝ (Set.range (fun j : Fin n => v j.succ - v 0)) = ⊤ := by
        rw [eq_top_iff]
        have hdir_top : (affineSpan ℝ (Set.range v)).direction = ⊤ := by
          rw [htop, AffineSubspace.direction_top]
        rw [← hdir_top, direction_affineSpan,
          vectorSpan_eq_span_vsub_set_right (s := Set.range v) (p := v 0) ℝ (Set.mem_range_self 0),
          Submodule.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        refine Fin.cases (by simp) (fun k => Submodule.subset_span ⟨k, rfl⟩) j
      have hli : LinearIndependent ℝ (fun j : Fin n => v j.succ - v 0) :=
        linearIndependent_of_top_le_span_of_card_eq_finrank
          (by rw [hspan_vec]) (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
      rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
      let e : Fin n ≃ {x : Fin (n + 1) // x ≠ 0} :=
        { toFun := fun j => ⟨j.succ, Fin.succ_ne_zero j⟩
          invFun := fun x => x.1.pred x.2
          left_inv := fun j => Fin.pred_succ j
          right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
      have hcomp : (fun x : {x : Fin (n + 1) // x ≠ 0} => v x.1 -ᵥ v 0) ∘ e =
          (fun j : Fin n => v j.succ - v 0) := by
        ext j; rfl
      rw [← hcomp] at hli
      exact (linearIndependent_equiv e).mp hli
    have hvol0 : volume (convexHull ℝ (Set.range v)) = 0 := by
      have hsub : convexHull ℝ (Set.range v) ⊆ (affineSpan ℝ (Set.range v) : Set (E n)) :=
        convexHull_subset_affineSpan (Set.range v)
      exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume _ hspan_ne)
    have herr_ge : volume B ≤ OMA.S_mo_273338.error (convexHull ℝ (Set.range v)) := by
      have hadd := error_add_inter ((convex_convexHull ℝ (Set.range v)).nullMeasurableSet volume)
      have hinter0 : volume (B ∩ convexHull ℝ (Set.range v)) = 0 :=
        measure_mono_null Set.inter_subset_right hvol0
      rw [hinter0, add_zero] at hadd
      rw [hadd]
      exact le_self_add
    exact not_lt_of_ge (herr_ge.trans hv_le_Q0) hQ0_err_lt
  refine ⟨v, hv_aff, hasVertices_of_affineIndependent v hv_aff, hv_le_Q0, ?_⟩
  intro Q hQ
  by_cases hQ_le : OMA.S_mo_273338.error Q ≤ OMA.S_mo_273338.error Q0
  · -- Confine Q inside `closedBall 0 M`, then parametrize its `n + 1` extreme points via Krein-Milman!
    rcases hQ with ⟨⟨s, rfl⟩, hcard⟩
    have hQ_conv : Convex ℝ (convexHull ℝ (s : Set (E n))) := convex_convexHull ℝ _
    have hQ_comp : IsCompact (convexHull ℝ (s : Set (E n))) := s.finite_toSet.isCompact_convexHull ℝ
    have hQ_sub_M : convexHull ℝ (s : Set (E n)) ⊆ Metric.closedBall (0 : E n) M := by
      intro x hx
      simp only [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have hge := volume_ball_le_error_of_large_point hQ_conv x hx (le_of_lt hgt)
      exact not_lt_of_ge (hge.trans hQ_le) hQ0_err_lt
    -- By Krein-Milman, `convexHull ℝ (Q.extremePoints ℝ) = Q`.
    have hext_fin : ((convexHull ℝ (s : Set (E n))).extremePoints ℝ).Finite :=
      s.finite_toSet.subset extremePoints_convexHull_subset
    have hKM : convexHull ℝ ((convexHull ℝ (s : Set (E n))).extremePoints ℝ) =
        convexHull ℝ (s : Set (E n)) := by
      have hcl := closure_convexHull_extremePoints hQ_comp hQ_conv
      have hcomp_ext : IsCompact (convexHull ℝ ((convexHull ℝ (s : Set (E n))).extremePoints ℝ)) :=
        hext_fin.isCompact_convexHull ℝ
      rwa [hcomp_ext.isClosed.closure_eq] at hcl
    have : Fintype ((convexHull ℝ (s : Set (E n))).extremePoints ℝ) := hext_fin.fintype
    have hft_card : Fintype.card ((convexHull ℝ (s : Set (E n))).extremePoints ℝ) = n + 1 := by
      rwa [Nat.card_eq_fintype_card] at hcard
    let e := (Fintype.equivFinOfCardEq hft_card).symm
    let w : Fin (n + 1) → E n := fun i => (e i).1
    have hw_range : Set.range w = (convexHull ℝ (s : Set (E n))).extremePoints ℝ := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [w]⟩
    have hw_K0 : w ∈ K0 := by
      intro i _
      exact hQ_sub_M (extremePoints_subset (e i).2)
    have h1 : (OMA.S_mo_273338.error (convexHull ℝ (Set.range v))).toReal ≤
        (OMA.S_mo_273338.error (convexHull ℝ (Set.range w))).toReal := hv_min hw_K0
    rw [hw_range, hKM] at h1
    have hQ_ne : OMA.S_mo_273338.error (convexHull ℝ (s : Set (E n))) ≠ ⊤ := by
      rw [← hKM, ← hw_range]; exact herr_fin w
    exact (ENNReal.toReal_le_toReal (herr_fin v) hQ_ne).mp h1
  · exact le_trans hv_le_Q0 (le_of_not_ge hQ_le)

end MinimizerExistence

section FacetBoundAndDisproof

/-- For a nondegenerate `(m + 1)`-simplex `P = convexHull ℝ (Set.range v)` (`v : Fin (m + 2) → E (m + 1)`)
and any facet `F` of `P` with `Metric.diam F ≤ C` (`0 ≤ C`), the volume of `B ∩ P` is at most
`2 * C ^ m / m!`. -/
private lemma facet_volume_inter_ball_le {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (v : Fin (m + 2) → E (m + 1)) (hv : AffineIndependent ℝ v)
    {F : Set (E (m + 1))} (hF : OMA.S_mo_273338.IsFacet (convexHull ℝ (Set.range v)) F)
    (hdiam : Metric.diam F ≤ C) :
    volume (Metric.closedBall (0 : E (m + 1)) 1 ∩ convexHull ℝ (Set.range v)) ≤
      ENNReal.ofReal (2 * C ^ m / (m.factorial : ℝ)) := by
  classical
  let P : Set (E (m + 1)) := convexHull ℝ (Set.range v)
  let B : Set (E (m + 1)) := Metric.closedBall 0 1
  rcases hF with ⟨l, c, hl_ne, hl_le, hF_eq, hF_ne, hF_dim⟩
  have hP_comp : IsCompact P := (Set.finite_range v).isCompact_convexHull ℝ
  have hF_bd : Bornology.IsBounded F :=
    hP_comp.isBounded.subset (by rw [hF_eq]; exact fun x hx => hx.1)
  -- Find the unique apex index `i0` with `l (v i0) < c` while `∀ i ≠ i0, l (v i) = c`.
  let I : Finset (Fin (m + 2)) := Finset.univ.filter (fun i => l (v i) = c)
  have hF_sub_I : F ⊆ convexHull ℝ (v '' (I : Set (Fin (m + 2)))) := by
    intro x hx
    rw [hF_eq] at hx
    rcases hx with ⟨hxP, hlx⟩
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hxP
    choose idx hidx using hz
    have hidx_I : ∀ r : ι, 0 < w r → idx r ∈ I := by
      intro r hr
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hne
      have hlt : l (v (idx r)) < c :=
        lt_of_le_of_ne (hl_le (v (idx r)) (subset_convexHull ℝ _ ⟨idx r, rfl⟩)) hne
      have hsum_lt : ∑ j : ι, w j * l (z j) < ∑ j : ι, w j * c := by
        apply Finset.sum_lt_sum
        · intro j _
          exact mul_le_mul_of_nonneg_left (hl_le (z j) (subset_convexHull ℝ _ (by rw [← hidx j]; exact ⟨idx j, rfl⟩))) (hw0 j)
        · refine ⟨r, Finset.mem_univ r, ?_⟩
          rw [← hidx r]
          exact mul_lt_mul_of_pos_left hlt hr
      have hl_sum : l x = ∑ j : ι, w j * l (z j) := by
        rw [← hsum, map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_smul, smul_eq_mul]
      have hc_sum : ∑ j : ι, w j * c = c := by rw [← Finset.sum_mul, hw1, one_mul]
      linarith
    let Spos : Finset ι := Finset.univ.filter (fun r => 0 < w r)
    have hSpos_sum : ∑ r ∈ Spos, w r = 1 := by
      rw [← hw1]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r _ hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      linarith [hw0 r]
    have hSpos_x : ∑ r ∈ Spos, w r • z r = x := by
      rw [← hsum]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r _ hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      have h0 : w r = 0 := le_antisymm hr (hw0 r)
      simp [h0]
    refine mem_convexHull_of_exists_fintype (fun r : Spos => w r.1) (fun r : Spos => z r.1)
      (fun r => hw0 r.1) ?_ ?_ ?_
    · rw [Finset.univ_eq_attach, Finset.sum_attach Spos w]; exact hSpos_sum
    · intro r
      rw [← hidx r.1]
      exact ⟨idx r.1, hidx_I r.1 (Finset.mem_filter.mp r.2).2, rfl⟩
    · rw [Finset.univ_eq_attach, Finset.sum_attach Spos (fun r => w r • z r)]; exact hSpos_x
  have hI_lt : I.card < m + 2 := by
    by_contra hge
    have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I (by
      rw [Fintype.card_fin]
      have hle : I.card ≤ (Finset.univ : Finset (Fin (m + 2))).card := Finset.card_le_univ I
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega)
    have hall_c : ∀ i : Fin (m + 2), l (v i) = c := fun i => by
      have hi : i ∈ I := by rw [hI_univ]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    -- `v` affinely spans `E (m + 1)` since `AffineIndependent ℝ v` and `card = finrank + 1`.
    have hspan_top : affineSpan ℝ (Set.range v) = ⊤ := by
      rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (E (m + 1)) (E (m + 1))
        (Set.range_nonempty v)]
      have hli : LinearIndependent ℝ (fun j : Fin (m + 1) => v j.succ - v 0) := by
        have h1 := affineIndependent_iff_linearIndependent_vsub ℝ v 0 |>.mp hv
        let e : Fin (m + 1) ≃ {x : Fin (m + 2) // x ≠ 0} :=
          { toFun := fun j => ⟨j.succ, Fin.succ_ne_zero j⟩
            invFun := fun x => x.1.pred x.2
            left_inv := fun j => Fin.pred_succ j
            right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
        have hcomp : (fun x : {x : Fin (m + 2) // x ≠ 0} => v x.1 -ᵥ v 0) ∘ e =
            (fun j : Fin (m + 1) => v j.succ - v 0) := by ext j; rfl
        rw [← hcomp]
        exact (linearIndependent_equiv e).mpr h1
      have hspan_sub : Submodule.span ℝ (Set.range (fun j : Fin (m + 1) => v j.succ - v 0)) ≤
          vectorSpan ℝ (Set.range v) := by
        rw [vectorSpan_eq_span_vsub_set_right (s := Set.range v) (p := v 0) ℝ (Set.mem_range_self 0),
          Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨v j.succ, ⟨j.succ, rfl⟩, rfl⟩
      have hspan_top' : Submodule.span ℝ (Set.range (fun j : Fin (m + 1) => v j.succ - v 0)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
      exact top_unique (hspan_top'.symm.le.trans hspan_sub)
    have hl_zero : l = 0 := by
      ext x
      have hx : x ∈ (affineSpan ℝ (Set.range v)).direction := by
        rw [hspan_top, AffineSubspace.direction_top]; trivial
      rw [direction_affineSpan,
        vectorSpan_eq_span_vsub_set_right (s := Set.range v) (p := v 0) ℝ (Set.mem_range_self 0)] at hx
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun a b _ hb => by simp [hb]) hx
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simp [vsub_eq_sub, hall_c i, hall_c 0]
    exact hl_ne hl_zero
  have hI_ge : m + 1 ≤ I.card := by
    by_contra hlt
    have hle : I.card ≤ m := by omega
    have hI_ne : I.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.coe_empty, Set.image_empty, convexHull_empty] at hF_sub_I
      rcases hF_ne with ⟨x, hx⟩
      exact hF_sub_I hx
    obtain ⟨j0, hj0⟩ := hI_ne
    have hdir_le : (affineSpan ℝ F).direction ≤ (affineSpan ℝ (v '' (I : Set (Fin (m + 2))))).direction := by
      apply AffineSubspace.direction_le
      calc affineSpan ℝ F ≤ affineSpan ℝ (convexHull ℝ (v '' (I : Set (Fin (m + 2))))) :=
            affineSpan_mono ℝ hF_sub_I
        _ = affineSpan ℝ (v '' (I : Set (Fin (m + 2)))) := affineSpan_convexHull _
    have hdir_span : (affineSpan ℝ (v '' (I : Set (Fin (m + 2))))).direction ≤
        Submodule.span ℝ ((fun i => v i - v j0) '' ((I.erase j0 : Finset (Fin (m + 2))) : Set (Fin (m + 2)))) := by
      rw [direction_affineSpan,
        vectorSpan_eq_span_vsub_set_right (s := v '' (I : Set (Fin (m + 2)))) (p := v j0) ℝ ⟨j0, hj0, rfl⟩,
        Submodule.span_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      by_cases hij : i = j0
      · subst hij; simp
      · exact Submodule.subset_span ⟨i, Finset.mem_erase.mpr ⟨hij, hi⟩, rfl⟩
    have hrank_le : Module.finrank ℝ (affineSpan ℝ F).direction ≤ (I.erase j0).card := by
      calc Module.finrank ℝ (affineSpan ℝ F).direction
          ≤ Module.finrank ℝ (Submodule.span ℝ ((fun i => v i - v j0) '' ((I.erase j0 : Finset (Fin (m + 2))) : Set (Fin (m + 2))))) :=
            Submodule.finrank_mono (hdir_le.trans hdir_span)
        _ ≤ ((I.erase j0).image (fun i => v i - v j0)).card := by
            rw [← Finset.coe_image]
            convert finrank_span_le_card (R := ℝ) (s := ((I.erase j0).image (fun i => v i - v j0) : Set (E (m + 1))))
            simp [Finset.sdiff_singleton_eq_erase]
        _ ≤ (I.erase j0).card := Finset.card_image_le
    have herase : (I.erase j0).card = I.card - 1 := Finset.card_erase_of_mem hj0
    have hI_pos : 0 < I.card := Finset.card_pos.mpr ⟨j0, hj0⟩
    have hFm : Module.finrank ℝ (affineSpan ℝ F).direction = m := by simpa using hF_dim
    omega
  have hI_card : I.card = m + 1 := by omega
  have hcompl_card : (Finset.univ \ I).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI_card]
    omega
  obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hi0_not_I : i0 ∉ I := by
    have : i0 ∈ Finset.univ \ I := by rw [hi0_eq]; exact Finset.mem_singleton_self i0
    exact (Finset.mem_sdiff.mp this).2
  have hi0_lt : l (v i0) < c :=
    lt_of_le_of_ne (hl_le (v i0) (subset_convexHull ℝ _ ⟨i0, rfl⟩))
      (fun heq => hi0_not_I (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, heq⟩))
  have hother_eq : ∀ i : Fin (m + 2), i ≠ i0 → l (v i) = c := by
    intro i hi
    by_contra hne
    have hmem : i ∈ Finset.univ \ I :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => hne (Finset.mem_filter.mp h).2⟩
    rw [hi0_eq, Finset.mem_singleton] at hmem
    exact hi hmem
  -- Reindex facet vertices via `i0.succAbove : Fin (m + 1) → Fin (m + 2)`.
  let u0 : E (m + 1) := v (i0.succAbove 0)
  let u : Fin m → E (m + 1) := fun j => v (i0.succAbove j.succ)
  let uApex : E (m + 1) := v i0
  have hu0_F : u0 ∈ F := by
    rw [hF_eq]
    exact ⟨subset_convexHull ℝ _ ⟨i0.succAbove 0, rfl⟩, hother_eq _ (i0.succAbove_ne 0)⟩
  have hu_F : ∀ j : Fin m, u j ∈ F := fun j => by
    rw [hF_eq]
    exact ⟨subset_convexHull ℝ _ ⟨i0.succAbove j.succ, rfl⟩, hother_eq _ (i0.succAbove_ne j.succ)⟩
  have hu_norm : ∀ j : Fin m, ‖u j - u0‖ ≤ C := fun j => by
    calc ‖u j - u0‖ = dist (u j) u0 := (dist_eq_norm _ _).symm
      _ ≤ Metric.diam F := Metric.dist_le_diam_of_mem hF_bd (hu_F j) hu0_F
      _ ≤ C := hdiam
  -- Represent `l` via explicit Riesz vector `ν'`, normalize to unit vector `ν`, apply Householder `H : ν ↦ e0`.
  let ν' : E (m + 1) := WithLp.toLp 2 (fun i : Fin (m + 1) => l (EuclideanSpace.single i (1 : ℝ)))
  have hν'_apply : ∀ x : E (m + 1), ⟪ν', x⟫ = l x := by
    intro x
    have hx : x = ∑ i : Fin (m + 1), x.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    conv_rhs => rw [hx]
    rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, ν', map_smul, smul_eq_mul]
  have hν'_ne : ν' ≠ 0 := by
    intro h0
    apply hl_ne
    ext x
    rw [← hν'_apply x, h0, inner_zero_left]
    rfl
  have hν'_pos : 0 < ‖ν'‖ := norm_pos_iff.mpr hν'_ne
  let ν : E (m + 1) := ‖ν'‖⁻¹ • ν'
  have hν_unit : ‖ν‖ = 1 := by
    dsimp [ν]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν'_pos),
      inv_mul_cancel₀ (ne_of_gt hν'_pos)]
  let e0 : E (m + 1) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he0_unit : ‖e0‖ = 1 := by simp [e0]
  let H : E (m + 1) →ₗ[ℝ] E (m + 1) := householder ν e0
  have hH_coord0 : ∀ x : E (m + 1), (H x).ofLp 0 = ‖ν'‖⁻¹ * l x := by
    intro x
    have h1 : (H x).ofLp 0 = ⟪e0, H x⟫ := by
      dsimp [e0]
      rw [EuclideanSpace.inner_single_left]
      simp
    have hHe0 : H e0 = ν := by
      have := congr_arg H (householder_apply_self hν_unit he0_unit)
      rw [householder_involutive] at this
      exact this.symm
    rw [h1, ← householder_inner ν e0 e0 (H x), hHe0, householder_involutive]
    dsimp [ν]
    rw [inner_smul_left, RCLike.conj_to_real, hν'_apply x]
  let w : Fin m → E (m + 1) := fun j => H (u j - u0)
  let wApex : E (m + 1) := H (uApex - u0)
  have hw_coord0 : ∀ j : Fin m, (w j).ofLp 0 = 0 := by
    intro j
    dsimp [w]
    rw [hH_coord0, map_sub, hother_eq _ (i0.succAbove_ne j.succ), hother_eq _ (i0.succAbove_ne 0),
      sub_self, mul_zero]
  have hw_norm : ∀ j : Fin m, ‖w j‖ ≤ C := fun j => by
    dsimp [w]; rw [householder_norm]; exact hu_norm j
  let h : ℝ := ‖ν'‖⁻¹ * (c - l uApex)
  have hh_pos : 0 < h := mul_pos (inv_pos.mpr hν'_pos) (sub_pos.mpr hi0_lt)
  have hwApex_coord0 : wApex.ofLp 0 = -h := by
    dsimp [wApex, h]
    rw [hH_coord0, map_sub, hother_eq _ (i0.succAbove_ne 0)]
    ring
  -- Linear map `L : E (m + 1) →ₗ[ℝ] E (m + 1)` with `L e0 = (-1 / h) • wApex`, `L e_{j.succ} = w j`.
  let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  have hb_apply : ∀ k : Fin (m + 1), b k = EuclideanSpace.single k (1 : ℝ) := fun k => by
    simp [b]
  let L : E (m + 1) →ₗ[ℝ] E (m + 1) :=
    b.constr ℝ (Fin.cases ((-1 / h) • wApex) w)
  have hL_apply : ∀ z : E (m + 1), L z = (z.ofLp 0 * (-1 / h)) • wApex + ∑ j : Fin m, z.ofLp j.succ • w j := by
    intro z
    have hz : z = ∑ k : Fin (m + 1), z.ofLp k • b k := by
      ext i
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hb_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    conv_lhs => rw [hz]
    rw [map_sum]
    dsimp only [L]
    simp_rw [map_smul, b.constr_basis]
    rw [Fin.sum_univ_succ]
    simp [smul_smul]
  have hL_coord0 : ∀ z : E (m + 1), (L z).ofLp 0 = z.ofLp 0 := by
    intro z
    rw [hL_apply]
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
      WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, hwApex_coord0, hw_coord0,
      mul_zero, Finset.sum_const_zero, add_zero]
    field_simp [ne_of_gt hh_pos]
  -- Determinant bound `|LinearMap.det L| ≤ C ^ m` via row-0 expansion + Hadamard!
  have hL_det : |LinearMap.det L| ≤ C ^ m := by
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := LinearMap.toMatrix b b L
    rw [← LinearMap.det_toMatrix b L]
    change |A.det| ≤ C ^ m
    have hA_col : ∀ k : Fin (m + 1), ∀ i : Fin (m + 1), A i k = (L (b k)).ofLp i := by
      intro k i
      have := LinearMap.toMatrix_apply b b L i k
      simpa [A, b] using this
    have hrow0 : ∀ k : Fin (m + 1), A 0 k = if k = 0 then 1 else 0 := by
      intro k
      rw [hA_col k 0, hL_coord0, hb_apply]
      by_cases hk : k = 0 <;> simp [hk, eq_comm]
    let subA : Matrix (Fin m) (Fin m) ℝ := A.submatrix Fin.succ Fin.succ
    have hdet_eq : A.det = subA.det := by
      rw [Matrix.det_succ_row_zero A, Fin.sum_univ_succ]
      have h0 : (-1 : ℝ) ^ (0 : ℕ) * A 0 0 * (A.submatrix Fin.succ (0 : Fin (m + 1)).succAbove).det = subA.det := by
        rw [hrow0 0, if_pos rfl, pow_zero, one_mul, one_mul]
        congr 1
      have hrest : ∑ j : Fin m, (-1 : ℝ) ^ (j.succ : ℕ) * A 0 j.succ *
          (A.submatrix Fin.succ j.succ.succAbove).det = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hrow0 j.succ, if_neg (Fin.succ_ne_zero j)]
        simp
      rw [Fin.val_zero]
      linarith
    rw [hdet_eq]
    calc |subA.det|
        ≤ ∏ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin m => subA i j)‖ := abs_det_le_prod_col_norm subA
      _ ≤ ∏ _j : Fin m, C := by
          refine Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => ?_)
          have hcol_norm : ‖WithLp.toLp 2 (fun i : Fin m => subA i j)‖ = ‖w j‖ := by
            have hsq : ‖WithLp.toLp 2 (fun i : Fin m => subA i j)‖ ^ 2 = ‖w j‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              simp only [Real.norm_eq_abs, sq_abs]
              rw [Fin.sum_univ_succ, hw_coord0 j, zero_pow two_ne_zero, zero_add]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              dsimp [subA]
              rw [hA_col j.succ i.succ]
              dsimp [L]
              rw [b.constr_basis]
              simp
            nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin m => subA i j)), norm_nonneg (w j)]
          rw [hcol_norm]
          exact hw_norm j
      _ = C ^ m := by simp
  -- Box containment: `H '' ((· - u0) '' (B ∩ P)) ⊆ L '' S_box`.
  let a0 : ℝ := (H (-u0)).ofLp 0
  let S_box : Set (E (m + 1)) :=
    {z | z.ofLp 0 ∈ Set.Icc (a0 - 1) (a0 + 1) ∧ (fun j : Fin m => z.ofLp j.succ) ∈ stdSimplexPi m 1}
  have hsub_box : H '' ((fun x : E (m + 1) => x - u0) '' (B ∩ P)) ⊆ L '' S_box := by
    rintro _ ⟨_, ⟨x, ⟨hxB, hxP⟩, rfl⟩, rfl⟩
    obtain ⟨ι, _, wt, pt, hwt0, hwt1, hpt, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hxP
    choose idx hidx using hpt
    -- Collect total barycentric weights on `i0` and `i0.succAbove j.succ`.
    let tApex : ℝ := ∑ r ∈ Finset.univ.filter (fun r : ι => idx r = i0), wt r
    let tJ : Fin m → ℝ := fun j => ∑ r ∈ Finset.univ.filter (fun r : ι => idx r = i0.succAbove j.succ), wt r
    let t0 : ℝ := ∑ r ∈ Finset.univ.filter (fun r : ι => idx r = i0.succAbove 0), wt r
    have htJ_nn : ∀ j : Fin m, 0 ≤ tJ j := fun j => Finset.sum_nonneg (fun r _ => hwt0 r)
    have htApex_nn : 0 ≤ tApex := Finset.sum_nonneg (fun r _ => hwt0 r)
    have ht0_nn : 0 ≤ t0 := Finset.sum_nonneg (fun r _ => hwt0 r)
    have ht_sum1 : tApex + t0 + ∑ j : Fin m, tJ j = 1 := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin (m + 2)))) (g := idx) (fun _ _ => Finset.mem_univ _) wt
      rw [hwt1] at hfib
      rw [← hfib, Fin.sum_univ_succAbove _ i0, Fin.sum_univ_succ]
      dsimp [tApex, t0, tJ]
      ring
    have hx_sub_u0 : x - u0 = tApex • (uApex - u0) + ∑ j : Fin m, tJ j • (u j - u0) := by
      have h1 : x - u0 = ∑ r : ι, wt r • (v (idx r) - u0) := by
        rw [← hsum]
        have h2 : ∑ r : ι, wt r • pt r - u0 = ∑ r : ι, wt r • v (idx r) - (∑ r : ι, wt r) • u0 := by
          rw [hwt1, one_smul]
          congr 1
          exact Finset.sum_congr rfl (fun r _ => by rw [hidx r])
        rw [h2, Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun r _ => (smul_sub _ _ _).symm)
      rw [h1]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin (m + 2)))) (g := idx)
        (fun _ _ => Finset.mem_univ _) (fun r => wt r • (v (idx r) - u0))
      rw [← hfib, Fin.sum_univ_succAbove _ i0, Fin.sum_univ_succ]
      have hzero : ∑ r ∈ Finset.univ.filter (fun r : ι => idx r = i0.succAbove 0), wt r • (v (idx r) - u0) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        rw [(Finset.mem_filter.mp hr).2]
        simp [u0]
      have hap : ∑ r ∈ Finset.univ.filter (fun r : ι => idx r = i0), wt r • (v (idx r) - u0) =
          tApex • (uApex - u0) := by
        dsimp [tApex, uApex]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl (fun r hr => ?_)
        rw [(Finset.mem_filter.mp hr).2]
      have hrest : ∑ j : Fin m, ∑ r ∈ Finset.univ.filter (fun r : ι => idx r = i0.succAbove j.succ),
          wt r • (v (idx r) - u0) = ∑ j : Fin m, tJ j • (u j - u0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp [tJ, u]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl (fun r hr => ?_)
        rw [(Finset.mem_filter.mp hr).2]
      rw [hap, hzero, zero_add, hrest]
    let z : E (m + 1) := WithLp.toLp 2 (Fin.cons (-h * tApex) tJ)
    have hLz : L z = H (x - u0) := by
      rw [hL_apply, hx_sub_u0, map_add, map_smul, map_sum]
      simp_rw [map_smul]
      have hz0 : z.ofLp 0 * (-1 / h) = tApex := by
        simp only [z, Fin.cons_zero]
        field_simp [ne_of_gt hh_pos]
      rw [hz0]
      rfl
    refine ⟨z, ?_, hLz⟩
    refine ⟨?_, ⟨fun j => by simpa [z] using htJ_nn j, by simpa [z] using (by linarith : ∑ j : Fin m, tJ j ≤ 1)⟩⟩
    have hz0_eq : z.ofLp 0 = (H x).ofLp 0 + a0 := by
      rw [← hL_coord0 z, hLz, sub_eq_add_neg, map_add]
      rfl
    have hHx_le : |(H x).ofLp 0| ≤ 1 := by
      have hx_norm : ‖x‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB
      calc |(H x).ofLp 0| ≤ ‖H x‖ := by
            have := PiLp.norm_apply_le (H x) 0
            simpa [Real.norm_eq_abs] using this
        _ = ‖x‖ := householder_norm ν e0 x
        _ ≤ 1 := hx_norm
    rw [hz0_eq]
    have hab := abs_le.mp hHx_le
    exact ⟨by linarith, by linarith⟩
  -- Compute `volume S_box = ENNReal.ofReal (2 / m!)`.
  have hvol_box : volume S_box = ENNReal.ofReal (2 / (m.factorial : ℝ)) := by
    let S_pi : Set (Fin (m + 1) → ℝ) :=
      {z | z 0 ∈ Set.Icc (a0 - 1) (a0 + 1) ∧ (fun j : Fin m => z j.succ) ∈ stdSimplexPi m 1}
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hpre1 : S_box = (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm ⁻¹' S_pi := rfl
    have hpre2 : S_pi = e ⁻¹' (Set.Icc (a0 - 1) (a0 + 1) ×ˢ stdSimplexPi m 1) := by
      ext z
      have h1 : (e z).1 = z 0 := rfl
      have h2 : (e z).2 = fun j : Fin m => z j.succ := rfl
      simp only [S_pi, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, h1, h2]
    have hprod_meas : MeasurableSet (Set.Icc (a0 - 1) (a0 + 1) ×ˢ stdSimplexPi m 1) :=
      measurableSet_Icc.prod (measurableSet_stdSimplexPi m 1)
    rw [hpre1, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).measure_preimage
      (by rw [hpre2]; exact (e.measurable hprod_meas).nullMeasurableSet)]
    rw [hpre2, (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).measure_preimage
      hprod_meas.nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, volume_stdSimplexPi m,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  calc volume (B ∩ P)
      = volume ((fun x : E (m + 1) => x + (-u0)) '' (B ∩ P)) := by
          rw [Set.image_add_right, measure_preimage_add_right]
    _ = volume ((fun x : E (m + 1) => x - u0) '' (B ∩ P)) := by
          simp_rw [sub_eq_add_neg]
    _ = volume (H '' ((fun x : E (m + 1) => x - u0) '' (B ∩ P))) :=
          (volume_image_householder ν e0 _).symm
    _ ≤ volume (L '' S_box) := measure_mono hsub_box
    _ = ENNReal.ofReal |LinearMap.det L| * volume S_box := Measure.addHaar_image_linearMap volume L S_box
    _ ≤ ENNReal.ofReal (C ^ m) * ENNReal.ofReal (2 / (m.factorial : ℝ)) := by
          rw [hvol_box]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hL_det) zero_le
    _ = ENNReal.ofReal (2 * C ^ m / (m.factorial : ℝ)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hC m)]
          congr 1; ring

/-- Elementary exponential growth bound `8 * n < 3 * 2 ^ n` for all `n ≥ 5`. -/
private lemma eight_mul_lt_three_mul_two_pow : ∀ n : ℕ, 5 ≤ n → 8 * n < 3 * 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by norm_num
  | n + 1, h => by
      by_cases hn5 : 5 ≤ n
      · have ih := eight_mul_lt_three_mul_two_pow n hn5
        rw [pow_succ]
        omega
      · have : n = 4 := by omega
        subst this
        norm_num

/-- Complete disproof of MathOverflow 273338. -/
private theorem disproof_main :
    ¬ (∃ C : ℝ, 0 < C ∧
      ∀ (n N : ℕ), 2 ≤ n → n + 1 ≤ N →
        ∀ P : Set (E n), OMA.S_mo_273338.HasVertices P N →
          (∀ Q : Set (E n), OMA.S_mo_273338.HasVertices Q N →
            OMA.S_mo_273338.error P ≤ OMA.S_mo_273338.error Q) →
          ∃ F : Set (E n), OMA.S_mo_273338.IsFacet P F ∧
            Metric.diam F ≤ C * (N : ℝ) ^ (-(1 : ℝ) / ((n : ℝ) - 1))) := by
  rintro ⟨C, hC_pos, hmain⟩
  let K : ℕ := Nat.ceil (8 * C + 8)
  have hK_ge8 : 8 ≤ K := by
    have h1 : (8 : ℝ) ≤ 8 * C + 8 := by linarith
    have h2 : (8 : ℝ) ≤ (K : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  let n : ℕ := K ^ 2
  have hn_ge64 : 64 ≤ n := by
    dsimp [n]
    nlinarith
  let m : ℕ := n - 1
  have hnm : n = m + 1 := by omega
  obtain ⟨v, hv_aff, hv_vert, hv_le_Q0, hv_opt⟩ := exists_minimizer_simplex m
  let P : Set (E (m + 1)) := convexHull ℝ (Set.range v)
  obtain ⟨F, hF_facet, hF_diam⟩ := hmain (m + 1) (m + 2) (by omega) le_rfl P hv_vert hv_opt
  -- Note `(m + 2 : ℝ)^(-1 / m) ≤ 1`, so `Metric.diam F ≤ C`.
  have hdiam_le_C : Metric.diam F ≤ C := by
    have hpow_le1 : ((m + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast (show 1 ≤ m + 2 by omega)
      · have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - 1 := by
          push_cast; have : 1 ≤ m := by omega
          have : (1 : ℝ) ≤ m := by exact_mod_cast this
          linarith
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hm_pos)
    calc Metric.diam F ≤ C * ((m + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) := hF_diam
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpow_le1 (le_of_lt hC_pos)
      _ = C := mul_one C
  -- Upper bound on `volume (B ∩ P)` from the facet diameter bound.
  have hPB_ub : volume (Metric.closedBall (0 : E (m + 1)) 1 ∩ P) ≤
      ENNReal.ofReal (2 * C ^ m / (m.factorial : ℝ)) :=
    facet_volume_inter_ball_le (le_of_lt hC_pos) v hv_aff hF_facet hdiam_le_C
  -- Lower bound on `volume (B ∩ P)` from `error P ≤ error Q0`.
  let R : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ) / 4
  have hQ0_bd := test_simplex_error_bound m
  have hP_add := error_add_inter ((convex_convexHull ℝ (Set.range v)).nullMeasurableSet volume)
  have hB_fin : volume (Metric.closedBall (0 : E (m + 1)) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have herr_P_fin : OMA.S_mo_273338.error P ≠ ⊤ := by
    have : OMA.S_mo_273338.error P ≤ volume (Metric.closedBall (0 : E (m + 1)) 1) :=
      le_trans hv_le_Q0 (le_trans le_self_add hQ0_bd)
    exact ne_top_of_le_ne_top hB_fin this
  have hPB_lb : ENNReal.ofReal ((3 / 4 : ℝ) * (R ^ (m + 1) / ((m + 1).factorial : ℝ))) ≤
      volume (Metric.closedBall (0 : E (m + 1)) 1 ∩ P) := by
    have h1 : OMA.S_mo_273338.error P + ENNReal.ofReal ((3 / 4 : ℝ) * (R ^ (m + 1) / ((m + 1).factorial : ℝ))) ≤
        OMA.S_mo_273338.error P + volume (Metric.closedBall (0 : E (m + 1)) 1 ∩ P) := by
      calc OMA.S_mo_273338.error P + ENNReal.ofReal ((3 / 4 : ℝ) * (R ^ (m + 1) / ((m + 1).factorial : ℝ)))
          ≤ OMA.S_mo_273338.error (stdSimplexE (m + 1) R) +
              ENNReal.ofReal ((3 / 4 : ℝ) * (R ^ (m + 1) / ((m + 1).factorial : ℝ))) :=
            add_le_add hv_le_Q0 le_rfl
        _ ≤ volume (Metric.closedBall (0 : E (m + 1)) 1) := hQ0_bd
        _ ≤ volume (Metric.closedBall (0 : E (m + 1)) 1) +
              volume (P \ Metric.closedBall (0 : E (m + 1)) 1) := le_self_add
        _ = OMA.S_mo_273338.error P + volume (Metric.closedBall (0 : E (m + 1)) 1 ∩ P) := hP_add.symm
    exact (ENNReal.add_le_add_iff_left herr_P_fin).mp h1
  -- Combine lower and upper bounds to reach arithmetic contradiction!
  have hineq_enn : ENNReal.ofReal ((3 / 4 : ℝ) * (R ^ (m + 1) / ((m + 1).factorial : ℝ))) ≤
      ENNReal.ofReal (2 * C ^ m / (m.factorial : ℝ)) :=
    hPB_lb.trans hPB_ub
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hineq : (3 / 4 : ℝ) * (R ^ (m + 1) / ((m + 1).factorial : ℝ)) ≤ 2 * C ^ m / (m.factorial : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hineq_enn
  -- Multiply by `4 * (m + 1)!`: `3 * R ^ (m + 1) ≤ 8 * (m + 1) * C ^ m`.
  have hmul : 3 * R ^ (m + 1) ≤ 8 * ((m + 1 : ℕ) : ℝ) * C ^ m := by
    have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hm_fac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [hfac] at hineq
    have hstep := mul_le_mul_of_nonneg_right hineq (show (0 : ℝ) ≤ 4 * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) by positivity)
    have hlhs : (3 / 4 : ℝ) * (R ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) *
        (4 * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) = 3 * R ^ (m + 1) := by
      field_simp [ne_of_gt hm1_pos, ne_of_gt hm_fac_pos]
    have hrhs : 2 * C ^ m / (m.factorial : ℝ) * (4 * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) =
        8 * ((m + 1 : ℕ) : ℝ) * C ^ m := by
      field_simp [ne_of_gt hm_fac_pos]
      ring
    linarith
  -- Show `2 * (C + 1) ≤ R`, hence `3 * R^(m+1) ≥ 3 * 2^(m+1) * C^m > 8 * (m+1) * C^m`.
  have hR_ge : 2 * (C + 1) ≤ R := by
    dsimp [R]
    have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) = (K : ℝ) := by
      rw [← hnm]
      dsimp [n]
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg K)]
    rw [hsq]
    have hK_ge : 8 * C + 8 ≤ (K : ℝ) := Nat.le_ceil _
    linarith
  have hpow_lb : (2 : ℝ) ^ (m + 1) * C ^ m ≤ R ^ (m + 1) := by
    have hC1_ge1 : (1 : ℝ) ≤ C + 1 := by linarith
    have hC_le : C ^ m ≤ (C + 1) ^ (m + 1) := by
      calc C ^ m ≤ (C + 1) ^ m := pow_le_pow_left₀ (le_of_lt hC_pos) (by linarith) m
        _ = (C + 1) ^ m * 1 := (mul_one _).symm
        _ ≤ (C + 1) ^ m * (C + 1) := mul_le_mul_of_nonneg_left hC1_ge1 (by positivity)
        _ = (C + 1) ^ (m + 1) := (pow_succ _ m).symm
    calc (2 : ℝ) ^ (m + 1) * C ^ m
        ≤ (2 : ℝ) ^ (m + 1) * (C + 1) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hC_le (by positivity)
      _ = (2 * (C + 1)) ^ (m + 1) := (mul_pow 2 (C + 1) (m + 1)).symm
      _ ≤ R ^ (m + 1) := pow_le_pow_left₀ (by positivity) hR_ge (m + 1)
  have h8lt : 8 * ((m + 1 : ℕ) : ℝ) < 3 * (2 : ℝ) ^ (m + 1) := by
    have hnat := eight_mul_lt_three_mul_two_pow (m + 1) (by omega)
    exact_mod_cast hnat
  have hstrict : 8 * ((m + 1 : ℕ) : ℝ) * C ^ m < 3 * R ^ (m + 1) := by
    have hCm_pos : 0 < C ^ m := pow_pos hC_pos m
    have h1 := mul_lt_mul_of_pos_right h8lt hCm_pos
    nlinarith
  linarith

end FacetBoundAndDisproof

end MO273338Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273338.main) :=
  MO273338Disproof.disproof_main

