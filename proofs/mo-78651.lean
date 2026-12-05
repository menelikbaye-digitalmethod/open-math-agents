import OMAStatements.S_mo_78651
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

open OMA.S_mo_78651 MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

private noncomputable local instance {n : ℕ} : ContinuousENorm (Matrix (Fin n) (Fin n) ℂ) :=
  SeminormedAddGroup.toContinuousENorm

private noncomputable local instance {n : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin n) (Fin n) ℂ) :=
  let : PseudoMetricSpace (Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace
  ⟨⟨Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace, rfl, inferInstance⟩⟩

private lemma pi_exp_apply {m : Type*} [Fintype m] (v : m → ℂ) (i : m) :
    NormedSpace.exp v i = Complex.exp (v i) := by
  rw [NormedSpace.exp_eq_tsum ℂ, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • v ^ k) := by
    rw [Pi.summable]
    intro j
    refine (NormedSpace.expSeries_div_hasSum_exp (v j)).summable.congr fun k => ?_
    simp [div_eq_inv_mul, smul_eq_mul]
  rw [tsum_apply hsum]
  rfl

/-! ### Section 1: Frobenius norm, Grönwall exponential decay, integrability, holomorphicity -/

private lemma frobenius_norm_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_two, ← Real.rpow_mul hnn]
  norm_num

private lemma entry_norm_le_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖M i j‖ ≤ ‖M‖ := by
  have hsq : ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [frobenius_norm_sq]
    have h1 : ‖M i j‖ ^ 2 ≤ ∑ j' : Fin n, ‖M i j'‖ ^ 2 :=
      Finset.single_le_sum (f := fun j' : Fin n => ‖M i j'‖ ^ 2)
        (fun j' _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin n, ‖M i j'‖ ^ 2) ≤ ∑ i' : Fin n, ∑ j' : Fin n, ‖M i' j'‖ ^ 2 :=
      Finset.single_le_sum (f := fun i' : Fin n => ∑ j' : Fin n, ‖M i' j'‖ ^ 2)
        (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  nlinarith [norm_nonneg (M i j), norm_nonneg M]

private lemma norm_toEuclideanLin_le_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ := by
  have hsq : ‖Matrix.toEuclideanLin M v‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frobenius_norm_sq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hentry : ‖(Matrix.toEuclideanLin M v) i‖ ≤ ∑ j : Fin n, ‖M i j‖ * ‖v j‖ := by
      change ‖∑ j : Fin n, M i j * v j‖ ≤ _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin n => ‖M i j‖)
      (fun j : Fin n => ‖v j‖)
    have hnn : 0 ≤ ‖(Matrix.toEuclideanLin M v) i‖ := norm_nonneg _
    have hsum_nn : 0 ≤ ∑ j : Fin n, ‖M i j‖ * ‖v j‖ :=
      Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖(Matrix.toEuclideanLin M v) i‖ ^ 2
        ≤ (∑ j : Fin n, ‖M i j‖ * ‖v j‖) ^ 2 := by nlinarith
      _ ≤ (∑ j : Fin n, ‖M i j‖ ^ 2) * (∑ j : Fin n, ‖v j‖ ^ 2) := hcs
  nlinarith [norm_nonneg (Matrix.toEuclideanLin M v), mul_nonneg (norm_nonneg M) (norm_nonneg v)]

private lemma entryEvalCLM_apply {n : ℕ} (i j : Fin n) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ, ∀ M, L M = M i j := by
  refine ⟨LinearMap.mkContinuous
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun M => ?_, fun _ => rfl⟩
  change ‖M i j‖ ≤ 1 * ‖M‖
  rw [one_mul]
  exact entry_norm_le_frobenius M i j

private lemma gronwall_exp_vec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℝ)
    (hμ : ∀ w : EuclideanSpace ℂ (Fin n),
      (@inner ℂ _ _ w (Matrix.toEuclideanLin M w)).re ≤ μ * ‖w‖ ^ 2)
    (v : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin (NormedSpace.exp M) v‖ ≤ Real.exp μ * ‖v‖ := by
  let u : ℝ → EuclideanSpace ℂ (Fin n) :=
    fun t => Matrix.toEuclideanLin (NormedSpace.exp ((t : ℝ) • M)) v
  have hE_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℝ) • M))
        (M * NormedSpace.exp ((t : ℝ) • M)) t :=
    fun t => hasDerivAt_exp_smul_const' M t
  have hu_coord : ∀ (i : Fin n) (t : ℝ),
      HasDerivAt (fun s : ℝ => u s i) ((Matrix.toEuclideanLin M (u t)) i) t := by
    intro i t
    let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun X => (Matrix.toEuclideanLin X v) i
          map_add' := fun X Y => by simp [Matrix.toLpLin_apply]
          map_smul' := fun r X => by
            simp [Matrix.toLpLin_apply, Matrix.smul_mulVec, Complex.real_smul] }
        ‖v‖ fun X => by
          have h1 : ‖(Matrix.toEuclideanLin X v) i‖ ≤ ‖Matrix.toEuclideanLin X v‖ := by
            have hsq : ‖(Matrix.toEuclideanLin X v) i‖ ^ 2 ≤ ‖Matrix.toEuclideanLin X v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.single_le_sum (f := fun j : Fin n => ‖(Matrix.toEuclideanLin X v) j‖ ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i)
            nlinarith [norm_nonneg ((Matrix.toEuclideanLin X v) i), norm_nonneg (Matrix.toEuclideanLin X v)]
          calc ‖(Matrix.toEuclideanLin X v) i‖ ≤ ‖Matrix.toEuclideanLin X v‖ := h1
            _ ≤ ‖X‖ * ‖v‖ := norm_toEuclideanLin_le_frobenius X v
            _ = ‖v‖ * ‖X‖ := mul_comm _ _
    have hcomp := L.hasFDerivAt.comp_hasDerivAt t (hE_deriv t)
    refine hcomp.congr_deriv ?_
    change (Matrix.toEuclideanLin (M * NormedSpace.exp ((t : ℝ) • M)) v) i =
      (Matrix.toEuclideanLin M (u t)) i
    simp [u, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hnorm_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ‖u s‖ ^ 2)
        (2 * (@inner ℂ _ _ (u t) (Matrix.toEuclideanLin M (u t))).re) t := by
    intro t
    have hsum_eq : (fun s : ℝ => ‖u s‖ ^ 2) =
        fun s => ∑ i : Fin n, ((u s i).re ^ 2 + (u s i).im ^ 2) := by
      ext s
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hsum_eq]
    have hterm : ∀ i : Fin n,
        HasDerivAt (fun s : ℝ => (u s i).re ^ 2 + (u s i).im ^ 2)
          (2 * ((u t i).re * ((Matrix.toEuclideanLin M (u t)) i).re +
            (u t i).im * ((Matrix.toEuclideanLin M (u t)) i).im)) t := by
      intro i
      have hre : HasDerivAt (fun s : ℝ => (u s i).re) ((Matrix.toEuclideanLin M (u t)) i).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu_coord i t)
      have him : HasDerivAt (fun s : ℝ => (u s i).im) ((Matrix.toEuclideanLin M (u t)) i).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hu_coord i t)
      exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by ring)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
    refine hsum.congr_deriv ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  let g : ℝ → ℝ := fun t => Real.exp (-2 * μ * t) * ‖u t‖ ^ 2
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (Real.exp (-2 * μ * t) *
        (2 * (@inner ℂ _ _ (u t) (Matrix.toEuclideanLin M (u t))).re - 2 * μ * ‖u t‖ ^ 2)) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-2 * μ * s))
        (Real.exp (-2 * μ * t) * (-2 * μ)) t :=
      (((hasDerivAt_id t).const_mul (-2 * μ)).exp).congr_deriv (by simp)
    exact (hexp.mul (hnorm_deriv t)).congr_deriv (by ring)
  have hg_anti : Antitone g := by
    refine antitone_of_deriv_nonpos (fun t => (hg_deriv t).differentiableAt) fun t => ?_
    rw [(hg_deriv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hμ (u t)])
  have hg_le : g 1 ≤ g 0 := hg_anti (by norm_num)
  have hu0 : u 0 = v := by simp [u, NormedSpace.exp_zero, Matrix.toLpLin_apply]
  have hu1 : u 1 = Matrix.toEuclideanLin (NormedSpace.exp M) v := by simp [u]
  dsimp [g] at hg_le
  rw [hu0, hu1, mul_one, mul_zero, Real.exp_zero, one_mul] at hg_le
  have hmul : ‖Matrix.toEuclideanLin (NormedSpace.exp M) v‖ ^ 2 ≤ (Real.exp μ * ‖v‖) ^ 2 := by
    have hpos : 0 < Real.exp (2 * μ) := Real.exp_pos _
    have h1 := mul_le_mul_of_nonneg_left hg_le hpos.le
    rw [← mul_assoc, ← Real.exp_add] at h1
    have hzero : 2 * μ + -2 * μ = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul] at h1
    have hsq : Real.exp (2 * μ) = Real.exp μ ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, ← hsq]
    exact h1
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (NormedSpace.exp M) v),
    mul_nonneg (Real.exp_pos μ).le (norm_nonneg v)]

private lemma exp_decay_bound {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (hB : IsStrictlyAccretive B c) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : ℝ, 0 ≤ x →
      ‖NormedSpace.exp (-A - (x : ℂ) • B)‖ ≤ C₀ * Real.exp (-c * x) := by
  refine ⟨(Real.sqrt n + 1) * Real.exp ‖A‖, by positivity, fun x hx => ?_⟩
  let M : Matrix (Fin n) (Fin n) ℂ := -A - (x : ℂ) • B
  have hμ : ∀ w : EuclideanSpace ℂ (Fin n),
      (@inner ℂ _ _ w (Matrix.toEuclideanLin M w)).re ≤ (‖A‖ - c * x) * ‖w‖ ^ 2 := by
    intro w
    have hsplit : Matrix.toEuclideanLin M w =
        -(Matrix.toEuclideanLin A w) - (x : ℂ) • Matrix.toEuclideanLin B w := by
      dsimp only [M]
      rw [map_sub, map_neg, map_smul]
      rfl
    rw [hsplit, inner_sub_right, inner_neg_right, inner_smul_right]
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hA_re : -(@inner ℂ _ _ w (Matrix.toEuclideanLin A w)).re ≤ ‖A‖ * ‖w‖ ^ 2 := by
      have h1 : -(@inner ℂ _ _ w (Matrix.toEuclideanLin A w)).re ≤
          ‖@inner ℂ _ _ w (Matrix.toEuclideanLin A w)‖ := by
        calc -(@inner ℂ _ _ w (Matrix.toEuclideanLin A w)).re
            ≤ |(@inner ℂ _ _ w (Matrix.toEuclideanLin A w)).re| := neg_le_abs _
          _ ≤ ‖@inner ℂ _ _ w (Matrix.toEuclideanLin A w)‖ := Complex.abs_re_le_norm _
      have h2 : ‖@inner ℂ _ _ w (Matrix.toEuclideanLin A w)‖ ≤ ‖w‖ * ‖Matrix.toEuclideanLin A w‖ :=
        norm_inner_le_norm _ _
      have h3 : ‖Matrix.toEuclideanLin A w‖ ≤ ‖A‖ * ‖w‖ := norm_toEuclideanLin_le_frobenius A w
      nlinarith [norm_nonneg w]
    have hB_re : c * x * ‖w‖ ^ 2 ≤ x * (@inner ℂ _ _ w (Matrix.toEuclideanLin B w)).re := by
      have := mul_le_mul_of_nonneg_left (hB.2 w) hx
      linarith
    linarith
  have hvec : ∀ j : Fin n,
      ‖Matrix.toEuclideanLin (NormedSpace.exp M) (EuclideanSpace.single j (1 : ℂ))‖ ≤
        Real.exp (‖A‖ - c * x) := by
    intro j
    have h1 := gronwall_exp_vec M (‖A‖ - c * x) hμ (EuclideanSpace.single j (1 : ℂ))
    have hnorm1 : ‖(EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ (Fin n))‖ = 1 := by
      simp [PiLp.norm_single]
    rwa [hnorm1, mul_one] at h1
  have hsq : ‖NormedSpace.exp M‖ ^ 2 ≤ ((Real.sqrt n + 1) * Real.exp ‖A‖ * Real.exp (-c * x)) ^ 2 := by
    have hcol : ∀ j : Fin n,
        (∑ i : Fin n, ‖NormedSpace.exp M i j‖ ^ 2) =
          ‖Matrix.toEuclideanLin (NormedSpace.exp M) (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 := by
      intro j
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : (Matrix.toEuclideanLin (NormedSpace.exp M) (EuclideanSpace.single j (1 : ℂ))) i =
          NormedSpace.exp M i j := by
        change ∑ k : Fin n, NormedSpace.exp M i k * (EuclideanSpace.single j (1 : ℂ)) k = _
        simp [PiLp.single_apply]
      rw [heq]
    calc ‖NormedSpace.exp M‖ ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, ‖NormedSpace.exp M i j‖ ^ 2 := frobenius_norm_sq _
      _ = ∑ j : Fin n, ∑ i : Fin n, ‖NormedSpace.exp M i j‖ ^ 2 := Finset.sum_comm
      _ = ∑ j : Fin n, ‖Matrix.toEuclideanLin (NormedSpace.exp M) (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ => hcol j
      _ ≤ ∑ _j : Fin n, (Real.exp (‖A‖ - c * x)) ^ 2 :=
            Finset.sum_le_sum fun j _ => by
              nlinarith [hvec j, norm_nonneg (Matrix.toEuclideanLin (NormedSpace.exp M) (EuclideanSpace.single j 1))]
      _ = (n : ℝ) * (Real.exp (‖A‖ - c * x)) ^ 2 := by simp
      _ ≤ (Real.sqrt n + 1) ^ 2 * (Real.exp (‖A‖ - c * x)) ^ 2 := by
            gcongr
            nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg n]
      _ = ((Real.sqrt n + 1) * Real.exp ‖A‖ * Real.exp (-c * x)) ^ 2 := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
  nlinarith [norm_nonneg (NormedSpace.exp M),
    show (0 : ℝ) ≤ (Real.sqrt n + 1) * Real.exp ‖A‖ * Real.exp (-c * x) by positivity]

private lemma integrableOn_rpow_exp_neg_mul {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-c * x)) (Set.Ioi (0 : ℝ)) volume := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Set.Ioi (0 : ℝ)) volume :=
    Real.GammaIntegral_convergent ha
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-(c * x)) * (c * x) ^ (a - 1))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) 0 hc).mpr (by simpa [mul_zero] using h1)
  have h3 : IntegrableOn (fun x : ℝ => c ^ (-(a - 1)) * (Real.exp (-(c * x)) * (c * x) ^ (a - 1)))
      (Set.Ioi (0 : ℝ)) volume := h2.const_mul (c ^ (-(a - 1)))
  refine h3.congr_fun (fun x hx => ?_) measurableSet_Ioi
  rw [Set.mem_Ioi] at hx
  dsimp only
  rw [Real.mul_rpow hc.le hx.le]
  have hcc : c ^ (-(a - 1)) * c ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  calc c ^ (-(a - 1)) * (Real.exp (-(c * x)) * (c ^ (a - 1) * x ^ (a - 1)))
      = (c ^ (-(a - 1)) * c ^ (a - 1)) * (x ^ (a - 1) * Real.exp (-c * x)) := by ring_nf
    _ = x ^ (a - 1) * Real.exp (-c * x) := by rw [hcc, one_mul]

private lemma integrableOn_rpow_exp_neg_mul_Ioi_one (a : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ a * Real.exp (-c * x)) (Set.Ioi (1 : ℝ)) volume := by
  let b : ℝ := max a 0 + 1
  have hb : 0 < b := by dsimp [b]; linarith [le_max_right a 0]
  have hdom : IntegrableOn (fun x : ℝ => x ^ (b - 1) * Real.exp (-c * x))
      (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_rpow_exp_neg_mul hb hc).mono_set (Set.Ioi_subset_Ioi (by norm_num))
  refine hdom.mono' (by
    have hcont : ContinuousOn (fun x : ℝ => x ^ a * Real.exp (-c * x)) (Set.Ioi (1 : ℝ)) :=
      (ContinuousOn.rpow_const continuousOn_id fun x hx =>
        Or.inl (show id x ≠ 0 by dsimp; linarith [Set.mem_Ioi.mp hx])).mul (by fun_prop)
    exact hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Set.mem_Ioi] at hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le)]
  have hab : a ≤ b - 1 := by dsimp [b]; linarith [le_max_left a 0]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx.le hab) (Real.exp_pos _).le

private lemma norm_cpow_ofReal_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖(x : ℂ) ^ w‖ = x ^ w.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]

private lemma continuous_matrix_exp_affine {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun x : ℝ => NormedSpace.exp (-A - (x : ℂ) • B)) := by
  have h1 : Continuous (fun x : ℝ => -A - (x : ℂ) • B) :=
    continuous_const.sub ((Complex.continuous_ofReal).smul continuous_const)
  exact NormedSpace.exp_continuous.comp h1

private lemma integrableOn_matrixGamma_mat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hB : IsStrictlyAccretive B c) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B))
      (Set.Ioi (0 : ℝ)) volume := by
  obtain ⟨C₀, hC₀, hdec⟩ := exp_decay_bound A B c hB
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn
        (fun x : ℝ => ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B))
        (Set.Ioi (0 : ℝ)) := by
      have h1 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Set.Ioi (0 : ℝ)) :=
        ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun x hx =>
          Complex.ofReal_mem_slitPlane.mpr (Set.mem_Ioi.mp hx)
      exact h1.smul (continuous_matrix_exp_affine A B).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn (fun x : ℝ => C₀ * (x ^ (s.re - 1) * Real.exp (-c * x)))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_rpow_exp_neg_mul hs hB.1).const_mul C₀
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Set.mem_Ioi] at hx
  rw [norm_smul, norm_cpow_ofReal_pos hx, Complex.sub_re, Complex.one_re]
  calc x ^ (s.re - 1) * ‖NormedSpace.exp (-A - (x : ℂ) • B)‖
      ≤ x ^ (s.re - 1) * (C₀ * Real.exp (-c * x)) :=
          mul_le_mul_of_nonneg_left (hdec x hx.le) (Real.rpow_nonneg hx.le _)
    _ = C₀ * (x ^ (s.re - 1) * Real.exp (-c * x)) := by ring

private lemma integrableOn_tail_mat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hB : IsStrictlyAccretive B c) (s : ℂ) :
    IntegrableOn (fun x : ℝ => ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B))
      (Set.Ioi (1 : ℝ)) volume := by
  obtain ⟨C₀, hC₀, hdec⟩ := exp_decay_bound A B c hB
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hcont : ContinuousOn
        (fun x : ℝ => ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B))
        (Set.Ioi (1 : ℝ)) := by
      have h1 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Set.Ioi (1 : ℝ)) :=
        ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun x hx =>
          Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp hx])
      exact h1.smul (continuous_matrix_exp_affine A B).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn (fun x : ℝ => C₀ * (x ^ (s.re - 1) * Real.exp (-c * x)))
      (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_rpow_exp_neg_mul_Ioi_one (s.re - 1) hB.1).const_mul C₀
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Set.mem_Ioi] at hx
  have hx0 : 0 < x := by linarith
  rw [norm_smul, norm_cpow_ofReal_pos hx0, Complex.sub_re, Complex.one_re]
  calc x ^ (s.re - 1) * ‖NormedSpace.exp (-A - (x : ℂ) • B)‖
      ≤ x ^ (s.re - 1) * (C₀ * Real.exp (-c * x)) :=
          mul_le_mul_of_nonneg_left (hdec x hx0.le) (Real.rpow_nonneg hx0.le _)
    _ = C₀ * (x ^ (s.re - 1) * Real.exp (-c * x)) := by ring

private lemma hasDerivAt_cpow_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((x : ℂ) ^ (z - 1)) • M)
      ((Complex.log (x : ℂ) * (x : ℂ) ^ (s - 1)) • M) s := by
  have h1 : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (z - 1))
      ((x : ℂ) ^ (s - 1) * Complex.log (x : ℂ)) s := by
    have hsub : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hcp : HasDerivAt (fun w : ℂ => (x : ℂ) ^ w) ((x : ℂ) ^ (s - 1) * Complex.log (x : ℂ)) (s - 1) :=
      (Complex.hasStrictDerivAt_const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).hasDerivAt
    exact (hcp.comp s hsub).congr_deriv (by ring)
  exact (h1.smul_const M).congr_deriv (by rw [mul_comm])

private lemma abs_log_le_rpow_add {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    |Real.log x| ≤ (1 / a) * x ^ (-a) + x := by
  by_cases hx1 : 1 ≤ x
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]
    have hlog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have hpos : 0 ≤ (1 / a) * x ^ (-a) := mul_nonneg (by positivity) (Real.rpow_nonneg hx.le _)
    linarith
  · push Not at hx1
    rw [abs_of_nonpos (Real.log_nonpos hx.le hx1.le)]
    have h1 : -Real.log x = (1 / a) * Real.log (x ^ (-a)) := by
      rw [Real.log_rpow hx]; field_simp [ha.ne']
    have h2 : Real.log (x ^ (-a)) ≤ x ^ (-a) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans (by linarith)
    have h3 : -Real.log x ≤ (1 / a) * x ^ (-a) := by
      rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

private lemma differentiableOn_matrixGamma {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hB : IsStrictlyAccretive B c) :
    DifferentiableOn ℂ (matrixGamma A B) {s : ℂ | 0 < s.re} := by
  obtain ⟨C₀, hC₀, hdec⟩ := exp_decay_bound A B c hB
  intro s₀ hs₀
  rw [Set.mem_ofPred_eq] at hs₀
  let δ : ℝ := s₀.re / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let F : ℂ → ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun s x => ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)
  let F' : ℂ → ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun s x => (Complex.log (x : ℂ) * (x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)
  let a : ℝ := s₀.re / 4
  have ha : 0 < a := by dsimp [a]; linarith
  let bound : ℝ → ℝ := fun x =>
    C₀ * ((1 / a) * x ^ (s₀.re / 4 - 1) + x ^ (s₀.re / 2) +
      (1 / a) * x ^ (5 * s₀.re / 4 - 1) + x ^ (3 * s₀.re / 2)) * Real.exp (-c * x)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) volume := by
    have h1 := (integrableOn_rpow_exp_neg_mul (show 0 < s₀.re / 4 by linarith) hB.1).const_mul (C₀ * (1 / a))
    have h2 := (integrableOn_rpow_exp_neg_mul (show 0 < s₀.re / 2 + 1 by linarith) hB.1).const_mul C₀
    have h3 := (integrableOn_rpow_exp_neg_mul (show 0 < 5 * s₀.re / 4 by linarith) hB.1).const_mul (C₀ * (1 / a))
    have h4 := (integrableOn_rpow_exp_neg_mul (show 0 < 3 * s₀.re / 2 + 1 by linarith) hB.1).const_mul C₀
    have hsum : IntegrableOn (fun x =>
        C₀ * (1 / a) * (x ^ (s₀.re / 4 - 1) * Real.exp (-c * x)) +
        C₀ * (x ^ (s₀.re / 2 + 1 - 1) * Real.exp (-c * x)) +
        C₀ * (1 / a) * (x ^ (5 * s₀.re / 4 - 1) * Real.exp (-c * x)) +
        C₀ * (x ^ (3 * s₀.re / 2 + 1 - 1) * Real.exp (-c * x))) (Set.Ioi (0 : ℝ)) volume :=
      ((h1.add h2).add h3).add h4
    refine hsum.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right]
    dsimp [bound]
    ring
  have hF_meas : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    have hre : 0 < s.re := by
      have h1 : |s.re - s₀.re| < δ := by
        calc |s.re - s₀.re| = |(s - s₀).re| := by simp
          _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
          _ < δ := by rwa [Metric.mem_ball, Complex.dist_eq] at hs
      dsimp [δ] at h1
      linarith [(abs_lt.mp h1).1]
    exact (integrableOn_matrixGamma_mat A B hB hre).1
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (F' s₀) (Set.Ioi (0 : ℝ)) := by
      have h1 : ContinuousOn (fun x : ℝ => Complex.log (x : ℂ) * (x : ℂ) ^ (s₀ - 1)) (Set.Ioi (0 : ℝ)) :=
        (ContinuousOn.clog Complex.continuous_ofReal.continuousOn fun x hx =>
          Complex.ofReal_mem_slitPlane.mpr (Set.mem_Ioi.mp hx)).mul
        (ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun x hx =>
          Complex.ofReal_mem_slitPlane.mpr (Set.mem_Ioi.mp hx))
      exact h1.smul (continuous_matrix_exp_affine A B).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ, ‖F' s x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    rw [Set.mem_Ioi] at hx
    have hre_dist : |s.re - s₀.re| < δ := by
      calc |s.re - s₀.re| = |(s - s₀).re| := by simp
        _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
        _ < δ := by rwa [Metric.mem_ball, Complex.dist_eq] at hs
    dsimp [δ] at hre_dist
    have hre_lo : s₀.re / 2 ≤ s.re := by linarith [(abs_lt.mp hre_dist).1]
    have hre_hi : s.re ≤ 3 * s₀.re / 2 := by linarith [(abs_lt.mp hre_dist).2]
    have hxpow : x ^ (s.re - 1) ≤ x ^ (s₀.re / 2 - 1) + x ^ (3 * s₀.re / 2 - 1) := by
      by_cases hx1 : 1 ≤ x
      · have h1 := Real.rpow_le_rpow_of_exponent_le hx1 (show s.re - 1 ≤ 3 * s₀.re / 2 - 1 by linarith)
        linarith [Real.rpow_nonneg hx.le (s₀.re / 2 - 1)]
      · push Not at hx1
        have h1 := Real.rpow_le_rpow_of_exponent_ge hx hx1.le (show s₀.re / 2 - 1 ≤ s.re - 1 by linarith)
        linarith [Real.rpow_nonneg hx.le (3 * s₀.re / 2 - 1)]
    have hlog : ‖Complex.log (x : ℂ)‖ = |Real.log x| := by
      rw [← Complex.ofReal_log hx.le, Complex.norm_real, Real.norm_eq_abs]
    have hlog_le := abs_log_le_rpow_add ha hx
    have hmul_pow : ((1 / a) * x ^ (-a) + x) * (x ^ (s₀.re / 2 - 1) + x ^ (3 * s₀.re / 2 - 1)) =
        (1 / a) * x ^ (s₀.re / 4 - 1) + x ^ (s₀.re / 2) +
          (1 / a) * x ^ (5 * s₀.re / 4 - 1) + x ^ (3 * s₀.re / 2) := by
      have p1 : x ^ (-a) * x ^ (s₀.re / 2 - 1) = x ^ (s₀.re / 4 - 1) := by
        rw [← Real.rpow_add hx]; congr 1; dsimp [a]; ring
      have p2 : x ^ (-a) * x ^ (3 * s₀.re / 2 - 1) = x ^ (5 * s₀.re / 4 - 1) := by
        rw [← Real.rpow_add hx]; congr 1; dsimp [a]; ring
      have p3 : x * x ^ (s₀.re / 2 - 1) = x ^ (s₀.re / 2) := by
        have h1 : x ^ (1 : ℝ) * x ^ (s₀.re / 2 - 1) = x ^ (s₀.re / 2) := by
          rw [← Real.rpow_add hx]; congr 1; ring
        simpa [Real.rpow_one] using h1
      have p4 : x * x ^ (3 * s₀.re / 2 - 1) = x ^ (3 * s₀.re / 2) := by
        have h1 : x ^ (1 : ℝ) * x ^ (3 * s₀.re / 2 - 1) = x ^ (3 * s₀.re / 2) := by
          rw [← Real.rpow_add hx]; congr 1; ring
        simpa [Real.rpow_one] using h1
      linear_combination (1 / a) * p1 + (1 / a) * p2 + p3 + p4
    dsimp [F', bound]
    rw [norm_smul, norm_mul, hlog, norm_cpow_ofReal_pos hx, Complex.sub_re, Complex.one_re]
    calc |Real.log x| * x ^ (s.re - 1) * ‖NormedSpace.exp (-A - (x : ℂ) • B)‖
        ≤ |Real.log x| * x ^ (s.re - 1) * (C₀ * Real.exp (-c * x)) :=
            mul_le_mul_of_nonneg_left (hdec x hx.le) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx.le _))
      _ ≤ ((1 / a) * x ^ (-a) + x) * (x ^ (s₀.re / 2 - 1) + x ^ (3 * s₀.re / 2 - 1)) *
            (C₀ * Real.exp (-c * x)) := by
            gcongr
      _ = C₀ * ((1 / a) * x ^ (s₀.re / 4 - 1) + x ^ (s₀.re / 2) +
            (1 / a) * x ^ (5 * s₀.re / 4 - 1) + x ^ (3 * s₀.re / 2)) * Real.exp (-c * x) := by
            rw [hmul_pow]; ring
  have h_diff : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (F · x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    exact hasDerivAt_cpow_smul _ (Set.mem_Ioi.mp hx) s
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    hF_meas (integrableOn_matrixGamma_mat A B hB hs₀) hF'_meas h_bound hbound_int h_diff).2
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma differentiable_tailIntegral {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hB : IsStrictlyAccretive B c) :
    Differentiable ℂ (fun s : ℂ =>
      ∫ x in Set.Ioi (1 : ℝ), ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)) := by
  obtain ⟨C₀, hC₀, hdec⟩ := exp_decay_bound A B c hB
  intro s₀
  let F : ℂ → ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun s x => ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)
  let F' : ℂ → ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun s x => (Complex.log (x : ℂ) * (x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)
  let bound : ℝ → ℝ := fun x => C₀ * (x ^ (s₀.re + 1) * Real.exp (-c * x))
  have hbound_int : IntegrableOn bound (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_rpow_exp_neg_mul_Ioi_one (s₀.re + 1) hB.1).const_mul C₀
  have hF_meas : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    Filter.Eventually.of_forall fun s => (integrableOn_tail_mat A B hB s).1
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hcont : ContinuousOn (F' s₀) (Set.Ioi (1 : ℝ)) := by
      have h1 : ContinuousOn (fun x : ℝ => Complex.log (x : ℂ) * (x : ℂ) ^ (s₀ - 1)) (Set.Ioi (1 : ℝ)) :=
        (ContinuousOn.clog Complex.continuous_ofReal.continuousOn fun x hx =>
          Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp hx])).mul
        (ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun x hx =>
          Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp hx]))
      exact h1.smul (continuous_matrix_exp_affine A B).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ x ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ s ∈ Metric.ball s₀ 1, ‖F' s x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    rw [Set.mem_Ioi] at hx
    have hx0 : 0 < x := by linarith
    have hre_hi : s.re - 1 ≤ s₀.re := by
      have h1 : |s.re - s₀.re| < 1 := by
        calc |s.re - s₀.re| = |(s - s₀).re| := by simp
          _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
          _ < 1 := by rwa [Metric.mem_ball, Complex.dist_eq] at hs
      linarith [(abs_lt.mp h1).2]
    have hlog : ‖Complex.log (x : ℂ)‖ ≤ x := by
      rw [← Complex.ofReal_log hx0.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hx.le)]
      exact (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    dsimp [F', bound]
    rw [norm_smul, norm_mul, norm_cpow_ofReal_pos hx0, Complex.sub_re, Complex.one_re]
    calc ‖Complex.log (x : ℂ)‖ * x ^ (s.re - 1) * ‖NormedSpace.exp (-A - (x : ℂ) • B)‖
        ≤ x * x ^ s₀.re * (C₀ * Real.exp (-c * x)) := by
            have h1 : ‖Complex.log (x : ℂ)‖ * x ^ (s.re - 1) ≤ x * x ^ s₀.re :=
              mul_le_mul hlog (Real.rpow_le_rpow_of_exponent_le hx.le hre_hi)
                (Real.rpow_nonneg hx0.le _) hx0.le
            exact mul_le_mul h1 (hdec x hx0.le) (norm_nonneg _)
              (mul_nonneg hx0.le (Real.rpow_nonneg hx0.le _))
      _ = C₀ * (x ^ (s₀.re + 1) * Real.exp (-c * x)) := by
            have hx1 : x * x ^ s₀.re = x ^ (s₀.re + 1) := by
              have h1 : x ^ (1 : ℝ) * x ^ s₀.re = x ^ (s₀.re + 1) := by
                rw [← Real.rpow_add hx0]; congr 1; ring
              simpa [Real.rpow_one] using h1
            rw [hx1]; ring
  have h_diff : ∀ᵐ x ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (F · x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    exact hasDerivAt_cpow_smul _ (by linarith [Set.mem_Ioi.mp hx]) s
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ one_pos)
    hF_meas (integrableOn_tail_mat A B hB s₀) hF'_meas h_bound hbound_int h_diff).2.differentiableAt

private lemma part1 (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (hB : IsStrictlyAccretive B c) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : ℝ, 0 ≤ x →
      ‖NormedSpace.exp (-A - (x : ℂ) • B)‖ ≤ C₀ * Real.exp (-c * x)) ∧
    (∀ s : ℂ, 0 < s.re →
      IntegrableOn
        (fun x : ℝ => ‖((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)‖)
        (Set.Ioi (0 : ℝ)) volume ∧
      ∀ i j : Fin n, IntegrableOn
        (fun x : ℝ => (((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)) i j)
        (Set.Ioi (0 : ℝ)) volume) ∧
    DifferentiableOn ℂ (matrixGamma A B) {s : ℂ | 0 < s.re} := by
  refine ⟨exp_decay_bound A B c hB, fun s hs => ?_, differentiableOn_matrixGamma A B hB⟩
  have hint := integrableOn_matrixGamma_mat A B hB hs
  refine ⟨hint.norm, fun i j => ?_⟩
  obtain ⟨L, hL⟩ := entryEvalCLM_apply (n := n) i j
  have hcomp : IntegrableOn (L ∘ fun x : ℝ => ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B))
      (Set.Ioi (0 : ℝ)) volume := L.integrable_comp hint
  refine hcomp.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [hL]

/-! ### Section 2: Exact commuting case and scalar specialization -/

private lemma integral_cpow_mul_exp_neg_mul {lam : ℝ} (hlam : 0 < lam) {s : ℂ} (hs : 0 < s.re) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-((lam : ℂ) * (x : ℂ))) =
      Complex.Gamma s * (lam : ℂ) ^ (-s) := by
  have hGamma : Complex.Gamma s =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * (t : ℂ) ^ (s - 1) := by
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => Complex.exp (-(t : ℂ)) * (t : ℂ) ^ (s - 1)) 0 hlam
  rw [mul_zero, ← hGamma] at hsub
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-((lam * x : ℝ) : ℂ)) * ((lam * x : ℝ) : ℂ) ^ (s - 1) =
      (lam : ℂ) ^ (s - 1) * ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * Complex.exp (-((lam : ℂ) * (x : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [Set.mem_Ioi] at hx
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hlam.le hx.le]
    ring
  rw [hcongr] at hsub
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hpow_ne : (lam : ℂ) ^ (s - 1) ≠ 0 := (Complex.cpow_ne_zero_iff.mpr (Or.inl hlam_ne))
  have hinv_smul : lam⁻¹ • Complex.Gamma s = ((lam : ℂ) ^ (-1 : ℂ)) * Complex.Gamma s := by
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.cpow_neg_one]
  rw [hinv_smul] at hsub
  have hmul : (lam : ℂ) ^ (-(s - 1)) * ((lam : ℂ) ^ (s - 1) *
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-((lam : ℂ) * (x : ℂ)))) =
      (lam : ℂ) ^ (-(s - 1)) * ((lam : ℂ) ^ (-1 : ℂ) * Complex.Gamma s) :=
    congrArg (fun z => (lam : ℂ) ^ (-(s - 1)) * z) hsub
  rw [← mul_assoc, ← Complex.cpow_add _ _ hlam_ne, neg_add_cancel, Complex.cpow_zero, one_mul] at hmul
  rw [hmul, ← mul_assoc, ← Complex.cpow_add _ _ hlam_ne]
  have hexp : -(s - 1) + -1 = -s := by ring
  rw [hexp, mul_comm]

private lemma matrixGamma_entry {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hB : IsStrictlyAccretive B c) {s : ℂ} (hs : 0 < s.re) (i j : Fin n) :
    matrixGamma A B s i j =
      ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * (NormedSpace.exp (-A - (x : ℂ) • B) i j) := by
  obtain ⟨L, hL⟩ := entryEvalCLM_apply (n := n) i j
  have hint := integrableOn_matrixGamma_mat A B hB hs
  have hcomm := L.integral_comp_comm hint
  change ∫ x in Set.Ioi (0 : ℝ), L (((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)) =
    L (matrixGamma A B s) at hcomm
  rw [hL] at hcomm
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [hL]
  rfl

private lemma isStrictlyAccretive_of_isHermitian {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) (hpos : ∀ i : Fin n, 0 < hB.eigenvalues i) :
    ∃ c : ℝ, IsStrictlyAccretive B c := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, fun v => ?_⟩
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hB.eigenvalues Finset.univ_nonempty
    refine ⟨hB.eigenvalues i₀, hpos i₀, fun v => ?_⟩
    let b := hB.eigenvectorBasis
    have hv_eq : v = ∑ i : Fin n, (@inner ℂ _ _ (b i) v) • b i := (b.sum_repr' v).symm
    have hBv : Matrix.toEuclideanLin B v =
        ∑ i : Fin n, ((hB.eigenvalues i : ℂ) * (@inner ℂ _ _ (b i) v)) • b i := by
      conv_lhs => rw [hv_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbv_i : Matrix.toEuclideanLin B (b i) = (hB.eigenvalues i : ℂ) • b i := by
        apply PiLp.ext
        intro k
        change (B *ᵥ ⇑(b i)) k = ((hB.eigenvalues i : ℂ) • b i) k
        have h1 := congrFun (hB.mulVec_eigenvectorBasis i) k
        simpa [RCLike.real_smul_eq_coe_smul] using h1
      rw [map_smul, hbv_i, smul_smul, mul_comm]
    have hinner : (@inner ℂ _ _ v (Matrix.toEuclideanLin B v)).re =
        ∑ i : Fin n, hB.eigenvalues i * ‖@inner ℂ _ _ (b i) v‖ ^ 2 := by
      have hinner_eq : @inner ℂ _ _ v (Matrix.toEuclideanLin B v) =
          @inner ℂ _ _ (∑ i : Fin n, (@inner ℂ _ _ (b i) v) • b i)
            (∑ j : Fin n, ((hB.eigenvalues j : ℂ) * (@inner ℂ _ _ (b j) v)) • b j) :=
        congrArg₂ (@inner ℂ _ _) hv_eq hBv
      rw [hinner_eq, sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      have hterm : ∀ j : Fin n,
          @inner ℂ _ _ ((@inner ℂ _ _ (b i) v) • b i)
            (((hB.eigenvalues j : ℂ) * @inner ℂ _ _ (b j) v) • b j) =
          if i = j then (hB.eigenvalues i : ℂ) * (starRingEnd ℂ (@inner ℂ _ _ (b i) v) * @inner ℂ _ _ (b i) v) else 0 := by
        intro j
        rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
        split_ifs with hij
        · subst hij; ring
        · simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
      have hconj : starRingEnd ℂ (@inner ℂ _ _ (b i) v) * @inner ℂ _ _ (b i) v =
          ((‖@inner ℂ _ _ (b i) v‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hconj, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hnorm_sq : ‖v‖ ^ 2 = ∑ i : Fin n, ‖@inner ℂ _ _ (b i) v‖ ^ 2 := by
      simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using
        (b.sum_sq_norm_inner_right v).symm
    rw [hinner, hnorm_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg _)

private lemma part2_commuting (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian)
    (hpos : ∀ i : Fin n, 0 < hB.eigenvalues i) (hcomm : A * B = B * A)
    (s : ℂ) (hs : 0 < s.re) :
    matrixGamma A B s = Complex.Gamma s • (NormedSpace.exp (-A) * hermitianCPow hB (-s)) := by
  obtain ⟨c, hacc⟩ := isStrictlyAccretive_of_isHermitian hB hpos
  let U : Matrix (Fin n) (Fin n) ℂ := hB.eigenvectorUnitary
  let Ustar : Matrix (Fin n) (Fin n) ℂ := star U
  have hUU : U * Ustar = 1 := (Unitary.mem_iff.mp hB.eigenvectorUnitary.2).2
  have hUstarU : Ustar * U = 1 := (Unitary.mem_iff.mp hB.eigenvectorUnitary.2).1
  let uUnit : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨U, Ustar, hUU, hUstarU⟩
  have hB_spec : B = U * Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * Ustar := by
    simpa [U, Ustar, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.spectral_theorem
  have hexp_split : ∀ x : ℝ,
      NormedSpace.exp (-A - (x : ℂ) • B) =
        NormedSpace.exp (-A) * U *
          Matrix.diagonal (fun i => Complex.exp (-((hB.eigenvalues i : ℂ) * (x : ℂ)))) * Ustar := by
    intro x
    have hcomm_neg : Commute (-A) (-(x : ℂ) • B) := by
      show (-A) * (-(x : ℂ) • B) = (-(x : ℂ) • B) * (-A)
      simp [hcomm]
    have hsub_eq : -A - (x : ℂ) • B = -A + (-(x : ℂ) • B) := by rw [sub_eq_add_neg, neg_smul]
    rw [hsub_eq, Matrix.exp_add_of_commute _ _ hcomm_neg]
    have hsmulB : -(x : ℂ) • B =
        (uUnit : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun i => -((hB.eigenvalues i : ℂ) * (x : ℂ))) *
          ((uUnit⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
      change -(x : ℂ) • B = U * Matrix.diagonal (fun i => -((hB.eigenvalues i : ℂ) * (x : ℂ))) * Ustar
      conv_lhs => rw [hB_spec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]
    rw [hsmulB, Matrix.exp_units_conj, Matrix.exp_diagonal]
    have hexp_diag : (NormedSpace.exp (fun i : Fin n => -((hB.eigenvalues i : ℂ) * (x : ℂ)))) =
        fun i => Complex.exp (-((hB.eigenvalues i : ℂ) * (x : ℂ))) := by
      ext i
      exact pi_exp_apply _ i
    rw [hexp_diag]
    change NormedSpace.exp (-A) * (U * Matrix.diagonal _ * Ustar) = _
    simp [Matrix.mul_assoc]
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M => NormedSpace.exp (-A) * U * M * Ustar
        map_add' := fun M₁ M₂ => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r M => by simp }
      (‖NormedSpace.exp (-A) * U‖ * ‖Ustar‖) fun M => by
        calc ‖NormedSpace.exp (-A) * U * M * Ustar‖
            ≤ ‖NormedSpace.exp (-A) * U * M‖ * ‖Ustar‖ := norm_mul_le _ _
          _ ≤ (‖NormedSpace.exp (-A) * U‖ * ‖M‖) * ‖Ustar‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = (‖NormedSpace.exp (-A) * U‖ * ‖Ustar‖) * ‖M‖ := by ring
  let D : ℝ → Matrix (Fin n) (Fin n) ℂ := fun x =>
    ((x : ℂ) ^ (s - 1)) • Matrix.diagonal (fun i => Complex.exp (-((hB.eigenvalues i : ℂ) * (x : ℂ))))
  have hD_int : IntegrableOn D (Set.Ioi (0 : ℝ)) volume := by
    have hdiag_eq : ∀ x : ℝ, D x =
        ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-(0 : Matrix (Fin n) (Fin n) ℂ) -
          (x : ℂ) • Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))) := by
      intro x
      have h1 : -(0 : Matrix (Fin n) (Fin n) ℂ) - (x : ℂ) • Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) =
          Matrix.diagonal (fun i => -((hB.eigenvalues i : ℂ) * (x : ℂ))) := by
        ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]
      have hexp_diag : NormedSpace.exp (fun i : Fin n => -((hB.eigenvalues i : ℂ) * (x : ℂ))) =
          fun i => Complex.exp (-((hB.eigenvalues i : ℂ) * (x : ℂ))) :=
        funext (pi_exp_apply _)
      rw [h1, Matrix.exp_diagonal, hexp_diag]
    have hU_inner : ∀ w₁ w₂ : EuclideanSpace ℂ (Fin n),
        @inner ℂ _ _ (Matrix.toEuclideanLin U w₁) (Matrix.toEuclideanLin U w₂) =
          @inner ℂ _ _ w₁ w₂ := by
      intro w₁ w₂
      simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.star_mulVec]
      rw [dotProduct_comm (U *ᵥ w₂.ofLp), Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      have hconj : Uᴴ * U = 1 := hUstarU
      rw [hconj, Matrix.vecMul_one, dotProduct_comm]
    have hD_acc : IsStrictlyAccretive (Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))) c := by
      refine ⟨hacc.1, fun v => ?_⟩
      have h1 := hacc.2 (Matrix.toEuclideanLin U v)
      have hnormU : ‖Matrix.toEuclideanLin U v‖ = ‖v‖ := by
        have hsq : ‖Matrix.toEuclideanLin U v‖ ^ 2 = ‖v‖ ^ 2 := by
          have hre := congrArg Complex.re (hU_inner v v)
          simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
        nlinarith [norm_nonneg (Matrix.toEuclideanLin U v), norm_nonneg v]
      have hB_eq : Matrix.toEuclideanLin B (Matrix.toEuclideanLin U v) =
          Matrix.toEuclideanLin U (Matrix.toEuclideanLin (Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))) v) := by
        conv_lhs => rw [hB_spec]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hUstarU, Matrix.mul_one]
      have hinner_eq : @inner ℂ _ _ (Matrix.toEuclideanLin U v)
            (Matrix.toEuclideanLin B (Matrix.toEuclideanLin U v)) =
          @inner ℂ _ _ v (Matrix.toEuclideanLin (Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))) v) := by
        rw [hB_eq]
        exact hU_inner v _
      rwa [hnormU, hinner_eq] at h1
    exact (integrableOn_matrixGamma_mat 0 _ hD_acc hs).congr_fun
      (fun x _ => (hdiag_eq x).symm) measurableSet_Ioi
  have hGamma_eq : matrixGamma A B s = L (∫ x in Set.Ioi (0 : ℝ), D x) := by
    have hcomm_L := L.integral_comp_comm hD_int
    change ∫ x in Set.Ioi (0 : ℝ), L (D x) = L (∫ x in Set.Ioi (0 : ℝ), D x) at hcomm_L
    rw [← hcomm_L]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    change ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B) =
      NormedSpace.exp (-A) * U * D x * Ustar
    rw [hexp_split x]
    dsimp [D]
    simp
  have hD_val : ∫ x in Set.Ioi (0 : ℝ), D x =
      Complex.Gamma s • Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ) ^ (-s)) := by
    ext i j
    obtain ⟨Eij, hEij⟩ := entryEvalCLM_apply (n := n) i j
    have hcomm_ij := Eij.integral_comp_comm hD_int
    change ∫ x in Set.Ioi (0 : ℝ), Eij (D x) = Eij (∫ x in Set.Ioi (0 : ℝ), D x) at hcomm_ij
    rw [hEij] at hcomm_ij
    rw [← hcomm_ij]
    by_cases hij : i = j
    · subst hij
      have hfun : (fun x : ℝ => Eij (D x)) =
          fun x : ℝ => (x : ℂ) ^ (s - 1) * Complex.exp (-((hB.eigenvalues i : ℂ) * (x : ℂ))) := by
        ext x; rw [hEij]; simp [D]
      rw [hfun, integral_cpow_mul_exp_neg_mul (hpos i) hs]
      simp
    · have hfun : (fun x : ℝ => Eij (D x)) = fun _ => 0 := by
        ext x; rw [hEij]; simp [D, hij]
      rw [hfun, integral_zero]
      simp [hij]
  rw [hGamma_eq, hD_val]
  change NormedSpace.exp (-A) * U *
      (Complex.Gamma s • Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ) ^ (-s))) * Ustar = _
  simp only [hermitianCPow, U, Ustar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

private lemma part2_scalar (s : ℂ) (hs : 0 < s.re) :
    matrixGamma (0 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) s 0 0 =
      Complex.Gamma s := by
  have hacc : IsStrictlyAccretive (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
    refine ⟨one_pos, fun v => ?_⟩
    have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℂ) v = v := by simp
    rw [h1, one_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [matrixGamma_entry 0 1 hacc hs 0 0]
  have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
      (x : ℂ) ^ (s - 1) * (NormedSpace.exp (-(0 : Matrix (Fin 1) (Fin 1) ℂ) -
        (x : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0) =
      (x : ℂ) ^ (s - 1) * Complex.exp (-((1 : ℝ) * (x : ℂ))) := by
    intro x _
    have hmat : -(0 : Matrix (Fin 1) (Fin 1) ℂ) - (x : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        Matrix.diagonal (fun _ : Fin 1 => -(x : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hmat, Matrix.exp_diagonal]
    simp [Complex.exp_eq_exp_ℂ]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_cpow_mul_exp_neg_mul one_pos hs]
  simp

/-! ### Section 3: Taylor coefficients, Duhamel formula, and meromorphic continuation -/

private lemma wordSum_eq_zero_of_lt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∀ k m : ℕ, k < m → wordSum A B k m = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | k + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, m + 1, h => by
      have h1 : k < m + 1 := Nat.lt_of_succ_lt h
      have h2 : k < m := Nat.lt_of_succ_lt_succ h
      simp [wordSum, wordSum_eq_zero_of_lt A B k (m + 1) h1, wordSum_eq_zero_of_lt A B k m h2]

private lemma wordSum_zero_right {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∀ k : ℕ, wordSum A B k 0 = A ^ k
  | 0 => rfl
  | k + 1 => by simp [wordSum, wordSum_zero_right A B k, pow_succ']

private lemma wordSum_one_right {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∀ k : ℕ, wordSum A B (k + 1) 1 = ∑ j ∈ Finset.range (k + 1), A ^ (k - j) * B * A ^ j
  | 0 => by simp [wordSum]
  | k + 1 => by
      rw [wordSum, wordSum_one_right A B k, wordSum_zero_right A B (k + 1), Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, Matrix.one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ', Nat.succ_sub hjle]

private lemma add_smul_pow_eq_sum_wordSum {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) :
    ∀ k : ℕ, (A + x • B) ^ k = ∑ m ∈ Finset.range (k + 1), x ^ m • wordSum A B k m
  | 0 => by simp [wordSum]
  | k + 1 => by
      rw [pow_succ', add_smul_pow_eq_sum_wordSum A B x k, Matrix.add_mul,
        Finset.mul_sum, Finset.mul_sum]
      have hA : ∑ m ∈ Finset.range (k + 1), A * (x ^ m • wordSum A B k m) =
          A * wordSum A B k 0 +
            ∑ m ∈ Finset.range k, x ^ (m + 1) • (A * wordSum A B k (m + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_smul, Matrix.mul_smul]
        rw [add_comm]
      have hB : ∑ m ∈ Finset.range (k + 1), (x • B) * (x ^ m • wordSum A B k m) =
          (∑ m ∈ Finset.range k, x ^ (m + 1) • (B * wordSum A B k m)) +
            x ^ (k + 1) • (B * wordSum A B k k) := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']
      rw [hA, hB, Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [pow_zero, one_smul, wordSum, wordSum_eq_zero_of_lt A B k (k + 1) (Nat.lt_succ_self k),
        Matrix.mul_zero, zero_add]
      have hcomb :
          (∑ m ∈ Finset.range k, x ^ (m + 1) • (A * wordSum A B k (m + 1))) +
          (∑ m ∈ Finset.range k, x ^ (m + 1) • (B * wordSum A B k m)) =
          ∑ m ∈ Finset.range k, x ^ (m + 1) • (A * wordSum A B k (m + 1) + B * wordSum A B k m) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => (smul_add _ _ _).symm
      rw [← hcomb]
      abel

private lemma norm_wordSum_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∀ k m : ℕ, ‖wordSum A B k m‖ ≤
      (k.choose m : ℝ) * ‖A‖ ^ (k - m) * ‖B‖ ^ m * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖
  | 0, 0 => by simp [wordSum]
  | 0, m + 1 => by simp [wordSum]
  | k + 1, 0 => by
      rw [wordSum]
      calc ‖A * wordSum A B k 0‖
          ≤ ‖A‖ * ‖wordSum A B k 0‖ := norm_mul_le _ _
        _ ≤ ‖A‖ * ((k.choose 0 : ℝ) * ‖A‖ ^ (k - 0) * ‖B‖ ^ 0 * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
              mul_le_mul_of_nonneg_left (norm_wordSum_le A B k 0) (norm_nonneg A)
        _ = (((k + 1).choose 0 : ℝ) * ‖A‖ ^ (k + 1 - 0) * ‖B‖ ^ 0 * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) := by
              simp [pow_succ', mul_assoc]
  | k + 1, m + 1 => by
      by_cases hmk : m + 1 ≤ k + 1
      · by_cases hlt : m + 1 ≤ k
        · rw [wordSum]
          have h1 := norm_wordSum_le A B k (m + 1)
          have h2 := norm_wordSum_le A B k m
          have hsub : k - m = (k - (m + 1)) + 1 := by omega
          have hsub' : k + 1 - (m + 1) = k - m := by omega
          calc ‖A * wordSum A B k (m + 1) + B * wordSum A B k m‖
              ≤ ‖A * wordSum A B k (m + 1)‖ + ‖B * wordSum A B k m‖ := norm_add_le _ _
            _ ≤ ‖A‖ * ‖wordSum A B k (m + 1)‖ + ‖B‖ * ‖wordSum A B k m‖ :=
                  add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
            _ ≤ ‖A‖ * ((k.choose (m + 1) : ℝ) * ‖A‖ ^ (k - (m + 1)) * ‖B‖ ^ (m + 1) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) +
                ‖B‖ * ((k.choose m : ℝ) * ‖A‖ ^ (k - m) * ‖B‖ ^ m * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
                  add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg A))
                    (mul_le_mul_of_nonneg_left h2 (norm_nonneg B))
            _ = (((k + 1).choose (m + 1) : ℝ) * ‖A‖ ^ (k + 1 - (m + 1)) * ‖B‖ ^ (m + 1) *
                  ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) := by
                  rw [hsub', hsub, Nat.choose_succ_succ, Nat.cast_add, pow_succ, pow_succ]
                  ring
        · have heq : m = k := by omega
          subst heq
          rw [wordSum, wordSum_eq_zero_of_lt A B m (m + 1) (Nat.lt_succ_self m),
            Matrix.mul_zero, zero_add]
          have h2 := norm_wordSum_le A B m m
          calc ‖B * wordSum A B m m‖
              ≤ ‖B‖ * ‖wordSum A B m m‖ := norm_mul_le _ _
            _ ≤ ‖B‖ * ((m.choose m : ℝ) * ‖A‖ ^ (m - m) * ‖B‖ ^ m * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
                  mul_le_mul_of_nonneg_left h2 (norm_nonneg B)
            _ = (((m + 1).choose (m + 1) : ℝ) * ‖A‖ ^ (m + 1 - (m + 1)) * ‖B‖ ^ (m + 1) *
                  ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) := by
                  simp [pow_succ', mul_assoc]
      · rw [wordSum_eq_zero_of_lt A B (k + 1) (m + 1) (by omega), norm_zero]
        positivity

private lemma hasSum_exp_real_aux (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
  have h := NormedSpace.expSeries_div_hasSum_exp t
  rwa [← Real.exp_eq_exp_ℝ] at h

private lemma norm_mat_pow_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∀ k : ℕ, ‖M ^ k‖ ≤ ‖M‖ ^ k * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', pow_succ']
      calc ‖M * M ^ k‖ ≤ ‖M‖ * ‖M ^ k‖ := norm_mul_le _ _
        _ ≤ ‖M‖ * (‖M‖ ^ k * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
              mul_le_mul_of_nonneg_left (norm_mat_pow_le M k) (norm_nonneg M)
        _ = ‖M‖ * ‖M‖ ^ k * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by ring

private lemma hasSum_exp_mat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • M ^ k) (NormedSpace.exp M) := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine Summable.hasSum (Summable.of_norm ?_)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((hasSum_exp_real_aux ‖M‖).summable.mul_right ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖)
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (k.factorial : ℝ)⁻¹ * ‖M ^ k‖
      ≤ (k.factorial : ℝ)⁻¹ * (‖M‖ ^ k * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
          mul_le_mul_of_nonneg_left (norm_mat_pow_le M k) (by positivity)
    _ = ‖M‖ ^ k / (k.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
          rw [div_eq_inv_mul]; ring

private lemma summable_expTaylor_terms {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    Summable (fun k : ℕ => ‖((-1 : ℂ) ^ k / (k.factorial : ℂ)) • wordSum A B k m‖) := by
  have hbound : ∀ k : ℕ, ‖((-1 : ℂ) ^ k / (k.factorial : ℂ)) • wordSum A B k m‖ ≤
      ((k.choose m : ℝ) / (k.factorial : ℝ)) * ‖A‖ ^ (k - m) * ‖B‖ ^ m * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
    intro k
    rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    calc 1 / (k.factorial : ℝ) * ‖wordSum A B k m‖
        ≤ 1 / (k.factorial : ℝ) *
            ((k.choose m : ℝ) * ‖A‖ ^ (k - m) * ‖B‖ ^ m * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
            mul_le_mul_of_nonneg_left (norm_wordSum_le A B k m) (by positivity)
      _ = ((k.choose m : ℝ) / (k.factorial : ℝ)) * ‖A‖ ^ (k - m) * ‖B‖ ^ m *
            ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by ring
  have hsum_shift : Summable (fun j : ℕ =>
      (((j + m).choose m : ℝ) / ((j + m).factorial : ℝ)) * ‖A‖ ^ (j + m - m) * ‖B‖ ^ m *
        ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) := by
    have hsimp : (fun j : ℕ =>
        (((j + m).choose m : ℝ) / ((j + m).factorial : ℝ)) * ‖A‖ ^ (j + m - m) * ‖B‖ ^ m *
          ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) =
        fun j => (‖B‖ ^ m / (m.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) *
          (‖A‖ ^ j / (j.factorial : ℝ)) := by
      ext j
      rw [Nat.add_sub_cancel]
      have hch : ((j + m).choose m : ℝ) * (m.factorial : ℝ) * (j.factorial : ℝ) =
          ((j + m).factorial : ℝ) := by
        exact_mod_cast (by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m j)
          simpa [Nat.add_sub_cancel] using this)
      field_simp [(Nat.factorial_pos (j + m)).ne', (Nat.factorial_pos m).ne', (Nat.factorial_pos j).ne']
      linear_combination (‖A‖ ^ j * ‖B‖ ^ m * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) * hch
    rw [hsimp]
    exact (hasSum_exp_real_aux ‖A‖).summable.mul_left _
  have hsum_full : Summable (fun k : ℕ =>
      ((k.choose m : ℝ) / (k.factorial : ℝ)) * ‖A‖ ^ (k - m) * ‖B‖ ^ m *
        ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
    (summable_nat_add_iff m).mp hsum_shift
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum_full

private lemma norm_expTaylorCoeff_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    ‖expTaylorCoeff A B m‖ ≤
      (‖B‖ ^ m / (m.factorial : ℝ)) * Real.exp ‖A‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
  have hsum := summable_expTaylor_terms A B m
  have h1 : ‖expTaylorCoeff A B m‖ ≤
      ∑' k : ℕ, ‖((-1 : ℂ) ^ k / (k.factorial : ℂ)) • wordSum A B k m‖ :=
    norm_tsum_le_tsum_norm hsum
  have hbound : ∀ k : ℕ, ‖((-1 : ℂ) ^ k / (k.factorial : ℂ)) • wordSum A B k m‖ ≤
      ((k.choose m : ℝ) / (k.factorial : ℝ)) * ‖A‖ ^ (k - m) * ‖B‖ ^ m *
        ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
    intro k
    rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    calc 1 / (k.factorial : ℝ) * ‖wordSum A B k m‖
        ≤ 1 / (k.factorial : ℝ) *
            ((k.choose m : ℝ) * ‖A‖ ^ (k - m) * ‖B‖ ^ m * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
            mul_le_mul_of_nonneg_left (norm_wordSum_le A B k m) (by positivity)
      _ = ((k.choose m : ℝ) / (k.factorial : ℝ)) * ‖A‖ ^ (k - m) * ‖B‖ ^ m *
            ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by ring
  have hhas : HasSum (fun k : ℕ =>
      ((k.choose m : ℝ) / (k.factorial : ℝ)) * ‖A‖ ^ (k - m) * ‖B‖ ^ m *
        ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖)
      ((‖B‖ ^ m / (m.factorial : ℝ)) * Real.exp ‖A‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) := by
    rw [← hasSum_nat_add_iff' m]
    have hfin : ∑ k ∈ Finset.range m,
        ((k.choose m : ℝ) / (k.factorial : ℝ)) * ‖A‖ ^ (k - m) * ‖B‖ ^ m *
          ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
      simp
    rw [hfin, sub_zero]
    have hsimp : (fun j : ℕ =>
        (((j + m).choose m : ℝ) / ((j + m).factorial : ℝ)) * ‖A‖ ^ (j + m - m) * ‖B‖ ^ m *
          ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) =
        fun j => (‖B‖ ^ m / (m.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) *
          (‖A‖ ^ j / (j.factorial : ℝ)) := by
      ext j
      rw [Nat.add_sub_cancel]
      have hch : ((j + m).choose m : ℝ) * (m.factorial : ℝ) * (j.factorial : ℝ) =
          ((j + m).factorial : ℝ) := by
        exact_mod_cast (by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m j)
          simpa [Nat.add_sub_cancel] using this)
      field_simp [(Nat.factorial_pos (j + m)).ne', (Nat.factorial_pos m).ne', (Nat.factorial_pos j).ne']
      linear_combination (‖A‖ ^ j * ‖B‖ ^ m * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) * hch
    rw [hsimp]
    have hmul := (hasSum_exp_real_aux ‖A‖).mul_left
      (‖B‖ ^ m / (m.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖)
    have heq : (‖B‖ ^ m / (m.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) * Real.exp ‖A‖ =
        (‖B‖ ^ m / (m.factorial : ℝ)) * Real.exp ‖A‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by ring
    rwa [heq] at hmul
  calc ‖expTaylorCoeff A B m‖
      ≤ ∑' k : ℕ, ‖((-1 : ℂ) ^ k / (k.factorial : ℂ)) • wordSum A B k m‖ := h1
    _ ≤ ∑' k : ℕ, ((k.choose m : ℝ) / (k.factorial : ℝ)) * ‖A‖ ^ (k - m) * ‖B‖ ^ m *
          ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := hsum.tsum_le_tsum hbound hhas.summable
    _ = (‖B‖ ^ m / (m.factorial : ℝ)) * Real.exp ‖A‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ :=
          hhas.tsum_eq

private lemma hasSum_expTaylorCoeff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) :
    HasSum (fun m : ℕ => x ^ m • expTaylorCoeff A B m) (NormedSpace.exp (-A - x • B)) := by
  let g : ℕ × ℕ → Matrix (Fin n) (Fin n) ℂ :=
    fun p => (((-1 : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * x ^ p.2) • wordSum A B p.1 p.2
  have hnorm_sum : Summable (fun p : ℕ × ℕ => ‖g p‖) := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun m hm => ?_
      rw [Finset.mem_range, not_lt] at hm
      simp [g, wordSum_eq_zero_of_lt A B k m (Nat.lt_of_succ_le hm)]
    · have hrow : ∀ k : ℕ, ∑' m : ℕ, ‖g (k, m)‖ ≤
          ((‖A‖ + ‖x‖ * ‖B‖) ^ k / (k.factorial : ℝ)) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
        intro k
        rw [tsum_eq_sum (s := Finset.range (k + 1)) fun m hm => by
          rw [Finset.mem_range, not_lt] at hm
          simp [g, wordSum_eq_zero_of_lt A B k m (Nat.lt_of_succ_le hm)]]
        have hle : ∑ m ∈ Finset.range (k + 1), ‖g (k, m)‖ ≤
            (1 / (k.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) *
              ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * ‖A‖ ^ (k - m) * (‖x‖ * ‖B‖) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m _ => ?_
          dsimp [g]
          rw [norm_smul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
            Complex.norm_natCast, norm_pow, mul_pow]
          calc 1 / (k.factorial : ℝ) * ‖x‖ ^ m * ‖wordSum A B k m‖
              ≤ 1 / (k.factorial : ℝ) * ‖x‖ ^ m *
                  ((k.choose m : ℝ) * ‖A‖ ^ (k - m) * ‖B‖ ^ m * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
                  mul_le_mul_of_nonneg_left (norm_wordSum_le A B k m) (by positivity)
            _ = 1 / (k.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ *
                  ((k.choose m : ℝ) * ‖A‖ ^ (k - m) * (‖x‖ ^ m * ‖B‖ ^ m)) := by ring
        have hbin : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * ‖A‖ ^ (k - m) * (‖x‖ * ‖B‖) ^ m =
            (‖A‖ + ‖x‖ * ‖B‖) ^ k := by
          rw [add_comm ‖A‖, add_pow]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hbin] at hle
        calc ∑ m ∈ Finset.range (k + 1), ‖g (k, m)‖
            ≤ 1 / (k.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ * (‖A‖ + ‖x‖ * ‖B‖) ^ k := hle
          _ = (‖A‖ + ‖x‖ * ‖B‖) ^ k / (k.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by ring
      exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) hrow
        ((hasSum_exp_real_aux (‖A‖ + ‖x‖ * ‖B‖)).summable.mul_right _)
  have hg_sum : Summable g := hnorm_sum.of_norm
  have hcol : ∀ m : ℕ, ∑' k : ℕ, g (k, m) = x ^ m • expTaylorCoeff A B m := by
    intro m
    have h1 : HasSum (fun k : ℕ => x ^ m • (((-1 : ℂ) ^ k / (k.factorial : ℂ)) • wordSum A B k m))
        (x ^ m • expTaylorCoeff A B m) :=
      ((summable_expTaylor_terms A B m).of_norm.hasSum).const_smul (x ^ m)
    have h2 : (fun k : ℕ => x ^ m • (((-1 : ℂ) ^ k / (k.factorial : ℂ)) • wordSum A B k m)) =
        fun k => g (k, m) := by
      funext k; dsimp [g]; rw [smul_smul, mul_comm]
    rw [h2] at h1
    exact h1.tsum_eq
  have hrow_eq : ∀ k : ℕ, ∑' m : ℕ, g (k, m) = ((k.factorial : ℂ)⁻¹) • (-A - x • B) ^ k := by
    intro k
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun m hm => by
      rw [Finset.mem_range, not_lt] at hm
      simp [g, wordSum_eq_zero_of_lt A B k m (Nat.lt_of_succ_le hm)]]
    have hfactor : (-A - x • B) ^ k = (-1 : ℂ) ^ k • (A + x • B) ^ k := by
      have h1 : -A - x • B = (-1 : ℂ) • (A + x • B) := by
        rw [smul_add, neg_one_smul, neg_one_smul, sub_eq_add_neg]
      rw [h1, smul_pow]
    rw [hfactor, add_smul_pow_eq_sum_wordSum A B x k, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [g]
    rw [smul_smul, div_eq_inv_mul]
  have hsum_k : HasSum (fun k : ℕ => ∑' m : ℕ, g (k, m)) (NormedSpace.exp (-A - x • B)) := by
    simp_rw [hrow_eq]
    exact hasSum_exp_mat (-A - x • B)
  have hsum_prod : HasSum g (NormedSpace.exp (-A - x • B)) := by
    have h1 := hg_sum.hasSum
    have h2 : ∑' p : ℕ × ℕ, g p = ∑' k : ℕ, ∑' m : ℕ, g (k, m) := hg_sum.tsum_prod
    rwa [h2, hsum_k.tsum_eq] at h1
  have hswap := (hg_sum.hasSum_iff.mp hsum_prod)
  have hsum_m : Summable (fun m : ℕ => x ^ m • expTaylorCoeff A B m) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (((hasSum_exp_real_aux (‖x‖ * ‖B‖)).summable.mul_right (Real.exp ‖A‖)).mul_right ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖)
    rw [norm_smul, norm_pow]
    calc ‖x‖ ^ m * ‖expTaylorCoeff A B m‖
        ≤ ‖x‖ ^ m * ((‖B‖ ^ m / (m.factorial : ℝ)) * Real.exp ‖A‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
            mul_le_mul_of_nonneg_left (norm_expTaylorCoeff_le A B m) (pow_nonneg (norm_nonneg x) m)
      _ = (‖x‖ * ‖B‖) ^ m / (m.factorial : ℝ) * Real.exp ‖A‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
            rw [mul_pow]; ring
  rw [hsum_m.hasSum_iff]
  calc ∑' m : ℕ, x ^ m • expTaylorCoeff A B m
      = ∑' m : ℕ, ∑' k : ℕ, g (k, m) := by simp_rw [hcol]
    _ = ∑' k : ℕ, ∑' m : ℕ, g (k, m) :=
          Summable.tsum_comm (f := fun k m => g (k, m)) hg_sum
    _ = NormedSpace.exp (-A - x • B) := hsum_k.tsum_eq

private lemma expTaylorCoeff_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    expTaylorCoeff A B 0 = NormedSpace.exp (-A) := by
  have h := hasSum_expTaylorCoeff A B 0
  have htsum := h.tsum_eq
  rw [tsum_eq_single 0 (fun m hm => by simp [zero_pow hm])] at htsum
  simpa using htsum

private lemma integral_beta_nat : ∀ p q : ℕ,
    ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) ^ p * t ^ q =
      (p.factorial : ℝ) * (q.factorial : ℝ) / ((p + q + 1).factorial : ℝ)
  | 0, q => by
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => u ^ (q + 1) / ((q : ℝ) + 1)) (t ^ q) t := fun t _ =>
        ((hasDerivAt_pow (q + 1) t).div_const ((q : ℝ) + 1)).congr_deriv (by
          push_cast; field_simp [(by positivity : (0 : ℝ) < (q : ℝ) + 1).ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.pow q).intervalIntegrable _ _), one_pow, zero_pow (Nat.succ_ne_zero q),
        zero_div, sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [(Nat.factorial_pos q).ne', (by positivity : (0 : ℝ) < (q : ℝ) + 1).ne']
  | p + 1, q => by
      have hderiv_u : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => (1 - x) ^ (p + 1)) (-((p + 1 : ℝ) * (1 - t) ^ p)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        exact (h1.pow (p + 1)).congr_deriv (by push_cast; ring)
      have hderiv_v : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => x ^ (q + 1) / ((q : ℝ) + 1)) (t ^ q) t := fun t _ =>
        ((hasDerivAt_pow (q + 1) t).div_const ((q : ℝ) + 1)).congr_deriv (by
          push_cast; field_simp [(by positivity : (0 : ℝ) < (q : ℝ) + 1).ne'])
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v
        ((by fun_prop : Continuous (fun t : ℝ => -((p + 1 : ℝ) * (1 - t) ^ p))).intervalIntegrable _ _)
        ((continuous_id.pow q).intervalIntegrable _ _)
      simp only [sub_self, zero_pow (Nat.succ_ne_zero p), zero_pow (Nat.succ_ne_zero q),
        zero_mul, zero_div, mul_zero, sub_zero] at hibp
      have hpull : ∫ t in (0 : ℝ)..(1 : ℝ), -((p + 1 : ℝ) * (1 - t) ^ p) * (t ^ (q + 1) / ((q : ℝ) + 1)) =
          -((p + 1 : ℝ) / ((q : ℝ) + 1)) * ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) ^ p * t ^ (q + 1) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        ring
      rw [hpull, neg_mul, sub_neg_eq_add, zero_add] at hibp
      rw [hibp, integral_beta_nat p (q + 1)]
      have hadd : p + (q + 1) + 1 = p + 1 + q + 1 := by omega
      rw [hadd, Nat.factorial_succ p, Nat.factorial_succ q]
      push_cast
      field_simp [(Nat.factorial_pos (p + 1 + q + 1)).ne', (by positivity : (0 : ℝ) < (q : ℝ) + 1).ne']

private lemma hasSum_mul_right_mat {n : ℕ} {ι : Type*} {f : ι → Matrix (Fin n) (Fin n) ℂ}
    {S : Matrix (Fin n) (Fin n) ℂ} (hf : HasSum f S) (C : Matrix (Fin n) (Fin n) ℂ) :
    HasSum (fun i => f i * C) (S * C) := by
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M => M * C
        map_add' := fun M₁ M₂ => Matrix.add_mul M₁ M₂ C
        map_smul' := fun r M => by simp }
      ‖C‖ fun M => by simpa [mul_comm] using norm_mul_le M C
  exact L.hasSum hf

private lemma hasSum_mul_left_mat {n : ℕ} {ι : Type*} {f : ι → Matrix (Fin n) (Fin n) ℂ}
    {S : Matrix (Fin n) (Fin n) ℂ} (C : Matrix (Fin n) (Fin n) ℂ) (hf : HasSum f S) :
    HasSum (fun i => C * f i) (C * S) := by
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M => C * M
        map_add' := fun M₁ M₂ => Matrix.mul_add C M₁ M₂
        map_smul' := fun r M => by simp }
      ‖C‖ fun M => norm_mul_le C M
  exact L.hasSum hf

private lemma hasSum_prod_mul_mat {n : ℕ} {u v : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {U V : Matrix (Fin n) (Fin n) ℂ}
    (hu : HasSum u U) (hv : HasSum v V)
    (hu_norm : Summable (fun p => ‖u p‖)) (hv_norm : Summable (fun q => ‖v q‖)) :
    HasSum (fun p : ℕ × ℕ => u p.1 * v p.2) (U * V) := by
  have hprod_sum : Summable (fun p : ℕ × ℕ => u p.1 * v p.2) :=
    summable_mul_of_summable_norm hu_norm hv_norm
  rw [hprod_sum.hasSum_iff, hprod_sum.tsum_prod]
  have hinner : ∀ p : ℕ, ∑' q : ℕ, u p * v q = u p * V :=
    fun p => (hasSum_mul_left_mat (u p) hv).tsum_eq
  simp_rw [hinner]
  exact (hasSum_mul_right_mat hu V).tsum_eq

private lemma hasSum_duhamel_integrand {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    HasSum (fun p : ℕ × ℕ =>
      ((((-(1 - t) : ℝ) : ℂ) ^ p.1 / (p.1.factorial : ℂ)) *
        (((-t : ℝ) : ℂ) ^ p.2 / (p.2.factorial : ℂ))) • (A ^ p.1 * B * A ^ p.2))
      (NormedSpace.exp (-((1 - t : ℝ) : ℂ) • A) * B * NormedSpace.exp (-((t : ℝ) : ℂ) • A)) := by
  let u : ℕ → Matrix (Fin n) (Fin n) ℂ :=
    fun p => (((-(1 - t) : ℝ) : ℂ) ^ p / (p.factorial : ℂ)) • A ^ p * B
  let v : ℕ → Matrix (Fin n) (Fin n) ℂ :=
    fun q => (((-t : ℝ) : ℂ) ^ q / (q.factorial : ℂ)) • A ^ q
  have h1 : HasSum (fun p : ℕ => (((-(1 - t) : ℝ) : ℂ) ^ p / (p.factorial : ℂ)) • A ^ p)
      (NormedSpace.exp (-((1 - t : ℝ) : ℂ) • A)) := by
    have h := hasSum_exp_mat (-((1 - t : ℝ) : ℂ) • A)
    have hfun : (fun p : ℕ => ((p.factorial : ℂ)⁻¹) • (-((1 - t : ℝ) : ℂ) • A) ^ p) =
        fun p : ℕ => (((-(1 - t) : ℝ) : ℂ) ^ p / (p.factorial : ℂ)) • A ^ p := by
      funext p
      rw [smul_pow, smul_smul, Complex.ofReal_neg, div_eq_inv_mul]
    rwa [hfun] at h
  have h1B : HasSum u (NormedSpace.exp (-((1 - t : ℝ) : ℂ) • A) * B) :=
    hasSum_mul_right_mat h1 B
  have h2 : HasSum v (NormedSpace.exp (-((t : ℝ) : ℂ) • A)) := by
    have h := hasSum_exp_mat (-((t : ℝ) : ℂ) • A)
    have hfun : (fun q : ℕ => ((q.factorial : ℂ)⁻¹) • (-((t : ℝ) : ℂ) • A) ^ q) = v := by
      funext q
      dsimp [v]
      rw [smul_pow, smul_smul, Complex.ofReal_neg, div_eq_inv_mul]
    rwa [hfun] at h
  have hu_dom : Summable (fun p : ℕ =>
      (|1 - t| * ‖A‖) ^ p / (p.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ * ‖B‖) :=
    (((hasSum_exp_real_aux (|1 - t| * ‖A‖)).summable.mul_right
      ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖).mul_right ‖B‖)
  have hu_le : ∀ p : ℕ, ‖u p‖ ≤
      (|1 - t| * ‖A‖) ^ p / (p.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ * ‖B‖ := by
    intro p
    dsimp [u]
    have hstep : ‖(((-(1 - t) : ℝ) : ℂ) ^ p / (p.factorial : ℂ)) • A ^ p‖ ≤
        (|1 - t| * ‖A‖) ^ p / (p.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
      rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        Complex.norm_natCast, mul_pow]
      calc |1 - t| ^ p / (p.factorial : ℝ) * ‖A ^ p‖
          ≤ |1 - t| ^ p / (p.factorial : ℝ) * (‖A‖ ^ p * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
              mul_le_mul_of_nonneg_left (norm_mat_pow_le A p) (by positivity)
        _ = |1 - t| ^ p * ‖A‖ ^ p / (p.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by ring
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hstep (norm_nonneg B))
  have hu_norm : Summable (fun p : ℕ => ‖u p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu_le hu_dom
  have hv_dom : Summable (fun q : ℕ =>
      (|t| * ‖A‖) ^ q / (q.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
    (hasSum_exp_real_aux (|t| * ‖A‖)).summable.mul_right ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖
  have hv_le : ∀ q : ℕ, ‖v q‖ ≤
      (|t| * ‖A‖) ^ q / (q.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
    intro q
    dsimp [v]
    rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      Complex.norm_natCast, mul_pow]
    calc |t| ^ q / (q.factorial : ℝ) * ‖A ^ q‖
        ≤ |t| ^ q / (q.factorial : ℝ) * (‖A‖ ^ q * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
            mul_le_mul_of_nonneg_left (norm_mat_pow_le A q) (by positivity)
      _ = |t| ^ q * ‖A‖ ^ q / (q.factorial : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by ring
  have hv_norm : Summable (fun q : ℕ => ‖v q‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hv_le hv_dom
  have hprod : HasSum (fun p : ℕ × ℕ => u p.1 * v p.2)
      (NormedSpace.exp (-((1 - t : ℝ) : ℂ) • A) * B * NormedSpace.exp (-((t : ℝ) : ℂ) • A)) :=
    hasSum_prod_mul_mat h1B h2 hu_norm hv_norm
  have hfun_prod : (fun p : ℕ × ℕ => u p.1 * v p.2) =
      fun p : ℕ × ℕ =>
        ((((-(1 - t) : ℝ) : ℂ) ^ p.1 / (p.1.factorial : ℂ)) *
          (((-t : ℝ) : ℂ) ^ p.2 / (p.2.factorial : ℂ))) • (A ^ p.1 * B * A ^ p.2) := by
    funext p
    dsimp [u, v]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  rwa [hfun_prod] at hprod

private lemma expTaylorCoeff_one {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    expTaylorCoeff A B 1 =
      -(∫ t in (0 : ℝ)..(1 : ℝ),
        NormedSpace.exp (-((1 - t : ℝ) : ℂ) • A) * B * NormedSpace.exp (-((t : ℝ) : ℂ) • A)) := by
  let bound : ℕ × ℕ → ℝ := fun p =>
    (‖A‖ ^ p.1 / (p.1.factorial : ℝ)) * (‖A‖ ^ p.2 / (p.2.factorial : ℝ)) *
      (‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ * ‖B‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖)
  have hbound_sum : Summable bound := by
    have h1 := (hasSum_exp_real_aux ‖A‖).summable
    exact (h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)).mul_right _
  have hdom : HasSum
      (fun p : ℕ × ℕ => ∫ t in (0 : ℝ)..(1 : ℝ),
        ((((-(1 - t) : ℝ) : ℂ) ^ p.1 / (p.1.factorial : ℂ)) *
          (((-t : ℝ) : ℂ) ^ p.2 / (p.2.factorial : ℂ))) • (A ^ p.1 * B * A ^ p.2))
      (∫ t in (0 : ℝ)..(1 : ℝ),
        NormedSpace.exp (-((1 - t : ℝ) : ℂ) • A) * B * NormedSpace.exp (-((t : ℝ) : ℂ) • A)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun p _ => bound p)
      (fun p => (by fun_prop : Continuous (fun t : ℝ =>
        ((((-(1 - t) : ℝ) : ℂ) ^ p.1 / (p.1.factorial : ℂ)) *
          (((-t : ℝ) : ℂ) ^ p.2 / (p.2.factorial : ℂ))) • (A ^ p.1 * B * A ^ p.2))).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun t ht => ?_)
      (Filter.Eventually.of_forall fun _ _ => hbound_sum)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ => hasSum_duhamel_integrand A B t)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    rw [norm_smul, norm_mul, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0, Complex.norm_natCast,
      Complex.norm_natCast]
    have h1t : (1 - t) ^ p.1 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have htp : t ^ p.2 ≤ 1 := pow_le_one₀ ht0 ht1
    have hmat : ‖A ^ p.1 * B * A ^ p.2‖ ≤
        ‖A‖ ^ p.1 * ‖A‖ ^ p.2 * (‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ * ‖B‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) := by
      calc ‖A ^ p.1 * B * A ^ p.2‖
          ≤ ‖A ^ p.1 * B‖ * ‖A ^ p.2‖ := norm_mul_le _ _
        _ ≤ (‖A ^ p.1‖ * ‖B‖) * ‖A ^ p.2‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ((‖A‖ ^ p.1 * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) * ‖B‖) *
              (‖A‖ ^ p.2 * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (norm_mat_pow_le A p.1) (norm_nonneg B))
                (norm_mat_pow_le A p.2) (norm_nonneg _) (by positivity)
        _ = ‖A‖ ^ p.1 * ‖A‖ ^ p.2 *
              (‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ * ‖B‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) := by ring
    dsimp [bound]
    calc (1 - t) ^ p.1 / (p.1.factorial : ℝ) * (t ^ p.2 / (p.2.factorial : ℝ)) * ‖A ^ p.1 * B * A ^ p.2‖
        ≤ (1 / (p.1.factorial : ℝ)) * (1 / (p.2.factorial : ℝ)) *
            (‖A‖ ^ p.1 * ‖A‖ ^ p.2 *
              (‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ * ‖B‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖)) := by
            gcongr
      _ = ‖A‖ ^ p.1 / (p.1.factorial : ℝ) * (‖A‖ ^ p.2 / (p.2.factorial : ℝ)) *
            (‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ * ‖B‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) := by ring
  have hterm_val : ∀ p : ℕ × ℕ,
      -(∫ t in (0 : ℝ)..(1 : ℝ),
        ((((-(1 - t) : ℝ) : ℂ) ^ p.1 / (p.1.factorial : ℂ)) *
          (((-t : ℝ) : ℂ) ^ p.2 / (p.2.factorial : ℂ))) • (A ^ p.1 * B * A ^ p.2)) =
      (((-1 : ℂ) ^ (p.1 + p.2 + 1) / ((p.1 + p.2 + 1).factorial : ℂ)) • (A ^ p.1 * B * A ^ p.2)) := by
    intro ⟨p, q⟩
    rw [intervalIntegral.integral_smul_const]
    have hsc : ∫ t in (0 : ℝ)..(1 : ℝ),
        (((-(1 - t) : ℝ) : ℂ) ^ p / (p.factorial : ℂ)) * (((-t : ℝ) : ℂ) ^ q / (q.factorial : ℂ)) =
        ((-1 : ℂ) ^ (p + q) / ((p.factorial : ℂ) * (q.factorial : ℂ))) *
          ((∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) ^ p * t ^ q : ℝ) : ℂ) := by
      have h1 : (fun t : ℝ => (((-(1 - t) : ℝ) : ℂ) ^ p / (p.factorial : ℂ)) *
          (((-t : ℝ) : ℂ) ^ q / (q.factorial : ℂ))) =
          fun t : ℝ => ((-1 : ℂ) ^ (p + q) / ((p.factorial : ℂ) * (q.factorial : ℂ))) *
            (((1 - t) ^ p * t ^ q : ℝ) : ℂ) := by
        ext t
        have ha : ((-(1 - t) : ℝ) : ℂ) ^ p = (-1 : ℂ) ^ p * ((1 - t : ℝ) : ℂ) ^ p := by
          rw [Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow]
        have hb : ((-t : ℝ) : ℂ) ^ q = (-1 : ℂ) ^ q * (t : ℂ) ^ q := by
          rw [Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow]
        rw [ha, hb, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, pow_add]
        ring
      rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [hsc, integral_beta_nat p q, ← neg_smul]
    congr 1
    push_cast
    rw [pow_succ]
    have hpne : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hqne : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hpqne : (((p + q + 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + q + 1))
    field_simp [hpne, hqne, hpqne]
  have hneg := hdom.neg
  have hneg' : HasSum
      (fun p : ℕ × ℕ => (((-1 : ℂ) ^ (p.1 + p.2 + 1) / ((p.1 + p.2 + 1).factorial : ℂ)) •
        (A ^ p.1 * B * A ^ p.2)))
      (-(∫ t in (0 : ℝ)..(1 : ℝ),
        NormedSpace.exp (-((1 - t : ℝ) : ℂ) • A) * B * NormedSpace.exp (-((t : ℝ) : ℂ) • A))) :=
    hneg.congr_fun fun p => (hterm_val p).symm
  have hsum_coeff : HasSum
      (fun k : ℕ => (((-1 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) • wordSum A B (k + 1) 1))
      (expTaylorCoeff A B 1) := by
    have h0 : HasSum (fun k : ℕ => (((-1 : ℂ) ^ k / (k.factorial : ℂ)) • wordSum A B k 1))
        (expTaylorCoeff A B 1) := (summable_expTaylor_terms A B 1).of_norm.hasSum
    rw [← hasSum_nat_add_iff' 1] at h0
    simpa [wordSum] using h0
  let e_all : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨k, j⟩ => (k - j.val, j.val)
      invFun := fun ⟨p, q⟩ => ⟨p + q, ⟨q, Nat.lt_succ_of_le (Nat.le_add_left q p)⟩⟩
      left_inv := fun ⟨k, ⟨j, hj⟩⟩ => by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp hj
        have hsum : k - j + j = k := Nat.sub_add_cancel hjk
        exact Sigma.ext hsum ((Fin.heq_ext_iff (congrArg (· + 1) hsum)).mpr rfl)
      right_inv := fun ⟨p, q⟩ => by simp }
  have hsum_sigma : Summable (fun s : Σ k : ℕ, Fin (k + 1) =>
      (((-1 : ℂ) ^ ((e_all s).1 + (e_all s).2 + 1) / (((e_all s).1 + (e_all s).2 + 1).factorial : ℂ)) •
        (A ^ (e_all s).1 * B * A ^ (e_all s).2))) :=
    hneg'.summable.comp_injective e_all.injective
  have htsum_eq : expTaylorCoeff A B 1 =
      -(∫ t in (0 : ℝ)..(1 : ℝ),
        NormedSpace.exp (-((1 - t : ℝ) : ℂ) • A) * B * NormedSpace.exp (-((t : ℝ) : ℂ) • A)) := by
    rw [← hsum_coeff.tsum_eq, ← hneg'.tsum_eq, ← e_all.tsum_eq, hsum_sigma.tsum_sigma]
    congr 1; funext k
    rw [tsum_fintype, wordSum_one_right A B k, Finset.smul_sum]
    simp only [e_all, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => (((-1 : ℂ) ^ ((k - j) + j + 1) / (((k - j) + j + 1).factorial : ℂ)) •
        (A ^ (k - j) * B * A ^ j)))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hkj : k - j + j = k := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [hkj]
  exact htsum_eq

private lemma integral_Ioc_zero_one_cpow {w : ℂ} (hw : 0 < w.re) :
    ∫ x in Set.Ioc (0 : ℝ) 1, (x : ℂ) ^ (w - 1) = w⁻¹ := by
  have hw_ne : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ w / w) ((x : ℂ) ^ (w - 1)) x := by
    intro x hx
    have hcp := hasDerivAt_ofReal_cpow_const' (r := w - 1) hx.1.ne' (by
      intro h; exact hw_ne (by linear_combination h))
    simpa [sub_add_cancel] using hcp
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ w / w) (Set.Icc 0 1) := by
    refine ContinuousOn.div_const ?_ w
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [ContinuousWithinAt]
      have hlim : Filter.Tendsto (fun x : ℝ => (x : ℂ) ^ w) (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have heq : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖(x : ℂ) ^ w‖ = x ^ w.re := by
          intro x hx
          rcases eq_or_lt_of_le hx.1 with rfl | hpos
          · simp [Complex.zero_cpow hw_ne, Real.zero_rpow hw.ne']
          · exact norm_cpow_ofReal_pos hpos w
        refine Filter.Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => (heq x hx).symm) ?_
        have hcr : ContinuousWithinAt (fun x : ℝ => x ^ w.re) (Set.Icc 0 1) 0 :=
          (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hw.le).continuousWithinAt
            ⟨le_rfl, zero_le_one⟩
        rw [ContinuousWithinAt, Real.zero_rpow hw.ne'] at hcr
        exact hcr
      simpa [Complex.zero_cpow hw_ne] using hlim
    · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hpos)).continuousWithinAt
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (w - 1)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hmeas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (w - 1)) (volume.restrict (Set.Ioc 0 1)) := by
      have hcont' : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (w - 1)) (Set.Ioc 0 1) :=
        ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun x hx =>
          Complex.ofReal_mem_slitPlane.mpr hx.1
      exact hcont'.aestronglyMeasurable measurableSet_Ioc
    have hdom : IntegrableOn (fun x : ℝ => x ^ (w.re - 1)) (Set.Ioc (0 : ℝ) 1) volume :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < w.re - 1) |>.1
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_cpow_ofReal_pos hx.1, Complex.sub_re, Complex.one_re]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp [Complex.zero_cpow hw_ne]

private lemma matrixGammaExt_eq_matrixGamma {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hB : IsStrictlyAccretive B c) {s : ℂ} (hs : 0 < s.re) :
    matrixGammaExt A B s = matrixGamma A B s := by
  have hint_all := integrableOn_matrixGamma_mat A B hB hs
  have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases h1 : x ≤ 1; exact Or.inl ⟨hx, h1⟩; exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hx, _⟩ | hx); exact hx; linarith
  have hsplit : matrixGamma A B s =
      (∫ x in Set.Ioc (0 : ℝ) 1, ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)) +
      (∫ x in Set.Ioi (1 : ℝ), ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)) := by
    rw [matrixGamma, hsplit_set]
    exact MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2)
      measurableSet_Ioi (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one))
  rw [matrixGammaExt, hsplit]
  congr 1
  have hdom : HasSum
      (fun m : ℕ => ∫ x in Set.Ioc (0 : ℝ) 1, ((x : ℂ) ^ (s + (m : ℂ) - 1)) • expTaylorCoeff A B m)
      (∫ x in Set.Ioc (0 : ℝ) 1, ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)) := by
    let coeff : ℕ → ℝ := fun m =>
      (‖B‖ ^ m / (m.factorial : ℝ)) * Real.exp ‖A‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖
    have hcoeff_sum : Summable coeff :=
      ((hasSum_exp_real_aux ‖B‖).summable.mul_right _).mul_right _
    have hbound_int : IntegrableOn (fun x : ℝ => ∑' m : ℕ, x ^ (s.re - 1) * coeff m)
        (Set.Ioc (0 : ℝ) 1) volume := by
      have heq : (fun x : ℝ => ∑' m : ℕ, x ^ (s.re - 1) * coeff m) =
          fun x => (∑' m : ℕ, coeff m) * x ^ (s.re - 1) := by
        ext x; rw [tsum_mul_left, mul_comm]
      rw [heq]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)).1.const_mul _
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun m x => x ^ (s.re - 1) * coeff m)
      (fun m => by
        have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) ^ (s + (m : ℂ) - 1)) • expTaylorCoeff A B m)
            (Set.Ioc (0 : ℝ) 1) :=
          (ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun x hx =>
            Complex.ofReal_mem_slitPlane.mpr hx.1).smul continuousOn_const
        exact hcont.aestronglyMeasurable measurableSet_Ioc)
      (fun m => ?_)
      (Filter.Eventually.of_forall fun x => hcoeff_sum.mul_left _)
      hbound_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [norm_smul, norm_cpow_ofReal_pos hx.1]
      have hre : (s + (m : ℂ) - 1).re = s.re - 1 + (m : ℝ) := by simp; ring
      rw [hre, Real.rpow_add hx.1, Real.rpow_natCast]
      have hxm : x ^ m ≤ 1 := pow_le_one₀ hx.1.le hx.2
      have hx_nn : 0 ≤ x ^ (s.re - 1) := Real.rpow_nonneg hx.1.le _
      have hcoeff : ‖expTaylorCoeff A B m‖ ≤ coeff m := norm_expTaylorCoeff_le A B m
      calc x ^ (s.re - 1) * x ^ m * ‖expTaylorCoeff A B m‖
          ≤ x ^ (s.re - 1) * 1 * coeff m :=
            mul_le_mul (mul_le_mul_of_nonneg_left hxm hx_nn) hcoeff (norm_nonneg _) (by positivity)
        _ = x ^ (s.re - 1) * coeff m := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h1 := (hasSum_expTaylorCoeff A B (x : ℂ)).const_smul ((x : ℂ) ^ (s - 1))
      refine h1.congr_fun fun m => ?_
      rw [smul_smul]
      congr 1
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.1.ne')]
      congr 1; ring
  have hterm : ∀ m : ℕ,
      ∫ x in Set.Ioc (0 : ℝ) 1, ((x : ℂ) ^ (s + (m : ℂ) - 1)) • expTaylorCoeff A B m =
        ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m := by
    intro m
    rw [integral_smul_const, integral_Ioc_zero_one_cpow (by simp; linarith)]
  exact (hdom.congr_fun fun m => (hterm m).symm).tsum_eq

private lemma differentiableOn_punctured_series {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (m₀ : ℕ) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∑' m : ℕ, if m = m₀ then 0 else ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m)
      (Metric.ball (-(m₀ : ℂ)) (1 / 2)) := by
  let coeff : ℕ → ℝ := fun m =>
    2 * ((‖B‖ ^ m / (m.factorial : ℝ)) * Real.exp ‖A‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖)
  have hcoeff_sum : Summable coeff :=
    (((hasSum_exp_real_aux ‖B‖).summable.mul_right _).mul_right _).mul_left 2
  refine Complex.differentiableOn_tsum_of_summable_norm hcoeff_sum (fun m => ?_) Metric.isOpen_ball
    (fun m s hs => ?_)
  · by_cases hm : m = m₀
    · simp only [hm, ↓reduceIte]; exact differentiableOn_const 0
    · simp only [hm, ↓reduceIte]
      refine DifferentiableOn.fun_smul ?_ (differentiableOn_const _)
      refine DifferentiableOn.fun_inv (differentiableOn_id.fun_add (differentiableOn_const _)) fun s hs => ?_
      have hdist : ‖s - (-(m₀ : ℂ))‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      have hge : (1 : ℝ) ≤ ‖(m : ℂ) - (m₀ : ℂ)‖ := by
        have h1 : (m : ℂ) - (m₀ : ℂ) = (((m : ℤ) - (m₀ : ℤ) : ℤ) : ℂ) := by push_cast; ring
        rw [h1, Complex.norm_intCast]
        have hne : (m : ℤ) - (m₀ : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm)
        have hge1 : (1 : ℤ) ≤ |(m : ℤ) - (m₀ : ℤ)| := Int.one_le_abs hne
        exact_mod_cast hge1
      intro hzero
      have h1 : s - (-(m₀ : ℂ)) = -((m : ℂ) - (m₀ : ℂ)) := by linear_combination hzero
      rw [h1, norm_neg] at hdist
      linarith
  · by_cases hm : m = m₀
    · simp only [hm, ↓reduceIte, norm_zero]
      dsimp [coeff]; positivity
    · simp only [hm, ↓reduceIte, norm_smul, norm_inv]
      have hdist : ‖s - (-(m₀ : ℂ))‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      have hge : (1 : ℝ) ≤ ‖(m : ℂ) - (m₀ : ℂ)‖ := by
        have h1 : (m : ℂ) - (m₀ : ℂ) = (((m : ℤ) - (m₀ : ℤ) : ℤ) : ℂ) := by push_cast; ring
        rw [h1, Complex.norm_intCast]
        have hne : (m : ℤ) - (m₀ : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm)
        have hge1 : (1 : ℤ) ≤ |(m : ℤ) - (m₀ : ℤ)| := Int.one_le_abs hne
        exact_mod_cast hge1
      have hlow : (1 : ℝ) / 2 ≤ ‖s + (m : ℂ)‖ := by
        have htri := norm_sub_norm_le ((m : ℂ) - (m₀ : ℂ)) (-(s - (-(m₀ : ℂ))))
        have heq : (m : ℂ) - (m₀ : ℂ) - -(s - (-(m₀ : ℂ))) = s + (m : ℂ) := by ring
        rw [heq, norm_neg] at htri
        linarith
      have hinv : ‖s + (m : ℂ)‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      calc ‖s + (m : ℂ)‖⁻¹ * ‖expTaylorCoeff A B m‖
          ≤ 2 * ((‖B‖ ^ m / (m.factorial : ℝ)) * Real.exp ‖A‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) :=
            mul_le_mul hinv (norm_expTaylorCoeff_le A B m) (norm_nonneg _) (by norm_num)

private lemma differentiableOn_matrixGammaExt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hB : IsStrictlyAccretive B c) :
    DifferentiableOn ℂ (matrixGammaExt A B) {s : ℂ | ∀ m : ℕ, s ≠ -(m : ℂ)} := by
  intro s₀ hs₀
  have htail : DifferentiableWithinAt ℂ
      (fun s : ℂ => ∫ x in Set.Ioi (1 : ℝ), ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B))
      {s : ℂ | ∀ m : ℕ, s ≠ -(m : ℂ)} s₀ :=
    (differentiable_tailIntegral A B hB s₀).differentiableWithinAt
  have hseries : DifferentiableAt ℂ (fun s : ℂ => ∑' m : ℕ, ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m) s₀ := by
    let N : ℕ := Nat.ceil ‖s₀‖ + 2
    let δ : ℝ := min (1 / 2) (Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin N => ‖s₀ + (j.val : ℂ)‖) / 2)
    have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N => ‖s₀ + (j.val : ℂ)‖) := by
      rw [Finset.lt_inf'_iff]
      intro j _
      rw [norm_pos_iff]
      intro h0
      exact hs₀ j.val (eq_neg_of_add_eq_zero_left h0)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    let coeff : ℕ → ℝ := fun m =>
      δ⁻¹ * ((‖B‖ ^ m / (m.factorial : ℝ)) * Real.exp ‖A‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖)
    have hcoeff_sum : Summable coeff :=
      (((hasSum_exp_real_aux ‖B‖).summable.mul_right _).mul_right _).mul_left _
    have hball : DifferentiableOn ℂ
        (fun s : ℂ => ∑' m : ℕ, ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m)
        (Metric.ball s₀ δ) := by
      have hlow : ∀ m : ℕ, ∀ s ∈ Metric.ball s₀ δ, δ ≤ ‖s + (m : ℂ)‖ := by
        intro m s hs
        have hdist : ‖s - s₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        by_cases hm : m < N
        · have hle : 2 * δ ≤ ‖s₀ + (m : ℂ)‖ := by
            have h1 : δ ≤ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N => ‖s₀ + (j.val : ℂ)‖) / 2 :=
              min_le_right _ _
            have h2 : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N => ‖s₀ + (j.val : ℂ)‖) ≤
                ‖s₀ + (m : ℂ)‖ :=
              Finset.inf'_le (f := fun j : Fin N => ‖s₀ + (j.val : ℂ)‖) (Finset.mem_univ ⟨m, hm⟩)
            linarith
          have htri := norm_sub_norm_le (s₀ + (m : ℂ)) (-(s - s₀))
          have heq : s₀ + (m : ℂ) - -(s - s₀) = s + (m : ℂ) := by ring
          rw [heq, norm_neg] at htri
          linarith
        · have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (not_lt.mp hm)
          have hN : ‖s₀‖ + 2 ≤ (N : ℝ) := by
            dsimp [N]; push_cast; linarith [Nat.le_ceil ‖s₀‖]
          have htri := norm_sub_norm_le (m : ℂ) (-s)
          rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_natCast] at htri
          have hs_norm : ‖s‖ ≤ ‖s₀‖ + δ := by
            have := norm_sub_norm_le s s₀
            linarith
          have hδ12 : δ ≤ 1 / 2 := min_le_left _ _
          linarith
      refine Complex.differentiableOn_tsum_of_summable_norm hcoeff_sum (fun m => ?_) Metric.isOpen_ball
        (fun m s hs => ?_)
      · refine DifferentiableOn.fun_smul ?_ (differentiableOn_const _)
        refine DifferentiableOn.fun_inv (differentiableOn_id.fun_add (differentiableOn_const _)) fun s hs => ?_
        have h1 := hlow m s hs
        intro h0; rw [h0, norm_zero] at h1; linarith
      · rw [norm_smul, norm_inv]
        have hinv : ‖s + (m : ℂ)‖⁻¹ ≤ δ⁻¹ :=
          inv_anti₀ hδ (hlow m s hs)
        exact mul_le_mul hinv (norm_expTaylorCoeff_le A B m) (norm_nonneg _) (by positivity)
    exact hball.differentiableAt (Metric.ball_mem_nhds s₀ hδ)
  exact hseries.differentiableWithinAt.add htail

private lemma tendsto_residue_matrixGammaExt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hB : IsStrictlyAccretive B c) (m₀ : ℕ) :
    Filter.Tendsto (fun s : ℂ => (s + (m₀ : ℂ)) • matrixGammaExt A B s)
      (nhdsWithin (-(m₀ : ℂ)) {-(m₀ : ℂ)}ᶜ) (nhds (expTaylorCoeff A B m₀)) := by
  let rest : ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun s => ∑' m : ℕ, if m = m₀ then 0 else ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m
  let tail : ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun s => ∫ x in Set.Ioi (1 : ℝ), ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)
  have hrest_cont : ContinuousAt rest (-(m₀ : ℂ)) :=
    ((differentiableOn_punctured_series A B m₀).differentiableAt
      (Metric.ball_mem_nhds _ (by norm_num))).continuousAt
  have htail_cont : ContinuousAt tail (-(m₀ : ℂ)) :=
    (differentiable_tailIntegral A B hB (-(m₀ : ℂ))).continuousAt
  have hev : ∀ᶠ s in nhdsWithin (-(m₀ : ℂ)) {-(m₀ : ℂ)}ᶜ,
      (s + (m₀ : ℂ)) • matrixGammaExt A B s =
        expTaylorCoeff A B m₀ + (s + (m₀ : ℂ)) • (rest s + tail s) := by
    have hmem : {-(m₀ : ℂ)}ᶜ ∩ Metric.ball (-(m₀ : ℂ)) (1 / 2) ∈
        nhdsWithin (-(m₀ : ℂ)) {-(m₀ : ℂ)}ᶜ :=
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (-(m₀ : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hmem] with s ⟨hs_ne, hs_ball⟩
    have hsm_ne : s + (m₀ : ℂ) ≠ 0 := by
      intro h0
      exact hs_ne (Set.mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_left h0))
    have hsum_rest : Summable (fun m : ℕ =>
        if m = m₀ then (0 : Matrix (Fin n) (Fin n) ℂ) else ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        ((((hasSum_exp_real_aux ‖B‖).summable.mul_right (Real.exp ‖A‖)).mul_right
          ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖).mul_left (2 : ℝ))
      by_cases hm : m = m₀
      · simp only [hm, ↓reduceIte, norm_zero]; positivity
      · simp only [hm, ↓reduceIte, norm_smul, norm_inv]
        have hdist : ‖s - (-(m₀ : ℂ))‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs_ball
        have hge : (1 : ℝ) ≤ ‖(m : ℂ) - (m₀ : ℂ)‖ := by
          have h1 : (m : ℂ) - (m₀ : ℂ) = (((m : ℤ) - (m₀ : ℤ) : ℤ) : ℂ) := by push_cast; ring
          rw [h1, Complex.norm_intCast]
          have hne : (m : ℤ) - (m₀ : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm)
          exact_mod_cast (Int.one_le_abs hne)
        have hlow : (1 : ℝ) / 2 ≤ ‖s + (m : ℂ)‖ := by
          have htri := norm_sub_norm_le ((m : ℂ) - (m₀ : ℂ)) (-(s - (-(m₀ : ℂ))))
          have heq : (m : ℂ) - (m₀ : ℂ) - -(s - (-(m₀ : ℂ))) = s + (m : ℂ) := by ring
          rw [heq, norm_neg] at htri; linarith
        have hinv : ‖s + (m : ℂ)‖⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        exact mul_le_mul hinv (norm_expTaylorCoeff_le A B m) (norm_nonneg _) (by norm_num)
    have hsplit_sum : (∑' m : ℕ, ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m) =
        ((s + (m₀ : ℂ))⁻¹) • expTaylorCoeff A B m₀ + rest s := by
      have hsingle : HasSum (fun m : ℕ =>
          if m = m₀ then ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m else 0)
          (((s + (m₀ : ℂ))⁻¹) • expTaylorCoeff A B m₀) := by
        refine (hasSum_ite_eq m₀ (((s + (m₀ : ℂ))⁻¹) • expTaylorCoeff A B m₀)).congr_fun fun m => ?_
        by_cases hm : m = m₀
        · subst hm; simp
        · simp [hm]
      have hadd := hsingle.add hsum_rest.hasSum
      have hfun : (fun m : ℕ =>
          (if m = m₀ then ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m else 0) +
          (if m = m₀ then 0 else ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m)) =
          fun m : ℕ => ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m := by
        ext m; split_ifs <;> simp
      rw [hfun] at hadd
      exact hadd.tsum_eq
    rw [matrixGammaExt, hsplit_sum, add_assoc, smul_add, smul_smul, mul_inv_cancel₀ hsm_ne, one_smul]
  refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have hlim0 : Filter.Tendsto (fun s : ℂ => (s + (m₀ : ℂ)) • (rest s + tail s))
      (nhdsWithin (-(m₀ : ℂ)) {-(m₀ : ℂ)}ᶜ) (nhds 0) := by
    have h1 : Filter.Tendsto (fun s : ℂ => s + (m₀ : ℂ))
        (nhdsWithin (-(m₀ : ℂ)) {-(m₀ : ℂ)}ᶜ) (nhds 0) := by
      have hc : Continuous (fun s : ℂ => s + (m₀ : ℂ)) := continuous_id.add continuous_const
      simpa using (hc.continuousAt (x := -(m₀ : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {-(m₀ : ℂ)}ᶜ))
    have h2 : Filter.Tendsto (fun s : ℂ => rest s + tail s)
        (nhdsWithin (-(m₀ : ℂ)) {-(m₀ : ℂ)}ᶜ) (nhds (rest (-(m₀ : ℂ)) + tail (-(m₀ : ℂ)))) :=
      (hrest_cont.add htail_cont).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1.smul h2
  simpa using tendsto_const_nhds.add hlim0

private lemma part3 (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (hB : IsStrictlyAccretive B c) :
    (∀ s : ℂ, 0 < s.re → matrixGammaExt A B s = matrixGamma A B s) ∧
    DifferentiableOn ℂ (matrixGammaExt A B) {s : ℂ | ∀ m : ℕ, s ≠ -(m : ℂ)} ∧
    (∀ m : ℕ, Filter.Tendsto (fun s : ℂ => (s + (m : ℂ)) • matrixGammaExt A B s)
      (nhdsWithin (-(m : ℂ)) {-(m : ℂ)}ᶜ) (nhds (expTaylorCoeff A B m))) ∧
    expTaylorCoeff A B 0 = NormedSpace.exp (-A) ∧
    expTaylorCoeff A B 1 =
      -(∫ t in (0 : ℝ)..(1 : ℝ),
        NormedSpace.exp (-((1 - t : ℝ) : ℂ) • A) * B * NormedSpace.exp (-((t : ℝ) : ℂ) • A)) :=
  ⟨fun _ hs => matrixGammaExt_eq_matrixGamma A B hB hs,
    differentiableOn_matrixGammaExt A B hB,
    tendsto_residue_matrixGammaExt A B hB,
    expTaylorCoeff_zero A B,
    expTaylorCoeff_one A B⟩

/-! ### Section 4 & 5: Explicit `2 × 2` non-commuting closed form and strict defect -/

private lemma isStrictlyAccretive_diagB {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    IsStrictlyAccretive (diagB lam mu) (min lam mu) := by
  refine ⟨lt_min hlam hmu, fun v => ?_⟩
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    Complex.add_re]
  have h0 : (Matrix.toEuclideanLin (diagB lam mu) v) 0 = (lam : ℂ) * v 0 := by
    rw [Matrix.toLpLin_apply]
    change ∑ j : Fin 2, diagB lam mu 0 j * v j = _
    simp [Fin.sum_univ_two, diagB]
  have h1 : (Matrix.toEuclideanLin (diagB lam mu) v) 1 = (mu : ℂ) * v 1 := by
    rw [Matrix.toLpLin_apply]
    change ∑ j : Fin 2, diagB lam mu 1 j * v j = _
    simp [Fin.sum_univ_two, diagB]
  rw [h0, h1]
  have hre0 : (@inner ℂ _ _ (v 0) ((lam : ℂ) * v 0)).re = lam * ‖v 0‖ ^ 2 := by
    rw [RCLike.inner_apply, show (lam : ℂ) * v 0 * starRingEnd ℂ (v 0) =
      (lam : ℂ) * ((‖v 0‖ ^ 2 : ℝ) : ℂ) by rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hre1 : (@inner ℂ _ _ (v 1) ((mu : ℂ) * v 1)).re = mu * ‖v 1‖ ^ 2 := by
    rw [RCLike.inner_apply, show (mu : ℂ) * v 1 * starRingEnd ℂ (v 1) =
      (mu : ℂ) * ((‖v 1‖ ^ 2 : ℝ) : ℂ) by rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre0, hre1]
  have hmin0 := mul_le_mul_of_nonneg_right (min_le_left lam mu) (sq_nonneg ‖v 0‖)
  have hmin1 := mul_le_mul_of_nonneg_right (min_le_right lam mu) (sq_nonneg ‖v 1‖)
  linarith

private lemma exp_upperTri_diag (a c : ℂ) {lam mu : ℝ} (hne : lam ≠ mu) {x : ℝ} (hx : 0 < x) :
    NormedSpace.exp (-upperTriA a c - (x : ℂ) • diagB lam mu) =
      !![Complex.exp (-a - (x : ℂ) * (lam : ℂ)),
         -c * Complex.exp (-a) *
           ((Complex.exp (-((x : ℂ) * (lam : ℂ))) - Complex.exp (-((x : ℂ) * (mu : ℂ)))) /
             (((mu : ℂ) - (lam : ℂ)) * (x : ℂ)));
         0, Complex.exp (-a - (x : ℂ) * (mu : ℂ))] := by
  have hden : ((mu : ℂ) - (lam : ℂ)) * (x : ℂ) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr (fun h => hne (Complex.ofReal_injective h).symm))
      (Complex.ofReal_ne_zero.mpr hx.ne')
  let q : ℂ := c / (((mu : ℂ) - (lam : ℂ)) * (x : ℂ))
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, q; 0, 1]
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ := !![1, -q; 0, 1]
  have hPP : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hPinvP : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  let uP : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨P, Pinv, hPP, hPinvP⟩
  let d : Fin 2 → ℂ := ![-a - (x : ℂ) * (lam : ℂ), -a - (x : ℂ) * (mu : ℂ)]
  have hconj : -upperTriA a c - (x : ℂ) • diagB lam mu =
      (uP : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal d *
        ((uP⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    change -upperTriA a c - (x : ℂ) • diagB lam mu = P * Matrix.diagonal d * Pinv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [upperTriA, diagB, P, Pinv, d, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, Fin.isValue] <;> simp
    have hq : q * (((mu : ℂ) - (lam : ℂ)) * (x : ℂ)) = c := div_mul_cancel₀ c hden
    linear_combination hq
  rw [hconj, Matrix.exp_units_conj, Matrix.exp_diagonal]
  change P * Matrix.diagonal (NormedSpace.exp d) * Pinv = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [P, Pinv, d, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      pi_exp_apply, Fin.isValue] <;> simp
  dsimp [q]
  have h1 : Complex.exp (-a - (x : ℂ) * (lam : ℂ)) =
      Complex.exp (-a) * Complex.exp (-((x : ℂ) * (lam : ℂ))) := by
    rw [sub_eq_add_neg, Complex.exp_add]
  have h2 : Complex.exp (-a - (x : ℂ) * (mu : ℂ)) =
      Complex.exp (-a) * Complex.exp (-((x : ℂ) * (mu : ℂ))) := by
    rw [sub_eq_add_neg, Complex.exp_add]
  rw [h1, h2]
  field_simp [hden]
  ring

private lemma integral_frullani_cpow {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) *
          ((Complex.exp (-((x : ℂ) * (lam : ℂ))) - Complex.exp (-((x : ℂ) * (mu : ℂ)))) /
            (((mu : ℂ) - (lam : ℂ)) * (x : ℂ))) =
      (Complex.Gamma s / ((mu : ℂ) - (lam : ℂ))) *
        ∫ t in lam..mu, (t : ℂ) ^ (-s) := by
  have hneC : (mu : ℂ) - (lam : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h => hne (Complex.ofReal_injective h).symm
  have hinner : ∀ x : ℝ, 0 < x →
      (Complex.exp (-((x : ℂ) * (lam : ℂ))) - Complex.exp (-((x : ℂ) * (mu : ℂ)))) /
        (((mu : ℂ) - (lam : ℂ)) * (x : ℂ)) =
      ((mu : ℂ) - (lam : ℂ))⁻¹ * ∫ t in lam..mu, Complex.exp (-((t : ℂ) * (x : ℂ))) := by
    intro x hx
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hderiv : ∀ t ∈ Set.uIcc lam mu,
        HasDerivAt (fun u : ℝ => -Complex.exp (-((u : ℂ) * (x : ℂ))) / (x : ℂ))
          (Complex.exp (-((t : ℂ) * (x : ℂ)))) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => -((u : ℂ) * (x : ℂ))) (-(x : ℂ)) t :=
        ((Complex.ofRealCLM.hasDerivAt.mul_const (x : ℂ)).neg).congr_deriv (by simp)
      exact ((h1.cexp.neg).div_const (x : ℂ)).congr_deriv (by field_simp [hxC])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun t : ℝ => Complex.exp (-((t : ℂ) * (x : ℂ))))).intervalIntegrable _ _)]
    field_simp [hneC, hxC]
    ring
  have hstep1 : ∫ x in Set.Ioi (0 : ℝ),
      (x : ℂ) ^ (s - 1) *
        ((Complex.exp (-((x : ℂ) * (lam : ℂ))) - Complex.exp (-((x : ℂ) * (mu : ℂ)))) /
          (((mu : ℂ) - (lam : ℂ)) * (x : ℂ))) =
      ((mu : ℂ) - (lam : ℂ))⁻¹ *
        ∫ x in Set.Ioi (0 : ℝ), ∫ t in lam..mu, (x : ℂ) ^ (s - 1) * Complex.exp (-((t : ℂ) * (x : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [hinner x (Set.mem_Ioi.mp hx), ← mul_assoc, mul_comm ((x : ℂ) ^ (s - 1)), mul_assoc,
      ← intervalIntegral.integral_const_mul]
  rw [hstep1]
  have hfubini_le : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫ x in Set.Ioi (0 : ℝ), ∫ t in a..b, (x : ℂ) ^ (s - 1) * Complex.exp (-((t : ℂ) * (x : ℂ))) =
      ∫ t in a..b, ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-((t : ℂ) * (x : ℂ))) := by
    intro a b ha hab
    simp_rw [intervalIntegral.integral_of_le hab]
    have hint_prod : Integrable
        (Function.uncurry fun (x t : ℝ) => (x : ℂ) ^ (s - 1) * Complex.exp (-((t : ℂ) * (x : ℂ))))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc a b))) := by
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun (x t : ℝ) => (x : ℂ) ^ (s - 1) * Complex.exp (-((t : ℂ) * (x : ℂ))))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc a b))) := by
        have hcont : ContinuousOn
            (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1) * Complex.exp (-((p.2 : ℂ) * (p.1 : ℂ))))
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc a b) := by
          refine ContinuousOn.mul ?_ (by fun_prop)
          exact ContinuousOn.cpow (Complex.continuous_ofReal.comp continuous_fst).continuousOn
            continuousOn_const fun p hp => Complex.ofReal_mem_slitPlane.mpr hp.1
        rw [Measure.prod_restrict]
        exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioc)
      have hdom : Integrable
          (fun p : ℝ × ℝ => (p.1 ^ (s.re - 1) * Real.exp (-a * p.1)) * (1 : ℝ))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc a b))) :=
        (integrableOn_rpow_exp_neg_mul hs ha).mul_prod
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      refine hdom.mono' hmeas ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with ⟨x, t⟩ ⟨hx, ht⟩
      rw [Set.mem_Ioi] at hx
      rw [Function.uncurry, norm_mul, norm_cpow_ofReal_pos hx, Complex.sub_re, Complex.one_re,
        Complex.norm_exp, mul_one]
      have hre : (-((t : ℂ) * (x : ℂ))).re = -t * x := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [ht.1, hx])) (Real.rpow_nonneg hx.le _)
    exact MeasureTheory.integral_integral_swap hint_prod
  have hswap : ∫ x in Set.Ioi (0 : ℝ), ∫ t in lam..mu,
        (x : ℂ) ^ (s - 1) * Complex.exp (-((t : ℂ) * (x : ℂ))) =
      ∫ t in lam..mu, ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * Complex.exp (-((t : ℂ) * (x : ℂ))) := by
    rcases le_or_gt lam mu with hle | hgt
    · exact hfubini_le lam mu hlam hle
    · rw [intervalIntegral.integral_symm mu lam]
      have hneg : ∫ x in Set.Ioi (0 : ℝ), ∫ t in lam..mu,
            (x : ℂ) ^ (s - 1) * Complex.exp (-((t : ℂ) * (x : ℂ))) =
          -(∫ x in Set.Ioi (0 : ℝ), ∫ t in mu..lam,
            (x : ℂ) ^ (s - 1) * Complex.exp (-((t : ℂ) * (x : ℂ)))) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        rw [intervalIntegral.integral_symm mu lam]
      rw [hneg, hfubini_le mu lam hmu hgt.le]
  rw [hswap]
  have hval : ∫ t in lam..mu, ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * Complex.exp (-((t : ℂ) * (x : ℂ))) =
      Complex.Gamma s * ∫ t in lam..mu, (t : ℂ) ^ (-s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht_pos : 0 < t := by
      rcases le_or_gt lam mu with hle | hgt
      · rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]
      · rw [Set.uIcc_of_ge hgt.le] at ht; linarith [ht.1]
    exact integral_cpow_mul_exp_neg_mul ht_pos hs
  rw [hval, div_eq_inv_mul, mul_assoc, mul_comm ((mu : ℂ) - (lam : ℂ))⁻¹]

private lemma part4 (a c : ℂ) (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu) :
    (c ≠ 0 → upperTriA a c * diagB lam mu ≠ diagB lam mu * upperTriA a c) ∧
    (∀ x : ℝ, 0 < x →
      NormedSpace.exp (-upperTriA a c - (x : ℂ) • diagB lam mu) =
        !![Complex.exp (-a - (x : ℂ) * (lam : ℂ)),
           -c * Complex.exp (-a) *
             ((Complex.exp (-((x : ℂ) * (lam : ℂ))) - Complex.exp (-((x : ℂ) * (mu : ℂ)))) /
               (((mu : ℂ) - (lam : ℂ)) * (x : ℂ)));
           0, Complex.exp (-a - (x : ℂ) * (mu : ℂ))]) ∧
    (∀ s : ℂ, 0 < s.re →
      matrixGamma (upperTriA a c) (diagB lam mu) s 0 0 =
        Complex.Gamma s * Complex.exp (-a) * (lam : ℂ) ^ (-s) ∧
      matrixGamma (upperTriA a c) (diagB lam mu) s 1 1 =
        Complex.Gamma s * Complex.exp (-a) * (mu : ℂ) ^ (-s) ∧
      matrixGamma (upperTriA a c) (diagB lam mu) s 1 0 = 0 ∧
      (s ≠ 1 → matrixGamma (upperTriA a c) (diagB lam mu) s 0 1 =
        -c * Complex.exp (-a) * Complex.Gamma s *
          (((lam : ℂ) ^ (1 - s) - (mu : ℂ) ^ (1 - s)) /
            ((1 - s) * ((lam : ℂ) - (mu : ℂ)))))) ∧
    matrixGamma (upperTriA a c) (diagB lam mu) 1 0 1 =
      -c * Complex.exp (-a) * (((Real.log mu - Real.log lam) / (mu - lam) : ℝ) : ℂ) := by
  have hacc := isStrictlyAccretive_diagB hlam hmu
  refine ⟨?_, fun x hx => exp_upperTri_diag a c hne hx, ?_, ?_⟩
  · intro hc heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [upperTriA, diagB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
      add_zero, zero_add] at h01
    have hml : (mu : ℂ) = (lam : ℂ) := mul_left_cancel₀ hc (by linear_combination h01)
    exact hne (Complex.ofReal_injective hml).symm
  · intro s hs
    have h00 : matrixGamma (upperTriA a c) (diagB lam mu) s 0 0 =
        Complex.Gamma s * Complex.exp (-a) * (lam : ℂ) ^ (-s) := by
      rw [matrixGamma_entry _ _ hacc hs 0 0]
      have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (s - 1) * (NormedSpace.exp (-upperTriA a c - (x : ℂ) • diagB lam mu) 0 0) =
          Complex.exp (-a) * ((x : ℂ) ^ (s - 1) * Complex.exp (-((lam : ℂ) * (x : ℂ)))) := by
        intro x hx
        rw [exp_upperTri_diag a c hne (Set.mem_Ioi.mp hx)]
        simp only [Matrix.of_apply, Matrix.cons_val_zero]
        rw [show -a - (x : ℂ) * (lam : ℂ) = -a + -((lam : ℂ) * (x : ℂ)) by ring, Complex.exp_add]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_cpow_mul_exp_neg_mul hlam hs]
      ring
    have h11 : matrixGamma (upperTriA a c) (diagB lam mu) s 1 1 =
        Complex.Gamma s * Complex.exp (-a) * (mu : ℂ) ^ (-s) := by
      rw [matrixGamma_entry _ _ hacc hs 1 1]
      have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (s - 1) * (NormedSpace.exp (-upperTriA a c - (x : ℂ) • diagB lam mu) 1 1) =
          Complex.exp (-a) * ((x : ℂ) ^ (s - 1) * Complex.exp (-((mu : ℂ) * (x : ℂ)))) := by
        intro x hx
        rw [exp_upperTri_diag a c hne (Set.mem_Ioi.mp hx)]
        simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [show -a - (x : ℂ) * (mu : ℂ) = -a + -((mu : ℂ) * (x : ℂ)) by ring, Complex.exp_add]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_cpow_mul_exp_neg_mul hmu hs]
      ring
    have h10 : matrixGamma (upperTriA a c) (diagB lam mu) s 1 0 = 0 := by
      rw [matrixGamma_entry _ _ hacc hs 1 0]
      have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (s - 1) * (NormedSpace.exp (-upperTriA a c - (x : ℂ) • diagB lam mu) 1 0) = 0 := by
        intro x hx
        rw [exp_upperTri_diag a c hne (Set.mem_Ioi.mp hx)]
        simp
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_zero]
    refine ⟨h00, h11, h10, fun hs1 => ?_⟩
    rw [matrixGamma_entry _ _ hacc hs 0 1]
    have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * (NormedSpace.exp (-upperTriA a c - (x : ℂ) • diagB lam mu) 0 1) =
        (-c * Complex.exp (-a)) *
          ((x : ℂ) ^ (s - 1) *
            ((Complex.exp (-((x : ℂ) * (lam : ℂ))) - Complex.exp (-((x : ℂ) * (mu : ℂ)))) /
              (((mu : ℂ) - (lam : ℂ)) * (x : ℂ)))) := by
      intro x hx
      rw [exp_upperTri_diag a c hne (Set.mem_Ioi.mp hx)]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_frullani_cpow hlam hmu hne hs]
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hint_t : ∫ t in lam..mu, (t : ℂ) ^ (-s) =
        ((mu : ℂ) ^ (1 - s) - (lam : ℂ) ^ (1 - s)) / (1 - s) := by
      have hderiv : ∀ t ∈ Set.uIcc lam mu,
          HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := by
        intro t ht
        have ht_pos : 0 < t := by
          rcases le_or_gt lam mu with hle | hgt
          · rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]
          · rw [Set.uIcc_of_ge hgt.le] at ht; linarith [ht.1]
        have hcp := hasDerivAt_ofReal_cpow_const' (r := -s) ht_pos.ne' (by
          intro h; exact h1s (by linear_combination h))
        simpa [show -s + 1 = 1 - s by ring] using hcp
      have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.uIcc lam mu) :=
        ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun t ht => by
          have ht_pos : 0 < t := by
            rcases le_or_gt lam mu with hle | hgt
            · rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]
            · rw [Set.uIcc_of_ge hgt.le] at ht; linarith [ht.1]
          exact Complex.ofReal_mem_slitPlane.mpr ht_pos
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, sub_div]
    rw [hint_t]
    have hml : (mu : ℂ) - (lam : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun h => hne (Complex.ofReal_injective h).symm
    have hlm : (lam : ℂ) - (mu : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun h => hne (Complex.ofReal_injective h)
    field_simp [h1s, hml, hlm]
    ring
  · rw [matrixGamma_entry _ _ hacc (by simp : (0 : ℝ) < (1 : ℂ).re) 0 1]
    have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
        (x : ℂ) ^ ((1 : ℂ) - 1) * (NormedSpace.exp (-upperTriA a c - (x : ℂ) • diagB lam mu) 0 1) =
        (-c * Complex.exp (-a)) *
          ((x : ℂ) ^ ((1 : ℂ) - 1) *
            ((Complex.exp (-((x : ℂ) * (lam : ℂ))) - Complex.exp (-((x : ℂ) * (mu : ℂ)))) /
              (((mu : ℂ) - (lam : ℂ)) * (x : ℂ)))) := by
      intro x hx
      rw [exp_upperTri_diag a c hne (Set.mem_Ioi.mp hx)]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_frullani_cpow hlam hmu hne (by simp), Complex.Gamma_one]
    have hint_inv : ∫ t in lam..mu, (t : ℂ) ^ (-(1 : ℂ)) =
        (((Real.log mu - Real.log lam : ℝ)) : ℂ) := by
      have heq : (fun t : ℝ => (t : ℂ) ^ (-(1 : ℂ))) = fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) := by
        ext t; rw [Complex.cpow_neg_one, Complex.ofReal_inv]
      rw [heq, intervalIntegral.integral_ofReal]
      congr 1
      have hderiv : ∀ t ∈ Set.uIcc lam mu, HasDerivAt Real.log t⁻¹ t := by
        intro t ht
        have ht_pos : 0 < t := by
          rcases le_or_gt lam mu with hle | hgt
          · rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]
          · rw [Set.uIcc_of_ge hgt.le] at ht; linarith [ht.1]
        exact Real.hasDerivAt_log ht_pos.ne'
      have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc lam mu) :=
        continuousOn_inv₀.mono fun t ht => by
          have ht_pos : 0 < t := by
            rcases le_or_gt lam mu with hle | hgt
            · rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]
            · rw [Set.uIcc_of_ge hgt.le] at ht; linarith [ht.1]
          exact ht_pos.ne'
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [hint_inv, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub]
    ring

private lemma exp_neg_upperTriA (a c : ℂ) :
    NormedSpace.exp (-upperTriA a c) = !![Complex.exp (-a), -c * Complex.exp (-a); 0, Complex.exp (-a)] := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := (-a) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let N : Matrix (Fin 2) (Fin 2) ℂ := !![0, -c; 0, 0]
  have hsplit : -upperTriA a c = S + N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriA, S, N]
  have hcomm : Commute S N := by
    show S * N = N * S
    simp [S]
  have hS : NormedSpace.exp S = Complex.exp (-a) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hdiag : S = Matrix.diagonal (fun _ : Fin 2 => -a) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    rw [hdiag, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.exp_eq_exp_ℂ]
  have hN2 : N ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hNk : ∀ k : ℕ, 2 ≤ k → N ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hN2, zero_mul]
  have hN : NormedSpace.exp N = 1 + N := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk => by
      rw [Finset.mem_range, not_lt] at hk
      rw [hNk k hk, smul_zero]]
    simp [Finset.sum_range_succ]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hS, hN, Matrix.smul_mul, Matrix.one_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [N, mul_comm]

private lemma log_mean_ne_inv {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu) :
    (Real.log mu - Real.log lam) / (mu - lam) ≠ mu⁻¹ ∧
    (Real.log mu - Real.log lam) / (mu - lam) ≠ lam⁻¹ := by
  have h1 : Real.log (mu / lam) < mu / lam - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hmu hlam) (by rw [ne_eq, div_eq_one_iff_eq hlam.ne']; exact hne.symm)
  have h2 : Real.log (lam / mu) < lam / mu - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hlam hmu) (by rw [ne_eq, div_eq_one_iff_eq hmu.ne']; exact hne)
  rw [Real.log_div hmu.ne' hlam.ne'] at h1
  rw [Real.log_div hlam.ne' hmu.ne'] at h2
  have hmul1 : lam * (Real.log mu - Real.log lam) < mu - lam := by
    have := mul_lt_mul_of_pos_left h1 hlam
    field_simp [hlam.ne'] at this
    linarith
  have hmul2 : mu * (Real.log lam - Real.log mu) < lam - mu := by
    have := mul_lt_mul_of_pos_left h2 hmu
    field_simp [hmu.ne'] at this
    linarith
  have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hne.symm
  constructor
  · intro heq
    have hmul := congrArg (fun z => mu * (mu - lam) * z) heq
    field_simp [hsub, hmu.ne'] at hmul
    linarith
  · intro heq
    have hmul := congrArg (fun z => lam * (mu - lam) * z) heq
    field_simp [hsub, hlam.ne'] at hmul
    linarith

private lemma part5 (a c : ℂ) (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu)
    (hne : lam ≠ mu) (hc : c ≠ 0) :
    matrixGamma (upperTriA a c) (diagB lam mu) 1 ≠
      Complex.Gamma 1 • (NormedSpace.exp (-upperTriA a c) * diagB lam⁻¹ mu⁻¹) ∧
    matrixGamma (upperTriA a c) (diagB lam mu) 1 ≠
      Complex.Gamma 1 • (diagB lam⁻¹ mu⁻¹ * NormedSpace.exp (-upperTriA a c)) := by
  have h01 := (part4 a c lam mu hlam hmu hne).2.2.2
  have hexpA := exp_neg_upperTriA a c
  have hlog_ne := log_mean_ne_inv hlam hmu hne
  have hce : -c * Complex.exp (-a) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc) (Complex.exp_ne_zero _)
  constructor
  · intro heq
    have h := congrFun (congrFun heq 0) 1
    rw [h01, Complex.Gamma_one, one_smul, hexpA] at h
    simp only [diagB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at h
    have hcancel := mul_left_cancel₀ hce h
    exact hlog_ne.1 (Complex.ofReal_injective hcancel)
  · intro heq
    have h := congrFun (congrFun heq 0) 1
    rw [h01, Complex.Gamma_one, one_smul, hexpA] at h
    simp only [diagB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero] at h
    rw [mul_comm ((lam⁻¹ : ℝ) : ℂ)] at h
    have hcancel := mul_left_cancel₀ hce h
    exact hlog_ne.2 (Complex.ofReal_injective hcancel)

theorem OMA.solution : type_of% @OMA.S_mo_78651.main :=
  ⟨part1, part2_commuting, part2_scalar, part3, part4, part5⟩
