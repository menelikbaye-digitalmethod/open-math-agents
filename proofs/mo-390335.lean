import OMAStatements.S_mo_390335
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped ENNReal NNReal ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter Set

namespace OMA.S_mo_390335

noncomputable section

/- Trigonometric polynomials are represented by their finitely supported Fourier coefficients. -/
private abbrev Trig := AddMonoidAlgebra ℂ ℤ

private def char : Multiplicative ℤ →* ContinuousMap Torus ℂ where
  toFun n := fourier n.toAdd
  map_one' := by ext x; exact fourier_zero
  map_mul' m n := by ext x; exact fourier_add

private def render : Trig →ₐ[ℂ] ContinuousMap Torus ℂ :=
  AddMonoidAlgebra.lift ℂ _ ℤ char

private def scale (m : ℤ → ℂ) : Trig →ₗ[ℂ] Trig where
  toFun a := AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset a.coeff.support (fun n => m n * a.coeff n) (by
      intro n h
      exact Finsupp.mem_support_iff.mpr fun hz => h (by simp [hz]))
  map_add' a b := by ext n; simp [mul_add]
  map_smul' c a := by ext n; simp [mul_left_comm]

@[simp] private lemma scale_coeff (m : ℤ → ℂ) (a : Trig) (n : ℤ) :
    (scale m a).coeff n = m n * a.coeff n := rfl

private lemma scale_single (m : ℤ → ℂ) (n : ℤ) (c : ℂ) :
    scale m (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single n (m n * c) := by
  ext i
  simp only [scale_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split <;> simp_all

private lemma render_single (n : ℤ) (c : ℂ) :
    render (AddMonoidAlgebra.single n c) = c • fourier n :=
  AddMonoidAlgebra.lift_single char n c

private lemma render_scale (m : ℤ → ℂ) (a : Trig) :
    render (scale m a) = polynomial m a.coeff := by
  rw [polynomial, render, AddMonoidAlgebra.lift_apply]
  change (∑ n ∈ (scale m a).coeff.support, (m n * a.coeff n) • fourier n) =
    ∑ n ∈ a.coeff.support, (m n * a.coeff n) • fourier n
  apply Finset.sum_subset
  · intro n hn
    contrapose hn
    simp only [Finsupp.mem_support_iff, not_not] at hn ⊢
    simp [hn]
  · intro n _ hn
    simp only [Finsupp.mem_support_iff, not_not, scale_coeff] at hn
    simp [hn]

private lemma render_coeff (a : Trig) (n : ℤ) :
    fourierCoeff (render a) n = a.coeff n := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp [fourierCoeff]
  | add a b ha hb =>
    rw [map_add]
    change fourierCoeff ((render a : Torus → ℂ) + (render b : Torus → ℂ)) n = _
    rw [fourierCoeff.add ((render a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((render b).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    change fourierCoeff (render a) n + fourierCoeff (render b) n = _
    rw [ha, hb]
    rfl
  | single k c =>
    rw [render_single]
    change fourierCoeff (c • (fourier k : Torus → ℂ)) n = _
    rw [fourierCoeff.const_smul, fourierCoeff_fourier]
    rw [Pi.single_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : k = n
    · subst k; simp
    · simp [h, Ne.symm h]

private def evalLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : Trig →ₗ[ℂ] Lp ℂ p haar :=
  (ContinuousMap.toLp p haar ℂ).toLinearMap.comp render.toLinearMap

private lemma evalLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Trig) :
    evalLp p a = ContinuousMap.toLp p haar ℂ (render a) := rfl

private lemma evalLp_coeff (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Trig) (n : ℤ) :
    fourierCoeff (evalLp p a) n = a.coeff n :=
  (congrFun (fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp haar (render a))) n).trans
    (render_coeff a n)

private lemma dense_evalLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (evalLp p) := by
  have hspan : Submodule.span ℂ (Set.range (fourierLp (T := 1) p)) ≤ (evalLp p).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    refine ⟨AddMonoidAlgebra.single n 1, ?_⟩
    rw [evalLp_apply, render_single, one_smul]
  change Dense ((evalLp p).range : Set (Lp ℂ p haar))
  have h := Submodule.topologicalClosure_mono hspan
  rw [span_fourierLp_closure_eq_top hp, top_le_iff] at h
  rw [dense_iff_closure_eq]
  exact congrArg (fun s : Submodule ℂ (Lp ℂ p haar) => (s : Set (Lp ℂ p haar))) h

private def upper (k : ℤ) : Trig →ₗ[ℂ] Trig :=
  scale fun n => if k ≤ n then 1 else 0

@[simp] private lemma upper_coeff (k : ℤ) (a : Trig) (n : ℤ) :
    (upper k a).coeff n = if k ≤ n then a.coeff n else 0 := by
  simp [upper, apply_ite₂]

private lemma coeff_mul_zero_of_support {a b : Trig} {n : ℤ}
    (h : ∀ i ∈ a.coeff.support, ∀ j ∈ b.coeff.support, i + j ≠ n) :
    (a * b).coeff n = 0 := by
  rw [AddMonoidAlgebra.coeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  simp [h i hi j hj]

/- The strictly negative frequencies and the nonnegative frequencies each form a multiplicative
   sector. The resulting square identity gives the bound at twice the exponent. -/
private lemma upper_square (a : Trig) :
    upper 0 (2 * (a * upper 0 a) - a * a) = upper 0 a * upper 0 a := by
  let b := upper 0 a
  let c := a - b
  have hb : upper 0 (b * b) = b * b := by
    ext n
    rw [upper_coeff]
    by_cases hn : 0 ≤ n
    · simp [hn]
    · rw [if_neg hn]
      symm
      apply coeff_mul_zero_of_support
      intro i hi j hj
      have hi' : 0 ≤ i := by
        by_contra h
        exact (Finsupp.mem_support_iff.mp hi) (by simp [b, h])
      have hj' : 0 ≤ j := by
        by_contra h
        exact (Finsupp.mem_support_iff.mp hj) (by simp [b, h])
      omega
  have hc : upper 0 (c * c) = 0 := by
    ext n
    rw [upper_coeff]
    by_cases hn : 0 ≤ n
    · rw [if_pos hn]
      apply coeff_mul_zero_of_support
      intro i hi j hj
      have hi' : ¬ 0 ≤ i := by
        intro h
        exact (Finsupp.mem_support_iff.mp hi) (by simp [c, b, h])
      have hj' : ¬ 0 ≤ j := by
        intro h
        exact (Finsupp.mem_support_iff.mp hj) (by simp [c, b, h])
      omega
    · simp [hn]
  have he : 2 * (a * b) - a * a = b * b - c * c := by dsimp [c]; ring
  change upper 0 (2 * (a * b) - a * a) = _
  rw [he, map_sub, hb, hc, sub_zero]


private abbrev L2 := Lp ℂ 2 haar
private abbrev L2Seq := lp (fun _ : ℤ => ℂ) 2

private def maskSeq : L2Seq →L[ℂ] L2Seq :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun n => if 0 ≤ n then f n else 0, (lp.memℓp f).mono' (fun n => by split <;> simp)⟩
      map_add' := fun a b => by ext n; simp only [lp.coeFn_add, Pi.add_apply]; split <;> simp_all
      map_smul' := fun c a => by ext n; simp only [lp.coeFn_smul, Pi.smul_apply]; split <;> simp_all }
    1 (fun f => by
      rw [one_mul]
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖(if 0 ≤ n then f n else (0 : ℂ))‖ ≤ ‖f n‖
      split <;> simp)

private def proj2 : L2 →L[ℂ] L2 :=
  fourierBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (maskSeq.comp fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma repr_proj2 (f : L2) (n : ℤ) :
    fourierBasis.repr (proj2 f) n = if 0 ≤ n then fourierBasis.repr f n else 0 := by
  change fourierBasis.repr (fourierBasis.repr.symm (maskSeq (fourierBasis.repr f))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private lemma proj2_eval (a : Trig) : proj2 (evalLp 2 a) = evalLp 2 (upper 0 a) := by
  apply fourierBasis.repr.injective
  ext n
  rw [repr_proj2, fourierBasis_repr, fourierBasis_repr, evalLp_coeff, evalLp_coeff, upper_coeff]

private lemma proj2_bound (f : L2) : ‖proj2 f‖ ≤ ‖f‖ := by
  rw [← fourierBasis.repr.norm_map (proj2 f), ← fourierBasis.repr.norm_map f]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro n
  rw [repr_proj2]
  split <;> simp

private lemma proj2_selfAdjoint (f g : L2) :
    inner ℂ (proj2 f) g = inner ℂ f (proj2 g) := by
  simp_rw [← fourierBasis.repr.inner_map_map, lp.inner_eq_tsum, repr_proj2]
  congr with n
  split <;> simp_all

private lemma continuous_memLp (f : ContinuousMap Torus ℂ) (p : ℝ≥0∞) :
    MemLp f p haar :=
  f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma norm_cont_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ContinuousMap Torus ℂ) :
    ‖ContinuousMap.toLp p haar ℂ f‖ = lpNorm f p haar := by
  rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp haar f),
    toReal_eLpNorm (continuous_memLp f p).1]

private lemma coe_ofReal_double (r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (2*r) = ENNReal.ofReal r * 2 := by
  rw [mul_comm, ENNReal.ofReal_mul hr]
  norm_num

private lemma lpNorm_mul_double (r : ℝ) (hr : 0 < r) (f g : ContinuousMap Torus ℂ) :
    lpNorm (fun x => f x * g x) (ENNReal.ofReal r) haar ≤
      lpNorm f (ENNReal.ofReal (2*r)) haar * lpNorm g (ENNReal.ofReal (2*r)) haar := by
  have hh : (2*r).HolderTriple (2*r) r := by
    refine ⟨?_, by positivity, by positivity⟩
    field_simp; ring
  have := hh.ennrealOfReal
  have hf := continuous_memLp f (ENNReal.ofReal (2*r))
  have hg := continuous_memLp g (ENNReal.ofReal (2*r))
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := ENNReal.ofReal (2*r))
    (q := ENNReal.ofReal (2*r)) (r := ENNReal.ofReal r)
    hf.1 hg.1 (· * ·) 1 (.of_forall fun _ => by simp)
  simp only [ENNReal.coe_one, one_mul] at h
  have hfg : AEStronglyMeasurable (fun x => f x * g x) haar :=
    (f.continuous.mul g.continuous).aestronglyMeasurable
  rw [← toReal_eLpNorm hf.1, ← toReal_eLpNorm hg.1, ← toReal_eLpNorm hfg,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h

private lemma lpNorm_square (r : ℝ) (hr : 0 < r) (f : ContinuousMap Torus ℂ) :
    lpNorm (fun x => f x * f x) (ENNReal.ofReal r) haar =
      lpNorm f (ENNReal.ofReal (2*r)) haar ^ 2 := by
  have hf : AEStronglyMeasurable (fun x => f x * f x) haar :=
    (f.continuous.mul f.continuous).aestronglyMeasurable
  rw [← toReal_eLpNorm hf,
    ← toReal_eLpNorm (continuous_memLp f (ENNReal.ofReal (2*r))).1, ← ENNReal.toReal_pow, coe_ofReal_double _ hr.le]
  have hh := eLpNorm_norm_rpow (μ := haar) (p := ENNReal.ofReal r)
    (f : Torus → ℂ) (q := 2) (by norm_num)
  rw [ENNReal.rpow_two] at hh
  norm_num at hh
  rw [← hh]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact .of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, pow_two]

private lemma upper_double (r : ℝ) (hr : 1 ≤ r) (C : ℝ) (hC : 1 ≤ C)
    (h : ∀ a : Trig, lpNorm (render (upper 0 a)) (ENNReal.ofReal r) haar ≤
      C * lpNorm (render a) (ENNReal.ofReal r) haar) (a : Trig) :
    lpNorm (render (upper 0 a)) (ENNReal.ofReal (2*r)) haar ≤
      (3*C) * lpNorm (render a) (ENNReal.ofReal (2*r)) haar := by
  let b := upper 0 a
  let X := lpNorm (render b) (ENNReal.ofReal (2*r)) haar
  let Y := lpNorm (render a) (ENNReal.ofReal (2*r)) haar
  have hp : 1 ≤ ENNReal.ofReal r := by rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have hr' : 0 < r := by positivity
  have h1 := lpNorm_mul_double r hr' (render a) (render b)
  have h2 := lpNorm_square r hr' (render a)
  have h3 := lpNorm_square r hr' (render b)
  have hineq : X^2 ≤ C * (2*(Y*X) + Y^2) := by
    rw [← h3]
    change lpNorm (⇑(render b * render b)) (ENNReal.ofReal r) haar ≤ _
    rw [← map_mul]
    change lpNorm (render (upper 0 a * upper 0 a)) (ENNReal.ofReal r) haar ≤ _
    rw [← upper_square]
    apply (h _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [two_mul, map_sub, map_add]
    change lpNorm ((⇑(render (a*b)) + ⇑(render (a*b))) - ⇑(render (a*a)))
      (ENNReal.ofReal r) haar ≤ _
    have hab := continuous_memLp (render (a*b)) (ENNReal.ofReal r)
    calc
      _ ≤ lpNorm (⇑(render (a*b)) + ⇑(render (a*b))) (ENNReal.ofReal r) haar +
          lpNorm (render (a*a)) (ENNReal.ofReal r) haar :=
        lpNorm_sub_le (hab.add hab) hp
      _ ≤ (lpNorm (render (a*b)) (ENNReal.ofReal r) haar +
          lpNorm (render (a*b)) (ENNReal.ofReal r) haar) + Y^2 := by
        apply add_le_add (lpNorm_add_le hab hp)
        rw [← h2, map_mul]
        rfl
      _ ≤ _ := by
        rw [map_mul]
        change lpNorm (fun x => render a x * render b x) (ENNReal.ofReal r) haar ≤ Y*X at h1
        change lpNorm (fun x => render a x * render b x) (ENNReal.ofReal r) haar +
          lpNorm (fun x => render a x * render b x) (ENNReal.ofReal r) haar + Y^2 ≤ _
        linarith
  change X ≤ 3*C*Y
  have hX : 0 ≤ X := lpNorm_nonneg
  have hY : 0 ≤ Y := lpNorm_nonneg
  by_contra! hbad
  have h₁ : 0 ≤ C * Y := by positivity
  have hXY : 0 ≤ X - Y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) hY]
  have h₅ : 0 < X * (X - 3*C*Y) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_nonneg h₁ hXY]

private lemma upper_dyadic (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : Trig,
      lpNorm (render (upper 0 a)) (ENNReal.ofReal (2^(k+1) : ℝ)) haar ≤
        C * lpNorm (render a) (ENNReal.ofReal (2^(k+1) : ℝ)) haar := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, fun a => ?_⟩
    have h := proj2_bound (evalLp 2 a)
    rw [proj2_eval, evalLp_apply, evalLp_apply, norm_cont_toLp, norm_cont_toLp] at h
    simpa using h
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨3*C, by linarith, fun a => ?_⟩
    have hd := upper_double ((2 : ℝ)^(k+1)) (one_le_pow₀ (by norm_num)) C hC h a
    simpa [pow_succ' (2 : ℝ) (k+1)] using hd


private def inclLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Lp ℂ q haar →L[ℂ] Lp ℂ p haar :=
  LinearMap.mkContinuous
    { toFun := fun (f : Lp ℂ q haar) =>
        ⟨f.val, Lp.antitone hpq f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun (f : Lp ℂ q haar) => by
      change (eLpNorm f p haar).toReal ≤ 1 * (eLpNorm f q haar).toReal
      rw [one_mul]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le hpq (Lp.aestronglyMeasurable f)))

private lemma inclLp_coe {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (f : Lp ℂ q haar) : (inclLp hpq f : Torus → ℂ) = f := rfl

private lemma inclLp_eval {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (a : Trig) : inclLp hpq (evalLp q a) = evalLp p a := by
  apply Lp.ext
  rw [inclLp_coe]
  exact (ContinuousMap.coeFn_toLp haar (render a) (p := q) (𝕜 := ℂ)).trans
    (ContinuousMap.coeFn_toLp haar (render a) (p := p) (𝕜 := ℂ)).symm

private def extendScale (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℤ → ℂ) :
    Lp ℂ p haar →L[ℂ] Lp ℂ p haar :=
  ((evalLp p).comp (scale m)).extendOfNorm (evalLp p)

private lemma extendScale_eval (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (m : ℤ → ℂ) (h : ∃ C : ℝ, ∀ a, ‖evalLp p (scale m a)‖ ≤ C * ‖evalLp p a‖) (a : Trig) :
    extendScale p m (evalLp p a) = evalLp p (scale m a) :=
  LinearMap.extendOfNorm_eq (dense_evalLp p hp) h a

private def projectionSymbol (n : ℤ) : ℂ := if 0 ≤ n then 1 else 0

private lemma proj2_incl {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (h2p : 2 ≤ p)
    (h : ∃ C : ℝ, ∀ a, ‖evalLp p (upper 0 a)‖ ≤ C * ‖evalLp p a‖) (f : Lp ℂ p haar) :
    proj2 (inclLp h2p f) = inclLp h2p (extendScale p projectionSymbol f) := by
  refine (dense_evalLp p hp).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  rw [extendScale_eval p hp projectionSymbol h, inclLp_eval, inclLp_eval, proj2_eval]
  rfl

private lemma Fourier_coeff_bound (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p haar) (n : ℤ) : ‖fourierCoeff f n‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ x : Torus, ‖fourier (-n) x • f x‖ ∂haar :=
      norm_integral_le_integral_norm _
    _ = ∫ x : Torus, ‖f x‖ ∂haar := by
      simp only [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    _ = lpNorm f 1 haar := (lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable f)).symm
    _ ≤ ‖f‖ := by
      rw [← toReal_eLpNorm (Lp.aestronglyMeasurable f), Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p) (Lp.aestronglyMeasurable f))

private def coefficient (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) : Lp ℂ p haar →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => fourierCoeff f n
      map_add' := fun f g => by
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_add f g)) n,
          fourierCoeff.add ((Lp.memLp f).integrable Fact.out) ((Lp.memLp g).integrable Fact.out)]
        rfl
      map_smul' := fun c f => by
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c f)) n, fourierCoeff.const_smul]
        rfl }
    1 (fun f => by rw [one_mul]; exact Fourier_coeff_bound p f n)

private lemma coefficient_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) (f : Lp ℂ p haar) :
    coefficient p n f = fourierCoeff f n := rfl

private def shift (k : ℤ) (a : Trig) : Trig := AddMonoidAlgebra.single k 1 * a

@[simp] private lemma shift_coeff (k : ℤ) (a : Trig) (n : ℤ) :
    (shift k a).coeff n = a.coeff (n-k) := by
  rw [shift, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, sub_eq_neg_add]

private lemma shift_norm (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℤ) (a : Trig) :
    ‖evalLp p (shift k a)‖ = ‖evalLp p a‖ := by
  rw [evalLp_apply, evalLp_apply, norm_cont_toLp, norm_cont_toLp]
  rw [← toReal_eLpNorm (continuous_memLp _ p).1, ← toReal_eLpNorm (continuous_memLp _ p).1]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact .of_forall fun x => by
    rw [shift, map_mul, render_single, one_smul]
    change ‖fourier k x * render a x‖ = ‖render a x‖
    simp only [norm_mul, fourier_apply, Circle.norm_coe, one_mul]

private lemma upper_shift (k : ℤ) (a : Trig) :
    upper k a = shift k (upper 0 (shift (-k) a)) := by
  ext n
  simp only [upper_coeff, shift_coeff]
  by_cases h : k ≤ n
  · rw [if_pos h, if_pos (by omega), show n-k-(-k) = n by omega]
  · rw [if_neg h, if_neg (by omega)]

private lemma telescope (m : ℤ → ℂ) {l n : ℤ} (h : l ≤ n) :
    (∑ j ∈ Finset.Ioc l n, (m j - m (j-1))) = m n - m l := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = l + i :=
    ⟨(n-l).toNat, by omega⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have his : l + ((i+1 : ℕ) : ℤ) = Order.succ (l + (i : ℤ)) := by
      rw [Order.succ_eq_add_one]
      omega
    rw [his, ← Finset.insert_Ioc_right_eq_Ioc_succ (by omega), Finset.sum_insert, ih (by omega)]
    · rw [Order.succ_eq_add_one]
      simp
    · simp [Order.succ_eq_add_one]

/- Summation by parts over a finite interval containing the support of the polynomial. -/
private lemma multiplier_decomp (m : ℤ → ℂ) (a : Trig) {l u : ℤ}
    (h : ∀ n ∈ a.coeff.support, l ≤ n ∧ n ≤ u) :
    scale m a = m l • a + ∑ j ∈ Finset.Ioc l u, (m j - m (j-1)) • upper j a := by
  ext n
  simp only [scale_coeff, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    upper_coeff]
  by_cases hn : n ∈ a.coeff.support
  · obtain ⟨hln, hnu⟩ := h n hn
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have hfilter : (Finset.Ioc l u).filter (fun j => j ≤ n) = Finset.Ioc l n := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    rw [hfilter, ← Finset.sum_mul, telescope m hln]
    ring
  · have hz : a.coeff n = 0 := Finsupp.notMem_support_iff.mp hn
    simp [hz]

private lemma variation_bound (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ) (hC : 0 ≤ C)
    (hKernel : ∀ a, ‖evalLp p (upper 0 a)‖ ≤ C * ‖evalLp p a‖)
    (m : ℤ → ℂ) (B : ℝ) (hm : Summable (fun n : ℤ => ‖m n - m (n - 1)‖))
    (hB : (∑' n : ℤ, ‖m n - m (n - 1)‖) ≤ B) (hm0 : Tendsto m atBot (𝓝 0)) (a : Trig) :
    ‖evalLp p (scale m a)‖ ≤ (C*B) * ‖evalLp p a‖ := by
  have hup (j : ℤ) : ‖evalLp p (upper j a)‖ ≤ C * ‖evalLp p a‖ := by
    rw [upper_shift, shift_norm]
    simpa only [shift_norm] using hKernel (shift (-j) a)
  have hlim : Tendsto (fun l => ‖m l‖ * ‖evalLp p a‖ + (C*B) * ‖evalLp p a‖)
      atBot (𝓝 ((C*B) * ‖evalLp p a‖)) := by
    simpa using (hm0.norm.mul_const ‖evalLp p a‖).add_const ((C*B) * ‖evalLp p a‖)
  apply ge_of_tendsto hlim
  obtain ⟨L, hL⟩ := a.coeff.support.bddBelow
  obtain ⟨U, hU⟩ := a.coeff.support.bddAbove
  filter_upwards [eventually_le_atBot L] with l hl
  have hd : ∀ n ∈ a.coeff.support, l ≤ n ∧ n ≤ U :=
    fun n hn => ⟨hl.trans (hL hn), hU hn⟩
  rw [multiplier_decomp m a hd, map_add, map_smul, map_sum]
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  apply add_le_add_right
  calc
    _ ≤ ∑ j ∈ Finset.Ioc l U, ‖(m j - m (j-1)) • evalLp p (upper j a)‖ := by
      simpa only [map_smul] using norm_sum_le
        (Finset.Ioc l U) (fun j => (m j - m (j-1)) • evalLp p (upper j a))
    _ ≤ ∑ j ∈ Finset.Ioc l U, ‖m j - m (j-1)‖ * (C * ‖evalLp p a‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hup j) (norm_nonneg _)
    _ ≤ B * (C * ‖evalLp p a‖) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((hm.sum_le_tsum _ (fun j _ => norm_nonneg _)).trans hB)
        (by positivity)
    _ = _ := by ring


private abbrev SFunc := SimpleFunc Torus ℂ

private def simpleLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : SFunc →ₗ[ℂ] Lp ℂ p haar where
  toFun f := (f.memLp_of_isFiniteMeasure p haar).toLp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma simpleLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : SFunc) :
    (simpleLp p f : Torus → ℂ) =ᵐ[haar] f :=
  (f.memLp_of_isFiniteMeasure p haar).coeFn_toLp

private lemma dense_simpleLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (simpleLp p) := by
  apply (Lp.simpleFunc.isDenseEmbedding (E := ℂ) (μ := haar) hp).dense.mono
  rintro _ ⟨f, rfl⟩
  exact ⟨Lp.simpleFunc.toSimpleFunc f, by
    apply Lp.ext
    exact (simpleLp_ae p _).trans (Lp.simpleFunc.toSimpleFunc_eq_toFun f)⟩

private lemma inclLp_simple {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h : p ≤ q)
    (f : SFunc) : inclLp h (simpleLp q f) = simpleLp p f :=
  Lp.ext (by rw [inclLp_coe]; exact (simpleLp_ae q f).trans (simpleLp_ae p f).symm)

private abbrev normAt (r : ℝ) (f : Torus → ℂ) : ℝ := lpNorm f (ENNReal.ofReal r) haar

private lemma normAt_congr {r : ℝ} {f g : Torus → ℂ} (h : f =ᵐ[haar] g)
    (hm : AEStronglyMeasurable g haar) : normAt r f = normAt r g := by
  unfold normAt
  rw [← toReal_eLpNorm (hm.congr h.symm), ← toReal_eLpNorm hm, eLpNorm_congr_ae h]

private lemma normAt_lp (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)]
    (f : Lp ℂ (ENNReal.ofReal r) haar) : normAt r f = ‖f‖ :=
  (toReal_eLpNorm (Lp.aestronglyMeasurable f)).symm

private lemma normAt_moment {r : ℝ} (hr : 0 < r) {f : Torus → ℂ}
    (hf : AEStronglyMeasurable f haar) :
    normAt r f = (∫ x, ‖f x‖ ^ r ∂haar) ^ r⁻¹ := by
  simpa [ENNReal.toReal_ofReal hr.le] using lpNorm_eq_integral_norm_rpow_toReal
    (p := ENNReal.ofReal r) (by positivity) (by simp) hf

private lemma moment_normAt {r : ℝ} (hr : 0 < r) {f : Torus → ℂ}
    (hf : AEStronglyMeasurable f haar) :
    (normAt r f) ^ r = ∫ x, ‖f x‖ ^ r ∂haar := by
  rw [normAt_moment hr hf, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
    inv_mul_cancel₀ hr.ne', Real.rpow_one]

private lemma holder_pair (f g : L2) {r s : ℝ} (hrs : r.HolderConjugate s)
    (hf : MemLp f (ENNReal.ofReal r) haar) (hg : MemLp g (ENNReal.ofReal s) haar) :
    ‖inner ℂ g f‖ ≤ normAt r f * normAt s g := by
  rw [L2.inner_def, normAt_moment hrs.pos hf.1, normAt_moment hrs.symm.pos hg.1]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj]
  simpa only [one_div] using integral_mul_norm_le_Lp_mul_Lq hrs hf hg

private lemma star_lp_add (f g : L2) : star (f + g) = star f + star g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (f + g), Lp.coeFn_star f, Lp.coeFn_star g,
    Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g)] with x h₁ h₂ h₃ h₄ h₅
  simp only [h₁, h₂, h₃, h₄, h₅, Pi.star_apply, Pi.add_apply, star_add]

private lemma star_lp_smul (c : ℂ) (f : L2) : star (c • f) = conj c • star f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_star f, Lp.coeFn_smul c f,
    Lp.coeFn_smul (conj c) (star f)] with x h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
  exact mul_comm _ _

private lemma continuous_star_lp : Continuous (star : L2 → L2) := by
  let J := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 haar
  have hJ : (star : L2 → L2) = J := by
    funext f
    apply Lp.ext
    filter_upwards [Lp.coeFn_star f, ContinuousLinearMap.coeFn_compLpL
      Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap f (p := 2) (μ := haar)]
      with x h₁ h₂
    rw [h₁, h₂]
    rfl
  rw [hJ]
  exact J.continuous

private lemma norm_star_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p haar) :
    ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star f), eLpNorm_star]

private def pair2 : L2 →ₗ[ℂ] L2 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun f g => inner ℂ (star g) (proj2 f))
    (fun f₁ f₂ g => by simp [inner_add_right])
    (fun c f g => by simp [inner_smul_right])
    (fun f g₁ g₂ => by rw [star_lp_add, inner_add_left])
    (fun c f g => by rw [star_lp_smul, inner_smul_left]; simp)

private lemma pair2_apply (f g : L2) : pair2 f g = inner ℂ (star g) (proj2 f) := rfl

private lemma pair2_continuous {X : Type*} [TopologicalSpace X] (f g : X → L2)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => pair2 (f x) (g x)) := by
  simp only [pair2_apply]
  exact (continuous_star_lp.comp hg).inner (proj2.continuous.comp hf)

private def simplePair : SFunc →ₗ[ℂ] SFunc →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun f g => pair2 (simpleLp 2 f) (simpleLp 2 g))
    (fun f₁ f₂ g => by simp) (fun c f g => by simp)
    (fun f g₁ g₂ => by simp) (fun c f g => by simp)

private lemma simplePair_apply (f g : SFunc) :
    simplePair f g = pair2 (simpleLp 2 f) (simpleLp 2 g) := rfl

private lemma normAt_star_lp (r : ℝ) (f : L2) : normAt r (star f : L2) = normAt r f := by
  rw [normAt_congr (Lp.coeFn_star f) (Lp.aestronglyMeasurable f).star]
  simp only [← toReal_eLpNorm (Lp.aestronglyMeasurable f),
    ← toReal_eLpNorm (Lp.aestronglyMeasurable f).star, eLpNorm_star]

private lemma simplePair_endpoints {r s : ℝ} (hrs : r.HolderConjugate s) (h : 2 ≤ r)
    (C : ℝ)
    (hBound : ∀ a, lpNorm (render (upper 0 a)) (ENNReal.ofReal r) haar ≤
      C * lpNorm (render a) (ENNReal.ofReal r) haar) (f g : SFunc) :
    ‖simplePair f g‖ ≤ C * normAt r f * normAt s g ∧
    ‖simplePair f g‖ ≤ C * normAt s f * normAt r g := by
  let r' := ENNReal.ofReal r
  let : Fact (1 ≤ r') := ⟨by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have h2 : (2 : ℝ≥0∞) ≤ r' := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (p := 2) h
  have hBound' : ∀ a, ‖evalLp r' (upper 0 a)‖ ≤ C * ‖evalLp r' a‖ := by
    intro a
    simp only [evalLp_apply, norm_cont_toLp]
    exact hBound a
  have hProjection (u : L2) (v : Lp ℂ r' haar) (hv : inclLp h2 v = u) :
      MemLp (proj2 u) r' haar ∧ normAt r (proj2 u) ≤ C * ‖v‖ := by
    rw [← hv, proj2_incl (by simp [r']) h2 ⟨C, hBound'⟩]
    rw [inclLp_coe]
    let w := extendScale r' projectionSymbol v
    change MemLp (⇑w) r' haar ∧ normAt r (⇑w) ≤ C * ‖v‖
    refine ⟨Lp.memLp w, ?_⟩
    rw [normAt_lp]
    exact LinearMap.norm_extendOfNorm_apply_le (dense_evalLp r' (by simp [r'])) C hBound' v
  have hF := hProjection (simpleLp 2 f) (simpleLp r' f) (inclLp_simple h2 f)
  have hG := hProjection (star (simpleLp 2 g)) (star (simpleLp r' g)) (by
    apply Lp.ext
    rw [inclLp_coe]
    exact (Lp.coeFn_star (simpleLp r' g)).trans <|
      ((simpleLp_ae r' g).fun_comp star).trans <|
        ((Lp.coeFn_star (simpleLp 2 g)).trans ((simpleLp_ae 2 g).fun_comp star)).symm)
  have hnorm (f : SFunc) : ‖simpleLp r' f‖ = normAt r f := by
    rw [← normAt_lp r]
    exact normAt_congr (simpleLp_ae r' f) f.aestronglyMeasurable
  have hSF {u : ℝ} (f : SFunc) : MemLp (simpleLp 2 f) (ENNReal.ofReal u) haar :=
    (f.memLp_of_isFiniteMeasure _ haar).ae_eq (simpleLp_ae 2 f).symm
  simp only [simplePair_apply, pair2_apply]
  constructor
  · have hstar : MemLp (star (simpleLp 2 g) : L2) (ENNReal.ofReal s) haar :=
      (hSF g).star.ae_eq (Lp.coeFn_star _).symm
    refine (holder_pair (proj2 (simpleLp 2 f)) (star (simpleLp 2 g)) hrs hF.1 hstar).trans ?_
    rw [normAt_star_lp, normAt_congr (simpleLp_ae 2 g) g.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_right (hnorm f ▸ hF.2) lpNorm_nonneg
  · rw [← proj2_selfAdjoint]
    refine (holder_pair (simpleLp 2 f) (proj2 (star (simpleLp 2 g))) hrs.symm (hSF f) hG.1).trans ?_
    rw [normAt_congr (simpleLp_ae 2 f) f.aestronglyMeasurable]
    have hG' : normAt r (proj2 (star (simpleLp 2 g))) ≤ C * normAt r g := by
      simpa only [norm_star_lp, hnorm] using hG.2
    calc
      _ ≤ normAt s f * (C * normAt r g) := mul_le_mul_of_nonneg_left hG' lpNorm_nonneg
      _ = _ := by ring

/- For interpolation, keep the phase of each simple-function value fixed and deform its modulus
   by a complex power. The two boundary exponents give unit norms after normalization. -/
private def deform (c z : ℂ) : ℂ := by
  classical
  exact if c = 0 then 0 else c / (‖c‖ : ℂ) * (‖c‖ : ℂ) ^ z

private lemma deform_one (c : ℂ) : deform c 1 = c := by
  by_cases hc : c = 0 <;> simp [deform, hc]

private lemma norm_deform (c z : ℂ) (hz : 0 < z.re) :
    ‖deform c z‖ = ‖c‖ ^ z.re := by
  by_cases hc : c = 0
  · simp [deform, hc, Real.zero_rpow hz.ne']
  · rw [deform, if_neg hc, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_pos_iff.mpr hc).ne', one_mul]
    exact Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hc) z

private lemma deform_diff (c : ℂ) : Differentiable ℂ (deform c) := by
  by_cases hc : c = 0
  · have he : deform c = fun _ : ℂ => (0 : ℂ) := by
      funext z
      simp [deform, hc]
    rw [he]
    exact differentiable_const _
  · have hc' : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hc).ne'
    have he : deform c = fun z => c / (‖c‖ : ℂ) * Complex.exp (Complex.log (‖c‖ : ℂ) * z) := by
      funext z
      rw [deform, if_neg hc, Complex.cpow_def_of_ne_zero hc']
    rw [he]
    fun_prop

private def affine (u v : ℝ) (z : ℂ) : ℂ := (u : ℂ) + z * ((v-u : ℝ) : ℂ)

private lemma affine_re (u v : ℝ) (z : ℂ) : (affine u v z).re = u + z.re * (v-u) := by
  simp [affine, Complex.mul_re]

private lemma affine_real (u v t : ℝ) : affine u v (t : ℂ) = ((u + t*(v-u) : ℝ) : ℂ) := by
  simp only [affine, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]

private def family (f : SFunc) (u v : ℝ) (z : ℂ) : SFunc :=
  f.map fun c => deform c (affine u v z)

private def fibre (f : SFunc) (c : ℂ) : SFunc :=
  (SimpleFunc.const Torus 1).restrict (f ⁻¹' {c})

private lemma family_sum (f : SFunc) (u v : ℝ) (z : ℂ) :
    family f u v z = ∑ c ∈ f.range, deform c (affine u v z) • fibre f c := by
  classical
  ext x
  change deform (f x) (affine u v z) = _
  rw [show (∑ c ∈ f.range, deform c (affine u v z) • fibre f c) x =
      ∑ c ∈ f.range, (deform c (affine u v z) • fibre f c) x by
    let ev : SFunc →+ ℂ :=
      { toFun := fun g => g x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_sum ev _ _]
  simp only [SimpleFunc.smul_apply, fibre, SimpleFunc.restrict_apply _ (f.measurableSet_preimage _),
    SimpleFunc.const_apply, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, smul_eq_mul]
  symm
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

private lemma family_norm (f : SFunc) {P R u v : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hf : normAt P f = 1) (z : ℂ) (hz : (affine u v z).re * R = P) :
    normAt R (family f u v z) = 1 := by
  have hpos : 0 < (affine u v z).re := by
    by_contra! h
    nlinarith
  have hmoment := moment_normAt hP f.aestronglyMeasurable
  rw [hf, Real.one_rpow] at hmoment
  rw [normAt_moment hR (family f u v z).aestronglyMeasurable]
  simp only [family, SimpleFunc.map_apply, norm_deform _ _ hpos, ← Real.rpow_mul (norm_nonneg _),
    hz, ← hmoment, Real.one_rpow]

private lemma family_at (f : SFunc) {u v t : ℝ} (h : u+t*(v-u) = 1) :
    family f u v (t : ℂ) = f := by
  ext x
  simp [family, affine_real, h, deform_one]

private lemma affine_bounds {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (z : ℂ)
    (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    0 < (affine u v z).re ∧ (affine u v z).re ≤ max u v := by
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  rw [affine_re]
  have lo := le_min hu.le hv.le
  have hmin : 0 < min u v := lt_min hu hv
  have h1 := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr (min_le_left u v))
  have h2 := mul_nonneg hz.1 (sub_nonneg.mpr (min_le_right u v))
  have h3 := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr (le_max_left u v))
  have h4 := mul_nonneg hz.1 (sub_nonneg.mpr (le_max_right u v))
  constructor <;> linarith

private lemma deform_bound (c : ℂ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (z : ℂ)
    (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖deform c (affine u v z)‖ ≤ max 1 (‖c‖ ^ max u v) := by
  obtain ⟨hpos, hle⟩ := affine_bounds hu hv z hz
  rw [norm_deform _ _ hpos]
  by_cases hc : ‖c‖ ≤ 1
  · exact (Real.rpow_le_one (norm_nonneg _) hc hpos.le).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hc) hle).trans (le_max_right _ _)

private lemma interpolated_normalized
    (B : SFunc →ₗ[ℂ] SFunc →ₗ[ℂ] ℂ) {r s p q t C : ℝ}
    (hrs : r.HolderConjugate s) (hpq : p.HolderConjugate q)
    (ht : t ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hp : p/s + t*(p/r - p/s) = 1) (hq : q/r + t*(q/s - q/r) = 1)
    (h0 : ∀ f g : SFunc, ‖B f g‖ ≤ C * normAt s f * normAt r g)
    (h1 : ∀ f g : SFunc, ‖B f g‖ ≤ C * normAt r f * normAt s g)
    (f g : SFunc) (hf : normAt p f = 1) (hg : normAt q g = 1) : ‖B f g‖ ≤ C := by
  classical
  let F : ℂ → ℂ := fun z => B (family f (p/s) (p/r) z) (family g (q/r) (q/s) z)
  have hsum (z : ℂ) :
      F z = ∑ c ∈ f.range, ∑ d ∈ g.range,
        deform c (affine (p/s) (p/r) z) * deform d (affine (q/r) (q/s) z) *
          B (fibre f c) (fibre g d) := by
    simp only [F, family_sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hdiff : Differentiable ℂ F := by
    rw [funext hsum]
    apply Differentiable.fun_sum
    intro c _
    apply Differentiable.fun_sum
    intro d _
    have hc : Differentiable ℂ (fun z => deform c (affine (p/s) (p/r) z)) :=
      (deform_diff c).comp (by unfold affine; fun_prop)
    have hd : Differentiable ℂ (fun z => deform d (affine (q/r) (q/s) z)) :=
      (deform_diff d).comp (by unfold affine; fun_prop)
    fun_prop
  have hstrip : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ c ∈ f.range, ∑ d ∈ g.range,
      max 1 (‖c‖ ^ max (p/s) (p/r)) * max 1 (‖d‖ ^ max (q/r) (q/s)) *
        ‖B (fibre f c) (fibre g d)‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖F z‖ ≤ _
    rw [hsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    simp only [norm_mul]
    gcongr
    · exact deform_bound c (div_pos hpq.pos hrs.symm.pos) (div_pos hpq.pos hrs.pos) z hz
    · exact deform_bound d (div_pos hpq.symm.pos hrs.pos) (div_pos hpq.symm.pos hrs.symm.pos) z hz
  have hzero (z : ℂ) (hz : z.re = 0) : ‖F z‖ ≤ C := by
    refine (h0 _ _).trans ?_
    change C * normAt s (family f (p/s) (p/r) z) * normAt r (family g (q/r) (q/s) z) ≤ C
    rw [family_norm f hpq.pos hrs.symm.pos hf _ (by rw [affine_re, hz, zero_mul, add_zero]; exact div_mul_cancel₀ _ hrs.symm.ne_zero),
      family_norm g hpq.symm.pos hrs.pos hg _ (by rw [affine_re, hz, zero_mul, add_zero]; exact div_mul_cancel₀ _ hrs.ne_zero), mul_one, mul_one]
  have hone (z : ℂ) (hz : z.re = 1) : ‖F z‖ ≤ C := by
    refine (h1 _ _).trans ?_
    change C * normAt r (family f (p/s) (p/r) z) * normAt s (family g (q/r) (q/s) z) ≤ C
    rw [family_norm f hpq.pos hrs.pos hf _ (by rw [affine_re, hz, one_mul, add_sub_cancel]; exact div_mul_cancel₀ _ hrs.ne_zero),
      family_norm g hpq.symm.pos hrs.symm.pos hg _ (by rw [affine_re, hz, one_mul, add_sub_cancel]; exact div_mul_cancel₀ _ hrs.symm.ne_zero),
      mul_one, mul_one]
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F
    (z := (t : ℂ)) (by exact ht) hdiff.diffContOnCl hstrip hzero hone
  simp only [Complex.ofReal_re] at h
  rw [← Real.rpow_add_of_nonneg hC (sub_nonneg.mpr ht.2) ht.1,
    sub_add_cancel, Real.rpow_one] at h
  simpa only [F, family_at f hp, family_at g hq] using h


private lemma normAt_smul (r : ℝ) (c : ℂ) (f : SFunc) :
    normAt r (c • f : SFunc) = ‖c‖ * normAt r f := by
  simp only [normAt, SimpleFunc.coe_smul, lpNorm_const_smul, coe_nnnorm]

private lemma simpleLp_zero_of_normAt {r : ℝ} (hr : 0 < r) (f : SFunc)
    (hf : normAt r f = 0) : simpleLp 2 f = 0 := by
  apply Lp.ext
  have h := (lpNorm_eq_zero (f.memLp_of_isFiniteMeasure (ENNReal.ofReal r) haar)
    (by positivity)).mp hf
  exact (simpleLp_ae 2 f).trans (h.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := haar)).symm)

private lemma interpolation_parameters {r s p q : ℝ}
    (hrs : r.HolderConjugate s) (hpq : p.HolderConjugate q) (hpr : p < r) (hqr : q < r) :
    ∃ t ∈ Icc (0 : ℝ) 1, p/s + t*(p/r-p/s) = 1 ∧ q/r + t*(q/s-q/r) = 1 := by
  have hrp : r⁻¹ < p⁻¹ := inv_lt_inv₀ hrs.pos hpq.pos |>.2 hpr
  have hrq : r⁻¹ < q⁻¹ := inv_lt_inv₀ hrs.pos hpq.symm.pos |>.2 hqr
  have hps : p⁻¹ < s⁻¹ := by linarith [hrs.inv_add_inv_eq_one, hpq.inv_add_inv_eq_one]
  let t := (s⁻¹ - p⁻¹) / (s⁻¹ - r⁻¹)
  have hden : 0 < s⁻¹ - r⁻¹ := by linarith
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
  refine ⟨t, ht, ?_⟩
  have he : t * (s⁻¹ - r⁻¹) = s⁻¹ - p⁻¹ := div_mul_cancel₀ _ hden.ne'
  have heP : (s⁻¹ + t * (r⁻¹ - s⁻¹)) = p⁻¹ := by linarith
  have heQ : (r⁻¹ + t * (s⁻¹ - r⁻¹)) = q⁻¹ := by
    linarith [hrs.inv_add_inv_eq_one, hpq.inv_add_inv_eq_one]
  constructor
  · calc
      p/s + t*(p/r-p/s) = p * (s⁻¹ + t*(r⁻¹-s⁻¹)) := by simp only [div_eq_mul_inv]; ring
      _ = 1 := by rw [heP, mul_inv_cancel₀ hpq.ne_zero]
  · calc
      q/r + t*(q/s-q/r) = q * (r⁻¹ + t*(s⁻¹-r⁻¹)) := by simp only [div_eq_mul_inv]; ring
      _ = 1 := by rw [heQ, mul_inv_cancel₀ hpq.symm.ne_zero]

private lemma simplePair_interpolate {r s p q : ℝ}
    (hrs : r.HolderConjugate s) (hpq : p.HolderConjugate q) (hr : 2 ≤ r) (hpr : p < r) (hqr : q < r)
    (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ a, normAt r (render (upper 0 a)) ≤ C * normAt r (render a))
    (f g : SFunc) : ‖simplePair f g‖ ≤ C * normAt p f * normAt q g := by
  obtain ⟨t, ht, hP, hQ⟩ := interpolation_parameters hrs hpq hpr hqr
  have hf : 0 ≤ normAt p f := lpNorm_nonneg
  have hg : 0 ≤ normAt q g := lpNorm_nonneg
  obtain hf | hf := hf.eq_or_lt
  · simp [simplePair_apply, simpleLp_zero_of_normAt hpq.pos f hf.symm, hf.symm]
  obtain hg | hg := hg.eq_or_lt
  · simp [simplePair_apply, simpleLp_zero_of_normAt hpq.symm.pos g hg.symm, hg.symm]
  let a := normAt p f
  let b := normAt q g
  have hf' : normAt p ((((a⁻¹ : ℝ) : ℂ)) • f : SFunc) = 1 := by
    rw [normAt_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hf.ne'
  have hg' : normAt q ((((b⁻¹ : ℝ) : ℂ)) • g : SFunc) = 1 := by
    rw [normAt_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hg.ne'
  have h := interpolated_normalized simplePair hrs hpq ht hC hP hQ
    (fun f g => (simplePair_endpoints hrs hr C hBound f g).2)
    (fun f g => (simplePair_endpoints hrs hr C hBound f g).1) _ _ hf' hg'
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real] at h
  have ha : ‖a⁻¹‖ = a⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hf.le)
  have hb : ‖b⁻¹‖ = b⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hg.le)
  rw [ha, hb] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ a*b by dsimp [a, b]; positivity)
  calc
    ‖simplePair f g‖ = (a*b) * (b⁻¹ * (a⁻¹ * ‖simplePair f g‖)) := by
      field_simp [show a ≠ 0 from hf.ne', show b ≠ 0 from hg.ne']
    _ ≤ a*b*C := h'
    _ = C * normAt p f * normAt q g := by dsimp [a, b]; ring

private lemma ofReal_one_le {r : ℝ} (hr : 1 ≤ r) : 1 ≤ ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hr

private lemma pair2_interpolate {r s p q : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hrs : r.HolderConjugate s) (hpq : p.HolderConjugate q) (hr : 2 ≤ r)
    (hpr : p < r) (hqr : q < r) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ a, normAt r (render (upper 0 a)) ≤ C * normAt r (render a))
    (f g : Lp ℂ (ENNReal.ofReal r) haar) :
    ‖pair2 (inclLp (show (2 : ℝ≥0∞) ≤ ENNReal.ofReal r by exact_mod_cast ENNReal.ofReal_le_ofReal hr) f)
        (inclLp (show (2 : ℝ≥0∞) ≤ ENNReal.ofReal r by exact_mod_cast ENNReal.ofReal_le_ofReal hr) g)‖
      ≤ C * normAt p f * normAt q g := by
  have hp : Fact (1 ≤ ENNReal.ofReal p) := ⟨ofReal_one_le hpq.lt.le⟩
  have hq : Fact (1 ≤ ENNReal.ofReal q) := ⟨ofReal_one_le hpq.symm.lt.le⟩
  have hpe := ENNReal.ofReal_le_ofReal hpr.le
  have hqe := ENNReal.ofReal_le_ofReal hqr.le
  have h2e : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by exact_mod_cast ENNReal.ofReal_le_ofReal hr
  change ‖pair2 (inclLp h2e f) (inclLp h2e g)‖ ≤ C * normAt p f * normAt q g
  rw [← inclLp_coe hpe f, ← inclLp_coe hqe g, normAt_lp, normAt_lp]
  refine (dense_simpleLp (ENNReal.ofReal r) (by simp)).induction_on₂ ?_ ?_ f g
  · apply isClosed_le
    · apply Continuous.norm
      exact pair2_continuous _ _ ((inclLp h2e).continuous.comp continuous_fst)
        ((inclLp h2e).continuous.comp continuous_snd)
    · fun_prop
  · intro F G
    rw [inclLp_simple, inclLp_simple, inclLp_simple, inclLp_simple, ← simplePair_apply,
      ← normAt_lp p, ← normAt_lp q,
      normAt_congr (simpleLp_ae _ F) F.aestronglyMeasurable,
      normAt_congr (simpleLp_ae _ G) G.aestronglyMeasurable]
    exact simplePair_interpolate hrs hpq hr hpr hqr C hC hBound F G

/- This weight realizes equality in the dual norm test for a continuous polynomial. -/
private def normingWeight (p : ℝ) (c : ℂ) : ℂ :=
  conj c * (‖c‖ ^ (p-2) : ℝ)

private lemma weight_norm {p : ℝ} (hp : 1 < p) (c : ℂ) :
    ‖normingWeight p c‖ = ‖c‖ ^ (p-1) := by
  by_cases hc : c = 0
  · simp [hc, normingWeight, Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [normingWeight, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg c) _)]
    calc
      _ = ‖c‖ ^ (1:ℝ) * ‖c‖ ^ (p-2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (norm_pos_iff.mpr hc)]; congr 1; ring

private lemma weight_product (p : ℝ) (hp : 0 < p) (c : ℂ) :
    c * normingWeight p c = ((‖c‖ ^ p : ℝ) : ℂ) := by
  by_cases hc : c = 0
  · simp [hc, Real.zero_rpow hp.ne']
  · rw [normingWeight, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, ← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hc)]
    ring_nf

private lemma weight_mem (p : ℝ) (hp : 1 < p) (f : ContinuousMap Torus ℂ) (r : ℝ≥0∞) :
    MemLp (fun x => normingWeight p (f x)) r haar := by
  apply MemLp.mono_exponent (q := ⊤) _ le_top
  have hm : Measurable (fun x => normingWeight p (f x)) := by
    unfold normingWeight
    fun_prop
  apply memLp_top_of_bound hm.aestronglyMeasurable (‖f‖ ^ (p-1))
  exact .of_forall fun x => by
    rw [weight_norm hp]
    exact Real.rpow_le_rpow (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f x) (by linarith)

private lemma pair2_integral (f g : L2) :
    pair2 f g = ∫ x : Torus, (proj2 f) x * g x ∂haar := by
  rw [pair2_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star g] with x hx
  rw [RCLike.inner_apply, hx]
  change _ * star (star (g x)) = _
  rw [star_star]

private lemma upper_at_real (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : Trig, normAt p (render (upper 0 a)) ≤ C * normAt p (render a) := by
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max 2 (max p q)) (by norm_num : 1 < (2 : ℝ))
  let r : ℝ := 2^(k+1)
  have hr0 : max 2 (max p q) < r := hk.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hr : 2 ≤ r := (le_max_left _ _).trans hr0.le
  have hpr : p < r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr0
  have hqr : q < r := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hr0
  let s := r.conjExponent
  have hrs : r.HolderConjugate s := Real.HolderConjugate.conjExponent (by linarith)
  obtain ⟨C, hC, hb⟩ := upper_dyadic k
  refine ⟨C, hC, ?_⟩
  intro a
  let f := render a
  let u := render (upper 0 a)
  let w : Torus → ℂ := fun x => normingWeight p (u x)
  let r' := ENNReal.ofReal r
  let : Fact (1 ≤ r') := ⟨ofReal_one_le (by linarith only [hr])⟩
  let fw : Lp ℂ r' haar := evalLp r' a
  let gw : Lp ℂ r' haar := (weight_mem p hp u r').toLp w
  have fa : (fw : Torus → ℂ) =ᵐ[haar] f := ContinuousMap.coeFn_toLp haar f
  have ga : (gw : Torus → ℂ) =ᵐ[haar] w := (weight_mem p hp u r').coeFn_toLp
  have h2e : (2 : ℝ≥0∞) ≤ r' := by exact_mod_cast ENNReal.ofReal_le_ofReal hr
  have hi := pair2_interpolate hrs hpq hr hpr hqr C (by linarith) hb fw gw
  change ‖pair2 (inclLp h2e fw) (inclLp h2e gw)‖ ≤ C * normAt p fw * normAt q gw at hi
  rw [normAt_congr fa f.continuous.aestronglyMeasurable,
    normAt_congr ga (weight_mem p hp u r').1, pair2_integral, inclLp_eval, proj2_eval] at hi
  have hI : (∫ x : Torus, evalLp 2 (upper 0 a) x * inclLp h2e gw x ∂haar) =
      ((∫ x : Torus, ‖u x‖ ^ p ∂haar : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp haar u (p := 2) (𝕜 := ℂ), ga] with x hx hx'
    change ContinuousMap.toLp 2 haar ℂ u x = u x at hx
    rw [inclLp_coe]
    change ContinuousMap.toLp 2 haar ℂ u x * gw x = _
    rw [hx, hx']
    exact weight_product p hpq.pos (u x)
  rw [hI, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => by positivity),
    ← moment_normAt hpq.pos u.continuous.aestronglyMeasurable] at hi
  have hw : normAt q w = normAt p u ^ (p-1) := by
    rw [normAt_moment hpq.symm.pos (weight_mem p hp u r').1]
    have hh (x : Torus) : ‖w x‖ ^ q = ‖u x‖ ^ p := by
      change ‖normingWeight p (u x)‖ ^ q = _
      rw [weight_norm hp, ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
    rw [show (∫ x : Torus, ‖w x‖ ^ q ∂haar) = ∫ x : Torus, ‖u x‖ ^ p ∂haar from
      integral_congr_ae (.of_forall hh)]
    rw [← moment_normAt hpq.pos u.continuous.aestronglyMeasurable,
      ← Real.rpow_mul lpNorm_nonneg, ← div_eq_mul_inv, hpq.div_conj_eq_sub_one]
  rw [hw] at hi
  change normAt p u ≤ C * normAt p f
  by_cases hu : normAt p u = 0
  · rw [hu]
    exact mul_nonneg (by linarith) lpNorm_nonneg
  · have hpos : 0 < normAt p u := lt_of_le_of_ne lpNorm_nonneg (Ne.symm hu)
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hpos (p-1))
    calc
      normAt p u * normAt p u ^ (p-1) = normAt p u ^ p := by
        calc
          _ = normAt p u ^ (1:ℝ) * normAt p u ^ (p-1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hpos, show (1:ℝ) + (p-1) = p by ring]
      _ ≤ _ := hi

end
end OMA.S_mo_390335

open OMA.S_mo_390335 in
theorem OMA.solution : type_of% @OMA.S_mo_390335.main := by
  intro p hp hpt
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  have hp' : 1 < p.toReal := by
    exact ENNReal.toReal_lt_toReal (by simp) hpt.ne |>.2 hp
  obtain ⟨C, hC, h⟩ := upper_at_real p.toReal hp'
  have hKernel (a : Trig) : ‖evalLp p (upper 0 a)‖ ≤ C * ‖evalLp p a‖ := by
    simp only [evalLp_apply, norm_cont_toLp]
    simpa only [normAt, ENNReal.ofReal_toReal hpt.ne] using h a
  refine ⟨C, by linarith, ?_⟩
  intro m B hBpos hm hB h0
  have hbound := variation_bound p C (by linarith) hKernel m B hm hB h0
  have hi (a : Trig) : scale (fun _ => 1) a = a := by ext; simp
  have horig (a : ℤ →₀ ℂ) : evalLp p (AddMonoidAlgebra.ofCoeff a) =
      ContinuousMap.toLp p haar ℂ (polynomial (fun _ => 1) a) := by
    rw [evalLp_apply, ← render_scale (fun _ => 1) (AddMonoidAlgebra.ofCoeff a), hi]
  have hmod (a : ℤ →₀ ℂ) : evalLp p (scale m (AddMonoidAlgebra.ofCoeff a)) =
      ContinuousMap.toLp p haar ℂ (polynomial m a) := by rw [evalLp_apply, render_scale]
  refine ⟨fun a => ?_, extendScale p m, ?_, fun a => ?_, ?_⟩
  · rw [← horig, ← hmod]
    exact hbound _
  · exact LinearMap.opNorm_extendOfNorm_le (dense_evalLp p hpt.ne)
      (mul_nonneg (by linarith) hBpos.le) hbound
  · rw [← horig, ← hmod]
    exact extendScale_eval p hpt.ne m ⟨_, hbound⟩ _
  · intro f n
    change coefficient p n (extendScale p m f) = m n * coefficient p n f
    refine (dense_evalLp p hpt.ne).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a
    rw [extendScale_eval p hpt.ne m ⟨_, hbound⟩, coefficient_apply, coefficient_apply,
      evalLp_coeff, evalLp_coeff, scale_coeff]

