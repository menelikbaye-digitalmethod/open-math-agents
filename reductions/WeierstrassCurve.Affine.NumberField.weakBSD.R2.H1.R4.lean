import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R4 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1
-- Credit: @csjune
--
-- Decomposes Hasse-Weil meromorphic continuation over number fields orthogonally to R1/R2/R3 along
-- the proved Langlands / archimedean frontier and short integral Weierstrass models:
--   H1: finite-field odd-characteristic Hasse bound ((q + 1 - #W(F_q))^2 <= 4q for char F != 2;
--       Hasse 1936, Manin 1956);
--   H2 ([K : Q] = 1): rational weight-2 Gamma_0(N) CuspForm modularity for short integral curves
--       y^2 = x^3 + A x + B over Q with A, B : Z (Wiles 1995; Breuil-Conrad-Diamond-Taylor 2001);
--   H3 (2 <= [K : Q], IsTotallyReal K or CM field): Brauer entire-quotient continuation
--       F(x) = G(x) * W.LSeries x along the real ray x > 3 for short integral curves
--       y^2 = x^3 + A x + B with A, B : O_K (proved unconditionally by Barnet-Lamb-Gee-Geraghty-Taylor
--       2014, JAMS, and Allen-Calegari-Caraiani-Gee-Helm-Le Hung-Newton-Scholze-Taylor-Thorne 2023,
--       Annals of Math.; covers every quadratic field [K : Q] = 2 automatically, proved in-file);
--   H4 (3 <= [K : Q], non-totally-real and non-CM fields, e.g. mixed cubic Q(cbrt(2))):
--       multivariable hyper-Bessel small-argument theta asymptotic for short integral curves
--       y^2 = x^3 + A x + B with A, B : O_K.
--
-- Proved unconditionally in-file (zero auxiliary defs):
--   1. Full VariableChange invariance LFunction_variableChange across all DVR minimal models and
--      adic completions (including above 2 and 3) plus short integral model reduction over O_K & Z,
--      and field-isomorphism invariance LFunction_map (following @samuelkahessay and @ijohanne).
--   2. Automatic classification of all quadratic number fields ([K : Q] = 2) into TotallyReal union CM.
--   3. Complete proof that H1 implies AnalyticOnNhd C W.LSeries {s | 3/2 < s.re} over every number
--      field K (handling places above 2 via |c_m| <= ((11/8)*q)^m with (11/8)/sqrt(2) <= 63/64 < 1,
--      odd places via complex-root factorization |c_m| <= (m+1)*q^(m/2), and Dedekind zeta residues).
--   4. Entire Mellin continuation for CuspForm (H2), meromorphic quotient continuation from the
--      real ray x > 3 (H3), and multivariable hyper-Bessel Mellin meromorphic continuation (H4).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4

section
section
open WeierstrassCurve WeierstrassCurve.Affine
private theorem points_map_equiv {K F : Type*} [Field K] [Field F] [DecidableEq K] [DecidableEq F]
    (e : K ≃+* F) (E : Affine K) :
    Nonempty (E.Point ≃+ (E.map e.toRingHom).toAffine.Point) := by
  letI : Algebra K F := e.toRingHom.toAlgebra
  let f := Point.map (W' := E) (Algebra.ofId K F)
  have hb : Function.Bijective f := by
    refine ⟨Point.map_injective _, ?_⟩
    rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    · obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      exact ⟨.some x y ((E.baseChange_nonsingular (Algebra.ofId K F).injective ..).mp h), rfl⟩
  exact ⟨AddEquiv.ofBijective f hb⟩
end

section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
section
variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
private lemma heightOneEquiv_exists (e : R ≃+* S) :
    ∃ p : HeightOneSpectrum R ≃ HeightOneSpectrum S, ∀ v, (p v).asIdeal = v.asIdeal.map e := by
  let f (v : HeightOneSpectrum R) : HeightOneSpectrum S :=
    .ofPrime (Ideal.map_prime_of_equiv e v.prime v.ne_bot)
  let g (w : HeightOneSpectrum S) : HeightOneSpectrum R :=
    .ofPrime (Ideal.map_prime_of_equiv e.symm w.prime w.ne_bot)
  refine ⟨⟨f, g, ?_, ?_⟩, fun _ ↦ rfl⟩
  · intro v
    apply HeightOneSpectrum.ext
    change (v.asIdeal.map e).map e.symm = _
    rw [Ideal.map_symm, Ideal.comap_map_of_bijective _ e.bijective]
  · intro v
    apply HeightOneSpectrum.ext
    change (v.asIdeal.map e.symm).map e = _
    rw [Ideal.map_symm, Ideal.map_comap_of_surjective _ e.surjective]

private lemma intValuation_equiv (e : R ≃+* S) {v : HeightOneSpectrum R} {w : HeightOneSpectrum S}
    (hw : w.asIdeal = v.asIdeal.map e) (a : R) : w.intValuation (e a) = v.intValuation a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  let g : Ideal R ≃* Ideal S :=
    { (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.toEquiv with
      map_mul' := fun I J ↦ Ideal.map_mul _ _ _ }
  have h := multiplicity_map_eq g (a := v.asIdeal) (b := Ideal.span {a})
  change multiplicity (v.asIdeal.map e) ((Ideal.span {a}).map e) = _ at h
  rw [Ideal.map_span, Set.image_singleton] at h
  rw [w.intValuation_eq_exp_neg_multiplicity (by simpa using ha),
    v.intValuation_eq_exp_neg_multiplicity ha, hw, h]

private lemma valuation_equiv {K F : Type*} [Field K] [Field F]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    {v : HeightOneSpectrum R} {w : HeightOneSpectrum S} (hw : w.asIdeal = v.asIdeal.map d)
    (a : K) : w.valuation F (e a) = v.valuation K a := by
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective R a
  simp only [map_div₀, hc, valuation_of_algebraMap, intValuation_equiv d hw]
end
end

section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MonoidWithZeroHom
open scoped WithZero Topology WithZeroTopology
private lemma continuous_of_val_eq {A B : Type*} [Field A] [Field B]
    [va : Valued A ℤᵐ⁰] [vb : Valued B ℤᵐ⁰] (f : A ≃+* B)
    (hf : ∀ x, vb.v (f x) = va.v x) : Continuous f := by
  apply (uniformContinuous_of_continuousAt_zero f.toRingHom ?_).continuous
  simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
  intro γ
  obtain ⟨y, hy⟩ := ValueGroup₀.restrict₀_surjective (.ofClass vb.v) γ.val
  change vb.v.restrict y = _ at hy
  have hy0 : y ≠ 0 := by intro h; subst y; exact γ.ne_zero (by simpa using hy.symm)
  use Units.mk0 (va.v.restrict (f.symm y)) (by simp [hy0])
  intro x hx
  change va.v.restrict x < va.v.restrict (f.symm y) at hx
  change vb.v.restrict (f x) < γ.val
  rw [← hy, Valuation.restrict_lt_iff, hf]
  simpa [Valuation.restrict_lt_iff, ← hf (f.symm y)] using hx

private lemma completions_equiv {R S K F : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [IsDedekindDomain S] [Field F] [Algebra S F] [IsFractionRing S F]
    (e : K ≃+* F) (v : HeightOneSpectrum R) (w : HeightOneSpectrum S)
    (hv : ∀ x, w.valuation F (e x) = v.valuation K x) :
    ∃ g : v.adicCompletion K ≃+* w.adicCompletion F,
      (∀ x, g (algebraMap K _ x) = algebraMap F _ (e x)) ∧
      ∃ d : v.adicCompletionIntegers K ≃+* w.adicCompletionIntegers F,
        ∀ x, g (algebraMap _ _ x) = algebraMap _ _ (d x) := by
  let f := WithVal.congr (v.valuation K) (w.valuation F) e
  have h : ∀ x, Valued.v (f x) = Valued.v x := fun x ↦ hv x.ofVal
  have hf := continuous_of_val_eq f h
  have hi := continuous_of_val_eq f.symm (fun x ↦ by simpa using (h (f.symm x)).symm)
  let c := UniformSpace.Completion.mapRingEquiv f hf hi
  let g := ((adicCompletion.equiv K v).trans c).trans (adicCompletion.equiv F w).symm
  have hg (x : K) : g (algebraMap K _ x) = algebraMap F _ (e x) := by
    apply adicCompletion.ext
    exact UniformSpace.Completion.mapRingHom_coe (f := f.toRingHom) hf (WithVal.toVal _ x)
  have hcont : Continuous g :=
    (adicCompletion.continuous_ofCompletion F w).comp
      (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion K v))
  have hval (x : v.adicCompletion K) : Valued.v (g x) = Valued.v x := by
    refine (denseRange_algebraMap K v).induction_on (p := fun z ↦ Valued.v (g z) = Valued.v z) x ?_ ?_
    · exact isClosed_eq ((Valued.continuous_valuation_of_surjective
        (valuedAdicCompletion_surjective F w)).comp hcont)
        (Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective K v))
    · intro a
      rw [hg]
      exact (valuedAdicCompletion_eq_valuation' _ _).trans
        ((hv a).trans (valuedAdicCompletion_eq_valuation' _ _).symm)
  let d : v.adicCompletionIntegers K ≃+* w.adicCompletionIntegers F :=
    { toFun := fun x ↦ ⟨g x, (hval x).le.trans x.property⟩
      invFun := fun y ↦ ⟨g.symm y, by
        change Valued.v (g.symm y) ≤ 1
        rw [← hval (g.symm y), g.apply_symm_apply]
        exact y.property⟩
      left_inv := fun _ ↦ Subtype.ext (g.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (g.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (g.map_add _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (g.map_mul _ _) }
  exact ⟨g, hg, d, fun _ ↦ rfl⟩
end

section
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative Polynomial

section

section DVRMinimal

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_le_one_of_isIntegral (W : WeierstrassCurve K) [IsIntegral R W] :
    valuation K (maximalIdeal R) W.a₁ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₂ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₃ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₄ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₆ ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← integralModel_a₁_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₂_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₃_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₄_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₆_eq R W]; exact valuation_le_one _ _

private lemma withZero_mul_lt_mul_left {a b c : ℤᵐ⁰} (ha : 0 < a) (hbc : b < c) :
    a * b < a * c := by
  obtain ⟨ua, hua⟩ := WithZero.ne_zero_iff_exists.mp ha.ne'
  obtain ⟨uc, huc⟩ := WithZero.ne_zero_iff_exists.mp (lt_of_le_of_lt zero_le' hbc).ne'
  rw [← hua, ← huc]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, ← WithZero.coe_mul]; exact WithZero.zero_lt_coe _
  · obtain ⟨ub, hub⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← huc, ← hub] at hbc
    rw [← hub]
    rw [← WithZero.coe_mul, ← WithZero.coe_mul]
    exact WithZero.coe_lt_coe.mpr (mul_lt_mul_right (WithZero.coe_lt_coe.mp hbc) ua)

private lemma withZero_mul_lt_mul_right {a b c : ℤᵐ⁰} (hc : 0 < c) (hab : a < b) :
    a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact withZero_mul_lt_mul_left hc hab

private lemma withZero_pow_lt_pow {a : ℤᵐ⁰} (ha : 1 < a) {m n : ℕ} (hmn : m < n) :
    a ^ m < a ^ n := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep : a ^ n < a ^ (n + 1) := by
      rw [pow_succ]
      simpa using withZero_mul_lt_mul_left (pow_pos ha0 n) ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | rfl
    · exact lt_trans (ih h) hstep
    · exact hstep

private lemma val_add_eq_of_lt_left {v : Valuation K ℤᵐ⁰} {x y : K} (h : v x < v y) :
    v (x + y) = v y := by
  rw [add_comm]; exact v.map_add_eq_of_lt_left h

private lemma val_sub_eq_of_lt_left {v : Valuation K ℤᵐ⁰} {x y : K} (h : v x < v y) :
    v (x - y) = v y := by
  rw [sub_eq_add_neg, val_add_eq_of_lt_left (by simpa using h), v.map_neg]

private lemma val_sub_eq_of_lt_right {v : Valuation K ℤᵐ⁰} {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]; exact v.map_add_eq_of_lt_left (by simpa using h)

private lemma withZero_ofAdd_pow (z : ℤ) (n : ℕ) :
    (WithZero.coe (Multiplicative.ofAdd z) : ℤᵐ⁰) ^ n =
      WithZero.coe (Multiplicative.ofAdd ((n : ℤ) * z)) := by
  rw [← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul]

private lemma withZero_ofAdd_mul (a b : ℤ) :
    (WithZero.coe (Multiplicative.ofAdd a) : ℤᵐ⁰) * WithZero.coe (Multiplicative.ofAdd b) =
      WithZero.coe (Multiplicative.ofAdd (a + b)) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]

/-- If `W` and `⟨1, r, s, t⟩ • W` are both integral over a DVR `R`, then `r, s, t` have
valuation `≤ 1` (Silverman VII.1.3(b), unit-scale part, valid in every residue characteristic). -/
private lemma val_rst_le_one {W : WeierstrassCurve K} [IsIntegral R W]
    {r s t : K} (hInt : IsIntegral R (VariableChange.mk 1 r s t • W)) :
    valuation K (maximalIdeal R) r ≤ 1 ∧
    valuation K (maximalIdeal R) s ≤ 1 ∧
    valuation K (maximalIdeal R) t ≤ 1 := by
  set v := valuation K (maximalIdeal R)
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := val_le_one_of_isIntegral (R := R) W
  obtain ⟨hb1, hb2, hb3, hb4, hb6⟩ := val_le_one_of_isIntegral (R := R) (VariableChange.mk 1 r s t • W)
  have hb2' : v (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) ≤ 1 := by
    simpa [variableChange_a₂] using hb2
  have hb3' : v (W.a₃ + r * W.a₁ + 2 * t) ≤ 1 := by
    simpa [variableChange_a₃] using hb3
  have hb4' : v (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t) ≤ 1 := by
    simpa [variableChange_a₄] using hb4
  have hb6' : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁) ≤ 1 := by
    simpa [variableChange_a₆] using hb6
  have hv2_le : v (2 : K) ≤ 1 := by
    have := valuation_le_one (K := K) (maximalIdeal R) (2 : R)
    simpa [map_ofNat] using this
  have hv3_le : v (3 : K) ≤ 1 := by
    have := valuation_le_one (K := K) (maximalIdeal R) (3 : R)
    simpa [map_ofNat] using this
  have hmul_le_left {x y : K} (hy : v y ≤ 1) : v (x * y) ≤ v x := by
    rw [map_mul]; exact mul_le_of_le_one_right' hy
  have hmul_le_right {x y : K} (hx : v x ≤ 1) : v (x * y) ≤ v y := by
    rw [map_mul]; exact mul_le_of_le_one_left' hx
  have hr : v r ≤ 1 := by
    by_contra hr_gt
    push Not at hr_gt
    set M := max (v r ^ 3) (v t ^ 2)
    have hM1 : (1 : ℤᵐ⁰) < M :=
      lt_of_lt_of_le (by simpa using withZero_pow_lt_pow hr_gt (by decide : 0 < 3)) (le_max_left _ _)
    have hr3_le : v r ^ 3 ≤ M := le_max_left _ _
    have ht2_le : v t ^ 2 ≤ M := le_max_right _ _
    have hr_lt_r3 : v r < v r ^ 3 := by simpa using withZero_pow_lt_pow hr_gt (by decide : 1 < 3)
    have hr2_lt_r3 : v r ^ 2 < v r ^ 3 := withZero_pow_lt_pow hr_gt (by decide : 2 < 3)
    have ht_lt_M : v t < M := by
      rcases le_or_gt (v t) 1 with ht1 | ht1
      · exact lt_of_le_of_lt ht1 hM1
      · exact lt_of_lt_of_le (by simpa using withZero_pow_lt_pow ht1 (by decide : 1 < 2)) ht2_le
    have hrt_lt_M : v r * v t < M := by
      by_contra hge
      push Not at hge
      have h6 : M ^ 6 ≤ (v r * v t) ^ 6 := pow_le_pow_left' hge 6
      have hpow : (v r * v t) ^ 6 = (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      have h5 : (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3 ≤ M ^ 5 := by
        calc (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3
            ≤ M ^ 2 * M ^ 3 := mul_le_mul' (pow_le_pow_left' hr3_le 2) (pow_le_pow_left' ht2_le 3)
          _ = M ^ 5 := by rw [← pow_add]
      exact not_lt_of_ge (h6.trans (hpow ▸ h5)) (withZero_pow_lt_pow hM1 (by decide : 5 < 6))
    have hrest : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃ - r * t * W.a₁) < M := by
      have t1 : v W.a₆ < M := lt_of_le_of_lt ha6 hM1
      have t2 : v (r * W.a₄) < M := lt_of_le_of_lt (hmul_le_left ha4) (lt_of_lt_of_le hr_lt_r3 hr3_le)
      have t3 : v (r ^ 2 * W.a₂) < M := by
        calc v (r ^ 2 * W.a₂) ≤ v (r ^ 2) := hmul_le_left ha2
          _ = v r ^ 2 := map_pow v r 2
          _ < M := lt_of_lt_of_le hr2_lt_r3 hr3_le
      have t4 : v (t * W.a₃) < M := lt_of_le_of_lt (hmul_le_left ha3) ht_lt_M
      have t5 : v (r * t * W.a₁) < M := by
        calc v (r * t * W.a₁) ≤ v (r * t) := hmul_le_left ha1
          _ = v r * v t := map_mul v r t
          _ < M := hrt_lt_M
      have h12 : v (W.a₆ + r * W.a₄) < M := lt_of_le_of_lt (v.map_add _ _) (max_lt t1 t2)
      have h123 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂) < M := lt_of_le_of_lt (v.map_add _ _) (max_lt h12 t3)
      have h1234 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃) < M :=
        lt_of_le_of_lt (v.map_sub _ _) (max_lt h123 t4)
      exact lt_of_le_of_lt (v.map_sub _ _) (max_lt h1234 t5)
    have hr3_eq_t2 : v r ^ 3 = v t ^ 2 := by
      by_contra hne
      have hdom : v (r ^ 3 - t ^ 2) = M := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · dsimp only [M]; rw [max_eq_right hlt.le]
          rw [← map_pow v t 2]
          exact val_sub_eq_of_lt_left (v := v) (x := r ^ 3) (y := t ^ 2) (by simpa [map_pow] using hlt)
        · dsimp only [M]; rw [max_eq_left hgt.le]
          rw [← map_pow v r 3]
          exact val_sub_eq_of_lt_right (v := v) (x := r ^ 3) (y := t ^ 2) (by simpa [map_pow] using hgt)
      have heq_a6 : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ =
          (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃ - r * t * W.a₁) + (r ^ 3 - t ^ 2) := by ring
      rw [heq_a6] at hb6'
      rw [val_add_eq_of_lt_left (hdom.symm ▸ hrest), hdom] at hb6'
      exact not_lt_of_ge hb6' hM1
    have hr_ne0 : v r ≠ 0 := (lt_trans zero_lt_one hr_gt).ne'
    have ht_ne0 : v t ≠ 0 := by
      intro ht0
      rw [ht0, zero_pow (by decide : 2 ≠ 0)] at hr3_eq_t2
      exact pow_ne_zero 3 hr_ne0 hr3_eq_t2
    obtain ⟨mr, hmr⟩ := WithZero.ne_zero_iff_exists.mp hr_ne0
    obtain ⟨mt, hmt⟩ := WithZero.ne_zero_iff_exists.mp ht_ne0
    set a : ℤ := Multiplicative.toAdd mr
    set b : ℤ := Multiplicative.toAdd mt
    have hvr : v r = WithZero.coe (Multiplicative.ofAdd a) := by simp [a, ← hmr]
    have hvt : v t = WithZero.coe (Multiplicative.ofAdd b) := by simp [b, ← hmt]
    have ha_pos : 0 < a := by
      have : (WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) : ℤᵐ⁰) <
          WithZero.coe (Multiplicative.ofAdd a) := by simpa [← hvr] using hr_gt
      exact WithZero.coe_lt_coe.mp this
    have h3a2b : 3 * a = 2 * b := by
      rw [hvr, hvt, withZero_ofAdd_pow, withZero_ofAdd_pow] at hr3_eq_t2
      have h := Multiplicative.ofAdd.injective (WithZero.coe_inj.mp hr3_eq_t2)
      norm_num at h
      exact h
    set d : ℤ := b - a
    have hd_pos : 0 < d := by omega
    have ha_eq : a = 2 * d := by omega
    have hb_eq : b = 3 * d := by omega
    have hlt_ofAdd {x y : ℤ} (hxy : x < y) :
        (WithZero.coe (Multiplicative.ofAdd x) : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd y) :=
      WithZero.coe_lt_coe.mpr hxy
    have hs_le : v s ≤ WithZero.coe (Multiplicative.ofAdd d) := by
      by_contra hs_gt
      push Not at hs_gt
      have hs1 : (1 : ℤᵐ⁰) < v s := lt_trans (by simpa using hlt_ofAdd hd_pos) hs_gt
      have hs_lt_s2 : v s < v s ^ 2 := by simpa using withZero_pow_lt_pow hs1 (by decide : 1 < 2)
      have hr_lt_s2 : v r < v s ^ 2 := by
        have hpow_d : (WithZero.coe (Multiplicative.ofAdd d) : ℤᵐ⁰) ^ 2 =
            WithZero.coe (Multiplicative.ofAdd (2 * d)) := by
          rw [withZero_ofAdd_pow]; norm_num
        rw [hvr, ha_eq, ← hpow_d]
        exact pow_lt_pow_left₀ hs_gt zero_le' (by decide : 2 ≠ 0)
      have h1_lt_s2 : (1 : ℤᵐ⁰) < v s ^ 2 := lt_trans hs1 hs_lt_s2
      have hrest2 : v (W.a₂ - s * W.a₁ + 3 * r) < v (s ^ 2) := by
        rw [map_pow]
        have c1 : v W.a₂ < v s ^ 2 := lt_of_le_of_lt ha2 h1_lt_s2
        have c2 : v (s * W.a₁) < v s ^ 2 := lt_of_le_of_lt (hmul_le_left ha1) hs_lt_s2
        have c3 : v (3 * r) < v s ^ 2 := lt_of_le_of_lt (hmul_le_right hv3_le) hr_lt_s2
        exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)) c3)
      rw [val_sub_eq_of_lt_left hrest2, map_pow] at hb2'
      exact not_lt_of_ge hb2' h1_lt_s2
    rcases eq_or_lt_of_le hv2_le with hv2_eq | hv2_lt
    · have h2t : v (2 * t) = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
        rw [map_mul, hv2_eq, one_mul, hvt, hb_eq]
      have h1_lt_3d : (1 : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
        simpa using hlt_ofAdd (show (0 : ℤ) < 3 * d by omega)
      have hrest3 : v (W.a₃ + r * W.a₁) < v (2 * t) := by
        rw [h2t]
        refine lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt ha3 h1_lt_3d) ?_)
        calc v (r * W.a₁) ≤ v r := hmul_le_left ha1
          _ = WithZero.coe (Multiplicative.ofAdd (2 * d)) := by rw [hvr, ha_eq]
          _ < WithZero.coe (Multiplicative.ofAdd (3 * d)) := hlt_ofAdd (by omega)
      rw [val_add_eq_of_lt_left hrest3, h2t] at hb3'
      exact not_lt_of_ge hb3' h1_lt_3d
    · have hv3_eq : v (3 : K) = 1 := by
        have h3 : (3 : K) = 2 + 1 := by norm_num
        rw [h3, val_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
      have h3r2 : v (3 * r ^ 2) = WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        rw [map_mul, hv3_eq, one_mul, map_pow, hvr, ha_eq, withZero_ofAdd_pow]
        congr 2; ring
      have h1_lt_4d : (1 : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        simpa using hlt_ofAdd (show (0 : ℤ) < 4 * d by omega)
      have h2st_lt : v (2 * s * t) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        rw [map_mul, map_mul]
        calc v 2 * v s * v t
            ≤ v 2 * WithZero.coe (Multiplicative.ofAdd d) * WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
              rw [hvt, hb_eq]; exact mul_le_mul_left (mul_le_mul_right hs_le _) _
          _ = v 2 * WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
              rw [mul_assoc, withZero_ofAdd_mul]; congr 3; ring
          _ < 1 * WithZero.coe (Multiplicative.ofAdd (4 * d)) :=
              withZero_mul_lt_mul_right (WithZero.zero_lt_coe _) hv2_lt
          _ = WithZero.coe (Multiplicative.ofAdd (4 * d)) := one_mul _
      have c1 : v W.a₄ < WithZero.coe (Multiplicative.ofAdd (4 * d)) := lt_of_le_of_lt ha4 h1_lt_4d
      have c2 : v (s * W.a₃) < WithZero.coe (Multiplicative.ofAdd (4 * d)) :=
        lt_of_le_of_lt (hmul_le_left ha3) (lt_of_le_of_lt hs_le (hlt_ofAdd (by omega)))
      have c3 : v (2 * r * W.a₂) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (2 * r * W.a₂) ≤ v (2 * r) := hmul_le_left ha2
          _ ≤ v r := hmul_le_right hv2_le
          _ = WithZero.coe (Multiplicative.ofAdd (2 * d)) := by rw [hvr, ha_eq]
          _ < _ := hlt_ofAdd (by omega)
      have c4 : v (t * W.a₁) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (t * W.a₁) ≤ v t := hmul_le_left ha1
          _ = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by rw [hvt, hb_eq]
          _ < _ := hlt_ofAdd (by omega)
      have c5 : v (r * s * W.a₁) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (r * s * W.a₁) ≤ v (r * s) := hmul_le_left ha1
          _ = v r * v s := map_mul _ _ _
          _ ≤ WithZero.coe (Multiplicative.ofAdd (2 * d)) * WithZero.coe (Multiplicative.ofAdd d) := by
              rw [hvr, ha_eq]; exact mul_le_mul_right hs_le _
          _ = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
              rw [withZero_ofAdd_mul]; congr 2; ring
          _ < _ := hlt_ofAdd (by omega)
      have heq_a4 : W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t =
          (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - t * W.a₁ - r * s * W.a₁ - 2 * s * t) + 3 * r ^ 2 := by ring
      rw [heq_a4] at hb4'
      have hrest4 : v (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - t * W.a₁ - r * s * W.a₁ - 2 * s * t) < v (3 * r ^ 2) := by
        rw [h3r2]
        have u1 := lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)
        have u2 := lt_of_le_of_lt (v.map_add _ _) (max_lt u1 c3)
        have u3 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u2 c4)
        have u4 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u3 c5)
        exact lt_of_le_of_lt (v.map_sub _ _) (max_lt u4 h2st_lt)
      rw [val_add_eq_of_lt_left hrest4, h3r2] at hb4'
      exact not_lt_of_ge hb4' h1_lt_4d
  have ht : v t ≤ 1 := by
    by_contra ht_gt
    push Not at ht_gt
    have ht_lt_t2 : v t < v t ^ 2 := by simpa using withZero_pow_lt_pow ht_gt (by decide : 1 < 2)
    have h1_lt_t2 : (1 : ℤᵐ⁰) < v t ^ 2 := lt_trans ht_gt ht_lt_t2
    have hr2_le : v (r ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hr 2
    have hr3_le : v (r ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hr 3
    have hrest6 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁) < v (t ^ 2) := by
      rw [map_pow]
      have c1 : v W.a₆ < v t ^ 2 := lt_of_le_of_lt ha6 h1_lt_t2
      have c2 : v (r * W.a₄) < v t ^ 2 := lt_of_le_of_lt ((hmul_le_left ha4).trans hr) h1_lt_t2
      have c3 : v (r ^ 2 * W.a₂) < v t ^ 2 := lt_of_le_of_lt ((hmul_le_left ha2).trans hr2_le) h1_lt_t2
      have c4 : v (r ^ 3) < v t ^ 2 := lt_of_le_of_lt hr3_le h1_lt_t2
      have c5 : v (t * W.a₃) < v t ^ 2 := lt_of_le_of_lt (hmul_le_left ha3) ht_lt_t2
      have c6 : v (r * t * W.a₁) < v t ^ 2 :=
        lt_of_le_of_lt ((hmul_le_left ha1).trans (hmul_le_right hr)) ht_lt_t2
      have u1 := lt_of_le_of_lt (v.map_add _ _) (max_lt c1 c2)
      have u2 := lt_of_le_of_lt (v.map_add _ _) (max_lt u1 c3)
      have u3 := lt_of_le_of_lt (v.map_add _ _) (max_lt u2 c4)
      have u4 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u3 c5)
      exact lt_of_le_of_lt (v.map_sub _ _) (max_lt u4 c6)
    have heq6 : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ =
        (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁) - t ^ 2 := by ring
    rw [heq6] at hb6'
    rw [val_sub_eq_of_lt_left hrest6, map_pow] at hb6'
    exact not_lt_of_ge hb6' h1_lt_t2
  have hs : v s ≤ 1 := by
    by_contra hs_gt
    push Not at hs_gt
    have hs_lt_s2 : v s < v s ^ 2 := by simpa using withZero_pow_lt_pow hs_gt (by decide : 1 < 2)
    have h1_lt_s2 : (1 : ℤᵐ⁰) < v s ^ 2 := lt_trans hs_gt hs_lt_s2
    have hrest2 : v (W.a₂ - s * W.a₁ + 3 * r) < v (s ^ 2) := by
      rw [map_pow]
      have c1 : v W.a₂ < v s ^ 2 := lt_of_le_of_lt ha2 h1_lt_s2
      have c2 : v (s * W.a₁) < v s ^ 2 := lt_of_le_of_lt (hmul_le_left ha1) hs_lt_s2
      have c3 : v (3 * r) < v s ^ 2 := lt_of_le_of_lt ((hmul_le_right hv3_le).trans hr) h1_lt_s2
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)) c3)
    rw [val_sub_eq_of_lt_left hrest2, map_pow] at hb2'
    exact not_lt_of_ge hb2' h1_lt_s2
  exact ⟨hr, hs, ht⟩

end DVRMinimal
end
end

section
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
private lemma dominating_disc {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsMinimal R W]
    (C : VariableChange K) [IsIntegral R (C • W)] :
    valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ := by
  have h := (maximalFor_iff_forall_gt.mp (IsMinimal.val_Δ_maximal (R := R) (W := W))).2
  have hle : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) :=
    le_of_not_gt (fun hh ↦ h hh inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) ≤
    (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma minimal_of_dominating_disc {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsIntegral R W]
    (h : ∀ (C : VariableChange K) [IsIntegral R (C • W)],
      valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ) :
    IsMinimal R W := by
  constructor
  apply maximalFor_iff_forall_gt.mpr
  simp only [one_smul]
  refine ⟨inferInstance, fun C hc hi ↦ ?_⟩
  haveI := hi
  apply (h C).not_gt
  change (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) <
    (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) at hc
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hc

private lemma integral_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [Algebra R K] [Algebra S F] (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (W : WeierstrassCurve K) [IsIntegral R W] : IsIntegral S (W.map e.toRingHom) := by
  obtain ⟨I, rfl⟩ := IsIntegral.integral (R := R) (W := W)
  refine ⟨I.map d.toRingHom, ?_⟩
  change I.map (e.toRingHom.comp (algebraMap R K)) = I.map ((algebraMap S F).comp d.toRingHom)
  congr 1
  exact RingHom.ext hc

private lemma minimal_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (hv : ∀ x, valuation F (maximalIdeal S) (e x) = valuation K (maximalIdeal R) x)
    (W : WeierstrassCurve K) [IsMinimal R W] : IsMinimal S (W.map e.toRingHom) := by
  haveI := integral_map d e hc W
  apply minimal_of_dominating_disc
  intro C hI
  let B := C.map e.symm.toRingHom
  have hB : B.map e.toRingHom = C := by simp [B, VariableChange.map_map]
  have hh : (B • W).map e.toRingHom = C • W.map e.toRingHom := by
    rw [← map_variableChange, hB]
  have hci (x : S) : e.symm (algebraMap S F x) = algebraMap R K (d.symm x) :=
    e.injective (by simp [hc])
  haveI : IsIntegral R (B • W) := by
    have hh' := integral_map d.symm e.symm hci (C • W.map e.toRingHom)
    rw [← hh, WeierstrassCurve.map_map] at hh'
    simpa using hh'
  rw [← hh, map_Δ, map_Δ]
  exact (hv _).le.trans ((dominating_disc W B).trans (hv _).symm.le)
end

section
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WithZero
/-- Two minimal equations for an elliptic curve differ by an integral change of variables. -/
lemma lift_minimal_change {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal R W] (C : VariableChange K) [IsMinimal R (C • W)] :
    ∃ B : VariableChange R, B.map (algebraMap R K) = C := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hle := dominating_disc (R := R) W C
  haveI : IsIntegral R (C⁻¹ • (C • W)) := by simpa using (inferInstance : IsIntegral R W)
  have hge := dominating_disc (R := R) (C • W) C⁻¹
  have he : v (C • W).Δ = v W.Δ := le_antisymm hle (by simpa using hge)
  have hz : v W.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr W.Δ'.ne_zero
  rw [variableChange_Δ, map_mul, map_pow] at he
  have hp : v (↑C.u⁻¹ : K) ^ 12 = 1 := mul_right_cancel₀ hz (he.trans (one_mul _).symm)
  have hu : v (↑C.u : K) = 1 := by
    have := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
    simpa [Units.val_inv_eq_inv_val] using this
  have hu' : (↑C.u : K) ∈ MonoidHom.mker v := hu
  rw [show MonoidHom.mker v = _ from mker_valuation_eq_isUnitSubmonoid] at hu'
  obtain ⟨a, ha, h⟩ := hu'
  let b := (show IsUnit a from ha).unit
  have hb : Units.map (algebraMap R K).toMonoidHom b = C.u := Units.ext h
  have hbval : algebraMap R K (b : R) = (C.u : K) := h
  let B := VariableChange.mk b⁻¹ 0 0 0
  let C₀ := VariableChange.mk 1 C.r C.s C.t
  have hmul : B.map (algebraMap R K) * C = C₀ := by
    ext <;> simp [B, C₀, VariableChange.mul_def, hbval]
  have hI : IsIntegral R (C₀ • W) := by
    use B • (C • W).integralModel R
    rw [← hmul, mul_smul]
    exact (congrArg ((B.map (algebraMap R K)) • ·) (baseChange_integralModel_eq R (C • W)).symm).trans
      (map_variableChange _ _ _)
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one hI
  obtain ⟨r, hr⟩ := exists_lift_of_le_one hr
  obtain ⟨s, hs⟩ := exists_lift_of_le_one hs
  obtain ⟨t, ht⟩ := exists_lift_of_le_one ht
  exact ⟨⟨b,r,s,t⟩, VariableChange.ext hb hr hs ht⟩
end

section
open WeierstrassCurve WeierstrassCurve.VariableChange
/-- The affine coordinate bijection, adapted from atlas-lean’s VariableChangePoint
(at commit 805f71dcbadd), preserves the point count in good reduction. -/
private lemma card_change {F : Type*} [Field F] (D : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] : Nat.card (D • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let f (C : VariableChange F) (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.u ^ 2 * C.s * p.1 + C.t)
  have mul (A B : VariableChange F) (p) : f (A * B) p = f B (f A p) := by
    ext <;> simp only [f, mul_def, Units.val_mul] <;> ring
  have one (p) : f 1 p = p := by ext <;> simp [f, one_def]
  let g : F × F ≃ F × F := ⟨f D, f D⁻¹,
    fun p ↦ by rw [← mul, mul_inv_cancel, one],
    fun p ↦ by rw [← mul, inv_mul_cancel, one]⟩
  have he (p : F × F) : (D • W).toAffine.Equation p.1 p.2 ↔
      W.toAffine.Equation (g p).1 (g p).2 := by
    rcases p with ⟨x, y⟩
    change (D • W).toAffine.Equation x y ↔ W.toAffine.Equation
      (D.u ^ 2 * x + D.r) (D.u ^ 3 * y + D.u ^ 2 * D.s * x + D.t)
    rw [(D • W).toAffine.equation_iff_variableChange, W.toAffine.equation_iff_variableChange,
      ← mul_smul]
    simp only [Affine.equation_zero, variableChange_a₆, mul_def, one_mul, mul_zero, zero_add,
      Units.val_inv_eq_inv_val, inv_pow, mul_eq_zero, inv_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one, Units.val_one, one_pow]
    constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h
  exact Nat.card_congr ((D • W).toAffine.pointEquiv.trans
    ((g.subtypeEquiv he).optionCongr.trans W.toAffine.pointEquiv.symm))
end

section
open WeierstrassCurve Polynomial
private lemma split_change {F : Type*} [Field F] (V : VariableChange F) (W : WeierstrassCurve F) :
    let Q := fun I : WeierstrassCurve F ↦ C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
      C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)
    (Q W).Splits → (Q (V • W)).Splits := by
  intro Q h
  let u : F := V.u
  let j : F := ↑V.u⁻¹
  have hju : j * u = 1 := V.u.inv_mul
  let T := C u * X + C V.s
  have ht : T.natDegree ≤ 1 := by
    dsimp [T]; compute_degree
  have hconst : 54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄ =
      j ^ 6 * (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄ - V.s * W.a₁ * W.c₄ - V.s ^ 2 * W.c₄) := by
    simp only [variableChange_b₆, variableChange_b₂, variableChange_b₄, variableChange_a₂,
      variableChange_c₄, c₄, j]
    ring
  have hEq : Q (V • W) = C (j ^ 6) * (Q W).comp T := by
    dsimp only [Q]
    rw [hconst]
    simp only [ofNat_comp, map_ofNat, variableChange_c₄, variableChange_a₁, ← show j = (↑V.u⁻¹ : F) from rfl,
      add_comp, mul_comp, sub_comp, pow_comp, C_comp, X_comp, T, map_pow, map_sub, map_mul, map_add]
    have hj : (C j : F[X]) * C u = 1 := by rw [← map_mul, hju, map_one]
    linear_combination (norm := ring) -(C j ^ 4 * C W.c₄ * X ^ 2 *
      (C j * C u + 1) + C j ^ 5 * (C W.a₁ + 2 * C V.s) * C W.c₄ * X) * hj
  rw [hEq]
  exact (h.comp_of_natDegree_le_one ht).C_mul _
end

section
open WeierstrassCurve IsLocalRing Polynomial
section
variable {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
lemma reduction_eq_change (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (A : WeierstrassCurve K) (T : WeierstrassCurve F) [IsMinimal R A] [IsMinimal S T]
    (B : VariableChange S) (hB : B.map (algebraMap S F) • A.map e.toRingHom = T) :
    T.reduction S = B.map (residue S) • (A.reduction R).map (ResidueField.mapEquiv d).toRingHom := by
  have hI : T.integralModel S = B • (A.integralModel R).map d.toRingHom := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective S F)
    change (T.integralModel S).baseChange F = (B • (A.integralModel R).map d.toRingHom).map (algebraMap S F)
    rw [baseChange_integralModel_eq, ← hB, ← map_variableChange]
    congr 1
    calc A.map e.toRingHom = ((A.integralModel R).baseChange K).map e.toRingHom := by
          rw [baseChange_integralModel_eq]
      _ = _ := congrArg (A.integralModel R).map
          (show e.toRingHom.comp (algebraMap R K) = (algebraMap S F).comp d.toRingHom from RingHom.ext hc)
  unfold reduction
  rw [hI, ← map_variableChange]
  rfl

private lemma mult_iff_red (A : WeierstrassCurve K) [IsMinimal R A] :
    HasMultiplicativeReduction R A ↔ (A.reduction R).Δ = 0 ∧ (A.reduction R).c₄ ≠ 0 := by
  rw [hasMultiplicativeReduction_iff]
  simp only [show IsMinimal R A from inferInstance, true_and, reduction, map_Δ, map_c₄,
    residue_eq_zero_iff, ← integralModel_Δ_eq R A, ← integralModel_c₄_eq R A,
    IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem,
    IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  rw [ne_eq, residue_eq_zero_iff]
  rfl

private lemma split_iff_red (A : WeierstrassCurve K) [IsMinimal R A] :
    let I := A.reduction R
    HasSplitMultiplicativeReduction R A ↔ HasMultiplicativeReduction R A ∧
      (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X - C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)).Splits := by
  dsimp only
  rw [hasSplitMultiplicativeReduction_iff]
  simp only [reduction, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_pow, Polynomial.map_C, map_Δ, map_a₁, map_a₂, map_c₄, map_b₂, map_b₄,
    map_b₆, map_sub, map_mul, map_add, map_ofNat, Polynomial.map_ofNat]
  constructor <;> rintro ⟨h, hs⟩ <;> exact ⟨h, hs⟩
end
end

section
open WeierstrassCurve IsLocalRing Polynomial
private lemma split_map_forward {k l : Type*} [Field k] [Field l] (U : WeierstrassCurve k) (f : k ≃+* l) :
    let Qk (U : WeierstrassCurve k) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
    let Ql (U : WeierstrassCurve l) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
    (Qk U).Splits → (Ql (U.map f.toRingHom)).Splits := by
  intro Qk Ql h
  have hmap := h.map f.toRingHom
  simpa only [Qk, Ql, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_a₁, map_a₂, map_c₄, map_b₂,
    map_b₄, map_b₆, map_pow, map_add, map_mul, map_sub, map_ofNat, Polynomial.map_ofNat] using hmap

lemma factor_of_reduction {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (W : WeierstrassCurve K) (Y : WeierstrassCurve F)
    (d : ResidueField R ≃+* ResidueField S) (B : VariableChange (ResidueField S))
    (hred : (Y.minimal S).reduction S = B • ((W.minimal R).reduction R).map d.toRingHom) :
    Y.localEulerFactor S = W.localEulerFactor R := by
  classical
  let A := W.minimal R
  let T := Y.minimal S
  let I := A.reduction R
  let J := T.reduction S
  change J = B • I.map d.toRingHom at hred
  have hg : HasGoodReduction S T ↔ HasGoodReduction R A := by
    rw [hasGoodReduction_iff_isElliptic_reduction, hasGoodReduction_iff_isElliptic_reduction]
    change J.IsElliptic ↔ I.IsElliptic
    simp [hred, isElliptic_iff, variableChange_Δ]
  have hm : HasMultiplicativeReduction S T ↔ HasMultiplicativeReduction R A := by
    rw [mult_iff_red, mult_iff_red]
    change J.Δ = 0 ∧ J.c₄ ≠ 0 ↔ I.Δ = 0 ∧ I.c₄ ≠ 0
    simp [hred, variableChange_Δ, variableChange_c₄]
  let QI (U : WeierstrassCurve (ResidueField R)) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
  let QJ (U : WeierstrassCurve (ResidueField S)) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
  have hs : HasSplitMultiplicativeReduction S T ↔ HasSplitMultiplicativeReduction R A := by
    have ht : HasSplitMultiplicativeReduction S T ↔ HasMultiplicativeReduction S T ∧ (QJ J).Splits := split_iff_red T
    have ha : HasSplitMultiplicativeReduction R A ↔ HasMultiplicativeReduction R A ∧ (QI I).Splits := split_iff_red A
    rw [ht, ha, hm]
    apply and_congr_right
    intro _
    change (QJ J).Splits ↔ (QI I).Splits
    rw [hred]
    constructor
    · intro h
      have hh := split_change B⁻¹ (B • I.map d.toRingHom) h
      rw [inv_smul_smul] at hh
      have ht := split_map_forward _ d.symm hh
      simpa [WeierstrassCurve.map_map, QI] using ht
    · intro h
      exact split_change B _ (split_map_forward I d h)
  have hc (h : HasGoodReduction R A) : Nat.card J.toAffine.Point = Nat.card I.toAffine.Point := by
    haveI : I.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp h
    obtain ⟨g⟩ := points_map_equiv d I.toAffine
    rw [hred, card_change]
    exact Nat.card_congr g.symm.toEquiv
  have hn : Nat.card (ResidueField S) = Nat.card (ResidueField R) := Nat.card_congr d.symm.toEquiv
  unfold localEulerFactor localPowerSeries localPolynomial
  by_cases h : HasGoodReduction R A
  · simp only [← show A = W.minimal R from rfl, ← show T = Y.minimal S from rfl,
      if_pos h, if_pos (hg.mpr h), hn]
    rw [show Nat.card (T.reduction S).toAffine.Point = Nat.card (A.reduction R).toAffine.Point from hc h]
  · simp only [← show A = W.minimal R from rfl, ← show T = Y.minimal S from rfl,
      if_neg h, if_neg (hg.not.mpr h), hn, hs, hm]
end

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
private lemma local_factor_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map e.toRingHom).localEulerFactor S = W.localEulerFactor R := by
  let A := W.minimal R
  let Y := W.map e.toRingHom
  let T := Y.minimal S
  have hv := valuation_equiv d e hc (v := maximalIdeal R) (w := maximalIdeal S)
    (IsLocalRing.map_ringEquiv_maximalIdeal d).symm
  haveI : A.IsElliptic := by dsimp [A, minimal]; infer_instance
  haveI := minimal_map d e hc hv A
  let C := (Y.exists_isMinimal S).choose * ((W.exists_isMinimal R).choose.map e.toRingHom)⁻¹
  have hC : C • A.map e.toRingHom = T := by
    dsimp only [C, A, T, minimal]
    rw [← map_variableChange, mul_smul, inv_smul_smul]
  haveI : IsMinimal S (C • A.map e.toRingHom) := hC ▸ inferInstanceAs (IsMinimal S T)
  obtain ⟨B, hb⟩ := lift_minimal_change (R := S) (A.map e.toRingHom) C
  apply factor_of_reduction W Y (IsLocalRing.ResidueField.mapEquiv d) (B.map (IsLocalRing.residue S))
  exact reduction_eq_change d e hc A T B (hb ▸ hC)

open NumberField IsDedekindDomain.HeightOneSpectrum
/-- A field isomorphism reindexes the Euler product and preserves its factors. -/
lemma LFunction_map {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
    (e : K ≃+* F) (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map e.toRingHom).LFunction = W.LFunction := by
  let d := RingOfIntegers.mapRingEquiv e
  obtain ⟨p, hp⟩ := heightOneEquiv_exists d
  let f (v : HeightOneSpectrum (𝓞 F)) := ((W.map e.toRingHom).baseChange (v.adicCompletion F)).localEulerFactor
    (v.adicCompletionIntegers F)
  letI : UniformSpace (ArithmeticFunction ℤ) := ArithmeticFunction.uniformSpace
  unfold LFunction ArithmeticFunction.eulerProduct
  rw [← p.tprod_eq f]
  apply tprod_congr
  intro v
  obtain ⟨g, hg, D, hD⟩ := completions_equiv e v (p v)
    (valuation_equiv d e (fun _ ↦ rfl) (hp v))
  have hY : (W.map e.toRingHom).baseChange ((p v).adicCompletion F) =
      (W.baseChange (v.adicCompletion K)).map g.toRingHom :=
    congrArg W.map (show ((algebraMap F _).comp e.toRingHom) = g.toRingHom.comp (algebraMap K _) from
      RingHom.ext (fun x ↦ (hg x).symm))
  dsimp only [f]
  rw [hY]
  haveI : (W.baseChange (v.adicCompletion K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (v.adicCompletion K))).IsElliptic
  exact local_factor_map D g hD _

end

section
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing

lemma localEulerFactor_variableChange {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (V : VariableChange K) :
    (V • W).localEulerFactor R = W.localEulerFactor R := by
  let A := W.minimal R
  let Y := V • W
  let T := Y.minimal R
  haveI : A.IsElliptic := by dsimp [A, minimal]; infer_instance
  let C_min : VariableChange K :=
    (Y.exists_isMinimal R).choose * V * (W.exists_isMinimal R).choose⁻¹
  have hC : C_min • A = T := by
    dsimp only [C_min, A, T, Y, minimal]
    rw [mul_smul, mul_smul, inv_smul_smul]
  haveI : IsMinimal R (C_min • A) := hC ▸ inferInstanceAs (IsMinimal R T)
  obtain ⟨B, hB⟩ := lift_minimal_change (R := R) A C_min
  apply factor_of_reduction W Y (ResidueField.mapEquiv (RingEquiv.refl R)) (B.map (residue R))
  apply reduction_eq_change (RingEquiv.refl R) (RingEquiv.refl K) (fun _ ↦ rfl) A T B
  have hmapA : A.map (RingEquiv.refl K).toRingHom = A := WeierstrassCurve.map_id A
  rw [hmapA, hB, hC]

lemma LFunction_variableChange {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (V : VariableChange K) :
    (V • W).LFunction = W.LFunction := by
  letI : UniformSpace (ArithmeticFunction ℤ) := ArithmeticFunction.uniformSpace
  unfold WeierstrassCurve.LFunction ArithmeticFunction.eulerProduct
  apply tprod_congr
  intro v
  have hbc : (V • W).baseChange (v.adicCompletion K) =
      (V.map (algebraMap K (v.adicCompletion K))) • W.baseChange (v.adicCompletion K) := by
    change (V • W).map (algebraMap K (v.adicCompletion K)) =
      (V.map (algebraMap K (v.adicCompletion K))) • W.map (algebraMap K (v.adicCompletion K))
    rw [map_variableChange]
  rw [hbc]
  haveI : (W.baseChange (v.adicCompletion K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (v.adicCompletion K))).IsElliptic
  exact localEulerFactor_variableChange (W.baseChange (v.adicCompletion K)) _

lemma exists_short_integral_model (K : Type*) [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ A B : NumberField.RingOfIntegers K,
      let W₀ : WeierstrassCurve K :=
        ⟨0, 0, 0, algebraMap (NumberField.RingOfIntegers K) K A,
          algebraMap (NumberField.RingOfIntegers K) K B⟩
      W₀.IsElliptic ∧ W₀.LFunction = W.LFunction := by
  let s₁ : K := -W.a₁ / 2
  let r₁ : K := -(W.a₁ ^ 2 + 4 * W.a₂) / 12
  let t₁ : K := -(W.a₁ * r₁ + W.a₃) / 2
  let C₁ : VariableChange K := ⟨1, r₁, s₁, t₁⟩
  let W₁ : WeierstrassCurve K := C₁ • W
  have ha₁ : W₁.a₁ = 0 := by dsimp [W₁, C₁, s₁]; rw [variableChange_a₁]; simp; field_simp; ring
  have ha₂ : W₁.a₂ = 0 := by dsimp [W₁, C₁, s₁, r₁]; rw [variableChange_a₂]; simp; field_simp; ring
  have ha₃ : W₁.a₃ = 0 := by dsimp [W₁, C₁, r₁, t₁]; rw [variableChange_a₃]; simp; field_simp; ring
  obtain ⟨n₄, d₄, hd₄, h₄⟩ := IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K) W₁.a₄
  obtain ⟨n₆, d₆, hd₆, h₆⟩ := IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K) W₁.a₆
  have hd₄_ne : algebraMap (NumberField.RingOfIntegers K) K d₄ ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := NumberField.RingOfIntegers K) (K := K)).not.mpr
      (nonZeroDivisors.ne_zero hd₄)
  have hd₆_ne : algebraMap (NumberField.RingOfIntegers K) K d₆ ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := NumberField.RingOfIntegers K) (K := K)).not.mpr
      (nonZeroDivisors.ne_zero hd₆)
  let mK : K := algebraMap (NumberField.RingOfIntegers K) K d₄ *
    algebraMap (NumberField.RingOfIntegers K) K d₆
  have hmK : mK ≠ 0 := mul_ne_zero hd₄_ne hd₆_ne
  let C₂ : VariableChange K := ⟨Units.mk0 mK⁻¹ (inv_ne_zero hmK), 0, 0, 0⟩
  let A : NumberField.RingOfIntegers K := d₄ ^ 3 * d₆ ^ 4 * n₄
  let B : NumberField.RingOfIntegers K := d₄ ^ 6 * d₆ ^ 5 * n₆
  let W₀ : WeierstrassCurve K :=
    ⟨0, 0, 0, algebraMap (NumberField.RingOfIntegers K) K A,
      algebraMap (NumberField.RingOfIntegers K) K B⟩
  have hW₀ : W₀ = (C₂ * C₁) • W := by
    rw [mul_smul]
    change W₀ = C₂ • W₁
    ext
    · simp [W₀, C₂, variableChange_a₁, ha₁]
    · simp [W₀, C₂, variableChange_a₂, ha₁, ha₂]
    · simp [W₀, C₂, variableChange_a₃, ha₁, ha₃]
    · simp only [W₀, C₂, variableChange_a₄, ha₁, ha₂, ha₃, mul_zero, sub_zero, add_zero,
        zero_pow (by decide : 2 ≠ 0), Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, ← h₄]
      dsimp [A, mK]
      simp only [map_mul, map_pow]
      field_simp [hd₄_ne]
    · simp only [W₀, C₂, variableChange_a₆, ha₁, ha₂, ha₃, mul_zero, sub_zero, add_zero,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), Units.val_inv_eq_inv_val,
        Units.val_mk0, inv_inv, ← h₆]
      dsimp [B, mK]
      simp only [map_mul, map_pow]
      field_simp [hd₆_ne]; ring
  refine ⟨A, B, ?_, ?_⟩
  · change W₀.IsElliptic; rw [hW₀]; infer_instance
  · change W₀.LFunction = W.LFunction; rw [hW₀]; exact LFunction_variableChange W (C₂ * C₁)

lemma exists_short_int_rat_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ A B : ℤ,
      let W₀ : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
      W₀.IsElliptic ∧ W₀.LFunction = W.LFunction := by
  let s₁ : ℚ := -W.a₁ / 2
  let r₁ : ℚ := -(W.a₁ ^ 2 + 4 * W.a₂) / 12
  let t₁ : ℚ := -(W.a₁ * r₁ + W.a₃) / 2
  let C₁ : VariableChange ℚ := ⟨1, r₁, s₁, t₁⟩
  let W₁ : WeierstrassCurve ℚ := C₁ • W
  have ha₁ : W₁.a₁ = 0 := by dsimp [W₁, C₁, s₁]; rw [variableChange_a₁]; simp; field_simp; ring
  have ha₂ : W₁.a₂ = 0 := by dsimp [W₁, C₁, s₁, r₁]; rw [variableChange_a₂]; simp; field_simp; ring
  have ha₃ : W₁.a₃ = 0 := by dsimp [W₁, C₁, r₁, t₁]; rw [variableChange_a₃]; simp; field_simp; ring
  obtain ⟨n₄, d₄, hd₄, h₄⟩ := IsFractionRing.div_surjective (A := ℤ) W₁.a₄
  obtain ⟨n₆, d₆, hd₆, h₆⟩ := IsFractionRing.div_surjective (A := ℤ) W₁.a₆
  have hd₄_ne : ((d₄ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hd₄)
  have hd₆_ne : ((d₆ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hd₆)
  let mQ : ℚ := (d₄ : ℚ) * (d₆ : ℚ)
  have hmQ : mQ ≠ 0 := mul_ne_zero hd₄_ne hd₆_ne
  let C₂ : VariableChange ℚ := ⟨Units.mk0 mQ⁻¹ (inv_ne_zero hmQ), 0, 0, 0⟩
  let A : ℤ := d₄ ^ 3 * d₆ ^ 4 * n₄
  let B : ℤ := d₄ ^ 6 * d₆ ^ 5 * n₆
  let W₀ : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hW₀ : W₀ = (C₂ * C₁) • W := by
    rw [mul_smul]
    change W₀ = C₂ • W₁
    ext
    · simp [W₀, C₂, variableChange_a₁, ha₁]
    · simp [W₀, C₂, variableChange_a₂, ha₁, ha₂]
    · simp [W₀, C₂, variableChange_a₃, ha₁, ha₃]
    · simp only [W₀, C₂, variableChange_a₄, ha₁, ha₂, ha₃, mul_zero, sub_zero, add_zero,
        zero_pow (by decide : 2 ≠ 0), Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
      have h₄' : W₁.a₄ = (n₄ : ℚ) / (d₄ : ℚ) := by simpa using h₄.symm
      rw [h₄']; dsimp [A, mQ]; push_cast; field_simp [hd₄_ne]
    · simp only [W₀, C₂, variableChange_a₆, ha₁, ha₂, ha₃, mul_zero, sub_zero, add_zero,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), Units.val_inv_eq_inv_val,
        Units.val_mk0, inv_inv]
      have h₆' : W₁.a₆ = (n₆ : ℚ) / (d₆ : ℚ) := by simpa using h₆.symm
      rw [h₆']; dsimp [B, mQ]; push_cast; field_simp [hd₆_ne]; ring
  refine ⟨A, B, ?_, ?_⟩
  · change W₀.IsElliptic; rw [hW₀]; infer_instance
  · change W₀.LFunction = W.LFunction; rw [hW₀]; exact LFunction_variableChange W (C₂ * C₁)
end

lemma quadratic_totallyReal_or_cm (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) :
    NumberField.IsTotallyReal K ∨
      (NumberField.IsTotallyComplex K ∧
        2 * Module.finrank ℚ (NumberField.maximalRealSubfield K) = Module.finrank ℚ K) := by
  have hrank := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  change NumberField.InfinitePlace.nrRealPlaces K +
    2 * NumberField.InfinitePlace.nrComplexPlaces K = Module.finrank ℚ K at hrank
  rcases Nat.eq_zero_or_pos (NumberField.InfinitePlace.nrComplexPlaces K) with hc0 | hc_pos
  · exact Or.inl ((NumberField.nrComplexPlaces_eq_zero_iff (K := K)).mp hc0)
  · right
    have hr0 : NumberField.InfinitePlace.nrRealPlaces K = 0 := by omega
    have hTC : NumberField.IsTotallyComplex K :=
      (NumberField.nrRealPlaces_eq_zero_iff (K := K)).mp hr0
    refine ⟨hTC, ?_⟩
    set F₀ := NumberField.maximalRealSubfield K
    have hpos : 0 < Module.finrank ℚ F₀ := Module.finrank_pos
    have hpos_top : 0 < Module.finrank F₀ K := Module.finrank_pos
    have hmul : Module.finrank ℚ F₀ * Module.finrank F₀ K = 2 :=
      (Module.finrank_mul_finrank ℚ F₀ K).trans hd
    have hle : Module.finrank ℚ F₀ ≤ 2 := by
      rw [← hmul]
      exact Nat.le_mul_of_pos_right _ hpos_top
    have hne2 : Module.finrank ℚ F₀ ≠ 2 := by
      intro hf2
      have htop_rk : Module.finrank F₀ K = 1 := by
        rw [hf2] at hmul; omega
      have hbij := (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := F₀) (E := K)).mp htop_rk
      have htop : F₀ = ⊤ := by
        ext x
        simp only [Subfield.mem_top, iff_true]
        obtain ⟨y, rfl⟩ := hbij.2 x
        exact y.2
      haveI : NumberField.IsTotallyReal K :=
        NumberField.maximalRealSubfield_eq_top_iff_isTotallyReal.mp htop
      have hc0' : NumberField.InfinitePlace.nrComplexPlaces K = 0 :=
        NumberField.IsTotallyReal.nrComplexPlaces_eq_zero (K := K)
      omega
    omega

open MeasureTheory Finset Set Filter Asymptotics Complex ArithmeticFunction WeierstrassCurve
  NumberField IsDedekindDomain Polynomial
open scoped MatrixGroups ModularForm Topology

lemma theta_axis_from_cusp (E : WeierstrassCurve.Affine ℚ) {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (ha : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n * x)) : ℂ)) =
      f (UpperHalfPlane.ofComplex (I * ↑(x / (2 * Real.pi)))) := by
  let z := UpperHalfPlane.ofComplex (I * ↑(x / (2 * Real.pi)))
  have hden : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hip : 0 < (I * ↑(x / (2 * Real.pi)) : ℂ).im := by
    simpa only [I_mul_im, ofReal_re] using div_pos hx hden
  have hpar : Function.Periodic.qParam 1 (z : ℂ) = ↑(Real.exp (-x)) := by
    rw [Function.Periodic.qParam, ofReal_exp]
    congr 1
    simp only [z, UpperHalfPlane.ofComplex_apply_of_im_pos hip, ofReal_one, div_one,
      ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_neg]
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring_nf
    simp [I_sq]
  have hp : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  have hq := ModularForm.hasSum_qExpansion f one_pos hp z
  rw [← hq.tsum_eq]
  apply tsum_congr
  intro n
  rw [hpar, ← ofReal_pow, ← Real.exp_nat_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [CuspFormClass.qExpansion_coeff_zero f one_pos hp]
    simp
  · rw [ha n hn, mul_neg]

lemma rescale_zero {g : ℝ → ℂ} {c : ℝ} (hc : 0 < c) {r : ℝ}
    (h : g =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r)) :
    (fun x : ℝ ↦ g (x / c)) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r) := by
  have hT : Tendsto (fun x : ℝ ↦ x / c) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : ContinuousAt (fun x : ℝ ↦ x / c) 0 := by fun_prop
      simpa only [zero_div] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
      exact div_pos hx hc
  obtain ⟨C, hC⟩ := (h.comp_tendsto hT).bound
  refine IsBigO.of_bound (C * c ^ (-r)) ?_
  filter_upwards [hC, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hbound hx
  change 0 < x at hx
  change ‖g (x / c)‖ ≤ C * ‖(x / c) ^ r‖ at hbound
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_pos hx hc).le _), Real.div_rpow hx.le hc.le] at hbound
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg hc.le]
  convert hbound using 1
  ring

lemma theta_flat_from_cusp (E : WeierstrassCurve.Affine ℚ) {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (ha : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (r : ℝ) :
    (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n * x)) : ℂ))
      =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r) := by
  have he := (CuspForm.isStrongFEPair (two_pos : (0 : ℤ) < 2) f).hf_zero r
  change (fun t : ℝ ↦ f (UpperHalfPlane.ofComplex (I * t))) =O[𝓝[>] 0] (fun t ↦ t ^ r) at he
  apply (rescale_zero (mul_pos (by norm_num : 0 < (2 : ℝ)) Real.pi_pos) he).congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  exact (theta_axis_from_cusp E f ha hx).symm

lemma equationFiber_natCard_le_two {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) (x : F) :
    Nat.card {y : F // W.Equation x y} ≤ 2 := by
  let p : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree <;> norm_num
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  rw [show Nat.card {y : F // W.Equation x y} = Set.ncard {y : F | W.Equation x y} from rfl]
  have hset : {y : F | W.Equation x y} = p.rootSet F := by
    ext y
    rw [Polynomial.mem_rootSet_of_ne hp0, aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self,
      Polynomial.map_id, Set.mem_setOf_eq, WeierstrassCurve.Affine.equation_iff]
    dsimp [p]
    simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    constructor <;> intro h <;> linear_combination h
  rw [hset]
  exact (Polynomial.ncard_rootSet_le p F).trans hdeg.le

lemma natCard_point_bounds {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  letI : Fintype F := Fintype.ofFinite F
  let encode : W.Point → Option {xy : F × F // W.Equation xy.1 xy.2}
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hinj : Function.Injective encode := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [encode]
  letI : Finite W.Point := Finite.of_injective encode hinj
  let eqv : {xy : F × F // W.Equation xy.1 xy.2} ≃ Σ x : F, {y : F // W.Equation x y} :=
    { toFun := fun xy ↦ ⟨xy.1.1, xy.1.2, xy.2⟩
      invFun := fun xy ↦ ⟨(xy.1, xy.2.1), xy.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨@Nat.card_pos W.Point ⟨.zero⟩ _, ?_⟩
  calc
    Nat.card W.Point ≤ Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := Finite.card_option
    _ = (∑ x : F, Nat.card {y : F // W.Equation x y}) + 1 := by
      rw [Nat.card_congr eqv, Nat.card_sigma]
    _ ≤ (∑ _x : F, 2) + 1 := by
      gcongr with x
      exact equationFiber_natCard_le_two W x
    _ = 2 * Nat.card F + 1 := by simp [Nat.card_eq_fintype_card, mul_comm]

lemma powerSeries_inv_quad_bound {a b q : ℤ} (hq : 1 ≤ q) (ha : |a| ≤ q) (hb : |b| ≤ q)
    (F : PowerSeries ℤ)
    (hF : F * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1) :
    ∀ m : ℕ, |F.coeff m| ≤ (2 * q) ^ m := by
  have hpoly : ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]
  rw [hpoly] at hF
  have h0 : F.coeff 0 = 1 := by
    have hc := congrArg (PowerSeries.coeff 0) hF
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [mul_add, mul_sub, mul_one, map_add, map_sub, map_mul] using hc
  have hmul1 : ∀ k : ℕ, (F * (PowerSeries.C a * PowerSeries.X)).coeff (k + 1) = a * F.coeff k := by
    intro k
    have : F * (PowerSeries.C a * PowerSeries.X) = (PowerSeries.C a * F) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  have hmul2_one : (F * (PowerSeries.C b * PowerSeries.X ^ 2)).coeff 1 = 0 := by
    have : F * (PowerSeries.C b * PowerSeries.X ^ 2) =
        ((PowerSeries.C b * F) * PowerSeries.X) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have hmul2 : ∀ k : ℕ, (F * (PowerSeries.C b * PowerSeries.X ^ 2)).coeff (k + 2) = b * F.coeff k := by
    intro k
    have : F * (PowerSeries.C b * PowerSeries.X ^ 2) =
        ((PowerSeries.C b * F) * PowerSeries.X) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | n
    · rw [h0]; simp
    · have h1 := congrArg (PowerSeries.coeff 1) hF
      rw [mul_add, mul_sub, mul_one, map_add, map_sub, hmul1 0, hmul2_one, add_zero, h0, mul_one,
        PowerSeries.coeff_one, if_neg one_ne_zero] at h1
      have hF1 : F.coeff 1 = a := sub_eq_zero.mp h1
      rw [hF1, pow_one]; linarith
    · have hn := congrArg (PowerSeries.coeff (n + 2)) hF
      rw [mul_add, mul_sub, mul_one, map_add, map_sub, hmul1 (n + 1), hmul2 n,
        PowerSeries.coeff_one, if_neg (by omega)] at hn
      have hrec : F.coeff (n + 2) = a * F.coeff (n + 1) + (-b) * F.coeff n := by linarith
      have ih1 : |F.coeff (n + 1)| ≤ (2 * q) ^ (n + 1) := ih (n + 1) (by omega)
      have ih0 : |F.coeff n| ≤ (2 * q) ^ n := ih n (by omega)
      have hpow0 : 0 ≤ (2 * q) ^ n := pow_nonneg (by linarith) n
      have hpow1 : 0 ≤ (2 * q) ^ (n + 1) := pow_nonneg (by linarith) (n + 1)
      rw [hrec]
      calc
        |a * F.coeff (n + 1) + (-b) * F.coeff n|
            ≤ |a * F.coeff (n + 1)| + |(-b) * F.coeff n| := abs_add_le _ _
        _ = |a| * |F.coeff (n + 1)| + |b| * |F.coeff n| := by rw [abs_mul, abs_mul, abs_neg]
        _ ≤ q * (2 * q) ^ (n + 1) + q * (2 * q) ^ n :=
          add_le_add (mul_le_mul ha ih1 (abs_nonneg _) (by linarith))
            (mul_le_mul hb ih0 (abs_nonneg _) (by linarith))
        _ = (2 * q ^ 2 + q) * (2 * q) ^ n := by rw [pow_succ]; ring
        _ ≤ (4 * q ^ 2) * (2 * q) ^ n := mul_le_mul_of_nonneg_right (by nlinarith) hpow0
        _ = (2 * q) ^ (n + 2) := by rw [pow_add]; ring

lemma localPowerSeries_coeff_bound {R V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field V] [Algebra R V] [IsFractionRing R V]
    [Finite (IsLocalRing.ResidueField R)] (W : WeierstrassCurve V) (m : ℕ) :
    |(((W.localPowerSeries R).coeff m : ℤ) : ℝ)| ≤
      (2 * (Nat.card (IsLocalRing.ResidueField R) : ℝ)) ^ m := by
  classical
  let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
  have hq_pos : 0 < Nat.card (IsLocalRing.ResidueField R) :=
    Nat.card_pos (α := IsLocalRing.ResidueField R)
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hFp : W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 := by
    have hc : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
      unfold localPolynomial
      split_ifs <;> simp
    exact PowerSeries.invOfUnit_mul _ _ hc
  suffices hint : |(W.localPowerSeries R).coeff m| ≤ (2 * q) ^ m by
    exact_mod_cast hint
  obtain ⟨a, b, ha, hb, hp⟩ : ∃ a b : ℤ, |a| ≤ q ∧ |b| ≤ q ∧
      W.localPolynomial R = 1 - C a * X + C b * X ^ 2 := by
    unfold localPolynomial
    split_ifs with hg hm hm'
    · let C' := ((W.minimal R).reduction R).toAffine
      obtain ⟨hlo, hhi⟩ := natCard_point_bounds C'
      refine ⟨q + 1 - (Nat.card C'.Point : ℤ), q, ?_, ?_, rfl⟩
      · rw [abs_le]
        dsimp [q] at *
        constructor <;> omega
      · rw [abs_of_nonneg (by linarith)]
    · refine ⟨1, 0, by rw [abs_one]; exact hq, by simp; linarith, by simp⟩
    · refine ⟨-1, 0, by simp [hq], by simp; linarith, ?_⟩
      ext k; rcases k with _ | _ | k <;> simp
    · refine ⟨0, 0, by simp; linarith, by simp; linarith, by simp⟩
  rw [hp] at hFp
  exact powerSeries_inv_quad_bound hq ha hb _ hFp m

lemma comap_maximalIdeal_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap (𝓞 K) K x : K) : v.adicCompletion K) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

lemma adicCompletionIntegers_residueField_equiv {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty ((𝓞 K ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) := by
  refine ⟨RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
    (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v).symm)) ⟨?_, ?_⟩⟩
  · exact Ideal.quotientMap_injective' (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hball : {z : v.adicCompletion K | Valued.v (z - (x : v.adicCompletion K)) < 1} ∈
        nhds (x : v.adicCompletion K) := by
      rw [Valued.mem_nhds]
      exact ⟨1, fun z hz ↦ by simpa using hz⟩
    obtain ⟨w, hwball, z, rfl⟩ :=
      mem_closure_iff_nhds.mp ((v.denseRange_algebraMap K) (x : v.adicCompletion K)) _ hball
    rw [Set.mem_setOf_eq] at hwball
    have hz1 : v.valuation K z ≤ 1 := by
      rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
        (v.valuedAdicCompletion_eq_valuation' z).symm]
      calc Valued.v (algebraMap K (v.adicCompletion K) z)
          = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
              + (x : v.adicCompletion K)) := by ring_nf
        _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
              (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
        _ ≤ 1 := max_le hwball.le x.2
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine Ideal.Quotient.eq.mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      (WithZero (Multiplicative ℤ))))).mpr ?_
    have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
        algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), ← map_sub,
        show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap (𝓞 K) K a)) =
          v.valuation K (z - algebraMap (𝓞 K) K a) from v.valuedAdicCompletion_eq_valuation' _,
        Valuation.map_sub_swap]
      simpa using ha
    rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    calc Valued.v ((x : v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) a)
        = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
            + (algebraMap K (v.adicCompletion K) z - algebraMap (𝓞 K) (v.adicCompletion K) a)) := by
          ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

lemma local_card_eq_norm {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm := by
  obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv v
  exact Nat.card_congr e.symm.toEquiv

lemma prime_norm_sq_summable (K : Type*) [Field K] [NumberField K] :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ 2)⁻¹) := by
  classical
  let A : ℕ → ℂ := fun n ↦ Nat.card {I : Ideal (𝓞 K) | I.absNorm = n}
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨x, hx, hx2⟩ :=
    (hn.and ((eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds)).exists
  have hxS : LSeriesSummable A x := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
  have htS : LSeriesSummable A (2 : ℝ) := hxS.of_re_le_re hx2.le
  have hnorm := summable_norm_iff.mpr htS
  let F : Ideal (𝓞 K) → ℝ := fun I ↦ ((I.absNorm : ℝ) ^ 2)⁻¹
  have hId : Summable F := by
    apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I | I.absNorm = n})
      (fun I ↦ by dsimp [F]; positivity)
      (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
    have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) | I.absNorm = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    constructor
    · intro n
      letI : Fintype {I : Ideal (𝓞 K) | I.absNorm = n} := @Fintype.ofFinite _ (hfin n)
      exact (hasSum_fintype _).summable
    · apply hnorm.congr
      intro n
      letI : Fintype {I : Ideal (𝓞 K) | I.absNorm = n} := @Fintype.ofFinite _ (hfin n)
      change ‖LSeries.term A ((2 : ℝ) : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) | I.absNorm = n}), F i.val
      rw [LSeries.norm_term_eq]
      have he (i : {I : Ideal (𝓞 K) | I.absNorm = n}) : F i.val = ((n : ℝ) ^ 2)⁻¹ :=
        congrArg (fun a : ℕ ↦ ((a : ℝ) ^ 2)⁻¹) i.property
      simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Complex.ofReal_re, Real.rpow_two]
      by_cases h : n = 0
      · simp [h]
      · simp [h, A, div_eq_mul_inv, Nat.card_eq_fintype_card]
  exact hId.comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

lemma boundedSums_mul_three {B D : ℝ} {f g : ArithmeticFunction ℤ}
    (hf : ∀ S : Finset ℕ, ∑ n ∈ S, |((f n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ B)
    (hg : ∀ S : Finset ℕ, ∑ n ∈ S, |((g n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ D) :
    ∀ S : Finset ℕ, ∑ n ∈ S, |(((f * g) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ B * D := by
  classical
  intro S
  let wf : ℕ → ℝ := fun n ↦ |((f n : ℤ) : ℝ)| / (n : ℝ) ^ 3
  let wg : ℕ → ℝ := fun n ↦ |((g n : ℤ) : ℝ)| / (n : ℝ) ^ 3
  let H : ℕ × ℕ → ℝ := fun p ↦ wf p.1 * wg p.2
  have hterm (n : ℕ) : |(((f * g) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ ∑ p ∈ n.divisorsAntidiagonal, H p := by
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc
      _ ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro p hp
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [← he, Nat.cast_mul, mul_pow, Int.cast_mul, abs_mul]
        dsimp [H, wf, wg]
        ring
  let pairs := S.biUnion Nat.divisorsAntidiagonal
  have hdis : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦ h
      ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : pairs ⊆ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd) :=
    fun p hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ hterm n
    _ = ∑ p ∈ pairs, H p := (sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd), H p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by dsimp [H, wf, wg]; positivity
    _ = (∑ i ∈ pairs.image Prod.fst, wf i) * ∑ j ∈ pairs.image Prod.snd, wg j := by
      rw [sum_product, sum_mul_sum]
    _ ≤ B * D := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ by dsimp [wg]; positivity)
      (by simpa using hf ∅)

lemma lFunction_summable_three (K : Type*) [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    Summable (fun n : ℕ ↦ ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3) := by
  classical
  let q : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ v.asIdeal.absNorm
  let G : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let F : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v ↦ ofPowerSeries (q v) (G v)
  letI : Northcott q := ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩
  have hfin_res : ∀ v : HeightOneSpectrum (𝓞 K),
      Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
    intro v
    obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv v
    haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) e.toEquiv
  have hq2 : ∀ v, 1 < q v := by
    intro v
    letI : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      @Fintype.ofFinite _ (hfin_res v)
    letI : Field (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := inferInstance
    dsimp [q]
    rw [← local_card_eq_norm v, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have h0 : ∀ v, (G v).constantCoeff = 1 := fun v ↦ by simp [G, localPowerSeries]
  have hloc : ∀ v, ∀ S : Finset ℕ, ∑ n ∈ S, |((F v n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤
      1 + 4 * ((q v : ℝ) ^ 2)⁻¹ := by
    intro v S
    let w : ℕ → ℝ := fun n ↦ |((F v n : ℤ) : ℝ)| / (n : ℝ) ^ 3
    let r : ℝ := 2 * ((q v : ℝ) ^ 2)⁻¹
    have hqv2 : (2 : ℝ) ≤ q v := by exact_mod_cast hq2 v
    have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
    have hr_half : r ≤ 1 / 2 := by
      dsimp [r]
      have hsq : (4 : ℝ) ≤ (q v : ℝ) ^ 2 := by nlinarith
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hgeom := hasSum_geometric_of_lt_one hr_nonneg (hr_half.trans_lt (by norm_num))
    have hcoeff (m : ℕ) : w (q v ^ m) ≤ r ^ m := by
      letI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := hfin_res v
      have hb := localPowerSeries_coeff_bound (R := v.adicCompletionIntegers K)
        (W.baseChange (v.adicCompletion K)) m
      rw [local_card_eq_norm v] at hb
      dsimp [w, F, q]
      rw [ofPowerSeries_apply_pow (hq2 v), Nat.cast_pow, ← pow_mul, mul_comm m 3, pow_mul]
      calc
        |(((G v).coeff m : ℤ) : ℝ)| / ((v.asIdeal.absNorm : ℝ) ^ 3) ^ m
            ≤ (2 * (v.asIdeal.absNorm : ℝ)) ^ m / ((v.asIdeal.absNorm : ℝ) ^ 3) ^ m :=
          div_le_div_of_nonneg_right hb (by positivity)
        _ = r ^ m := by
          rw [← div_pow]
          congr 1
          dsimp [r, q]
          field_simp
    have hoff (n : ℕ) (hn : n ∉ Set.range (q v ^ ·)) : w n = 0 := by
      simp [w, F, ofPowerSeries_apply (hq2 v), Function.extend_apply' _ _ _ hn]
    have hinj := Nat.pow_right_injective (hq2 v)
    have hsub : Function.support w ⊆ Set.range (q v ^ ·) := fun n hn ↦ by
      by_contra he; exact hn (hoff n he)
    have hcomp : Summable (w ∘ (q v ^ ·)) :=
      hgeom.summable.of_nonneg_of_le (fun _ ↦ by dsimp [w]; positivity) hcoeff
    have hw := (hinj.summable_iff hoff).mp hcomp
    calc
      ∑ n ∈ S, w n ≤ ∑' n, w n := hw.sum_le_tsum S (fun _ _ ↦ by dsimp [w]; positivity)
      _ = ∑' m : ℕ, w (q v ^ m) := (hinj.tsum_eq hsub).symm
      _ ≤ ∑' m : ℕ, r ^ m := hcomp.tsum_le_tsum hcoeff hgeom.summable
      _ = (1 - r)⁻¹ := hgeom.tsum_eq
      _ ≤ 1 + 4 * ((q v : ℝ) ^ 2)⁻¹ := by
        have h1mr : 1 / 2 ≤ 1 - r := by linarith
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        dsimp [r] at h1mr ⊢
        nlinarith [show 0 ≤ ((q v : ℝ) ^ 2)⁻¹ by positivity]
  let b : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ 4 * ((q v : ℝ) ^ 2)⁻¹
  have hb0 : ∀ v, 0 ≤ b v := fun v ↦ by dsimp [b]; positivity
  have hbsu : Summable b := (prime_norm_sq_summable K).mul_left 4
  have hprod (T : Finset (HeightOneSpectrum (𝓞 K))) :
      ∀ S : Finset ℕ, ∑ n ∈ S, |(((∏ v ∈ T, F v) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ ∏ v ∈ T, (1 + b v) := by
    induction T using Finset.induction_on with
    | empty =>
      intro S
      have he (n : ℕ) : |(((1 : ArithmeticFunction ℤ) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 =
          if n = 1 then 1 else 0 := by
        by_cases h : n = 1 <;> simp [h]
      simp_rw [Finset.prod_empty, he]
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    | insert v T hv ih =>
      intro S
      rw [prod_insert hv, prod_insert hv]
      exact boundedSums_mul_three (hloc v) ih S
  have hstab := tendsTo_eulerProduct_ofPowerSeries q G h0
  have heqF : W.LFunction = eulerProduct F := by
    unfold WeierstrassCurve.LFunction localEulerFactor
    simp only [F, q, G, local_card_eq_norm]
  have hB : ∀ S : Finset ℕ, ∑ n ∈ S, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 ≤
      Real.exp (∑' v, b v) := by
    intro S
    rw [heqF]
    obtain ⟨T, hT⟩ := (S.eventually_all.mpr fun n _ ↦ hstab n).exists
    calc
      ∑ n ∈ S, ‖((eulerProduct F n : ℤ) : ℂ)‖ / (n : ℝ) ^ 3
          = ∑ n ∈ S, |(((∏ v ∈ T, F v) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [Complex.norm_intCast, ← hT n hn]
      _ ≤ ∏ v ∈ T, (1 + b v) := hprod T S
      _ ≤ Real.exp (∑ v ∈ T, b v) := Real.prod_one_add_le_exp_sum T hb0
      _ ≤ Real.exp (∑' v, b v) := Real.exp_le_exp.mpr (hbsu.sum_le_tsum T (fun v _ ↦ hb0 v))
  exact summable_of_sum_le (fun n ↦ by positivity) hB

lemma amgm_exp_lower (m : ℕ) {t : ℝ} (ht : 0 < t) (u : Fin m → ℝ) :
    ((m + 1 : ℕ) : ℝ) * t ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤
      t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  let s : ℝ := Real.log t / d
  have hes : Real.exp s = t ^ (1 / d) := by
    rw [Real.rpow_def_of_pos ht]
    congr 1; dsimp [s]; ring
  have hms : Real.exp ((m + 1 : ℝ) * s) = t := by
    have : (m + 1 : ℝ) * s = Real.log t := by
      dsimp [s, d]; push_cast; field_simp [hd.ne']
    rw [this, Real.exp_log ht]
  have h0 : Real.exp s * (1 + (m : ℝ) * s - ∑ i, u i) ≤ t * Real.exp (-(∑ i, u i)) := by
    have hlin := Real.add_one_le_exp ((m : ℝ) * s - ∑ i, u i)
    calc
      Real.exp s * (1 + (m : ℝ) * s - ∑ i, u i)
          = Real.exp s * (((m : ℝ) * s - ∑ i, u i) + 1) := by ring
      _ ≤ Real.exp s * Real.exp ((m : ℝ) * s - ∑ i, u i) :=
          mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
      _ = Real.exp ((m + 1 : ℝ) * s) * Real.exp (-(∑ i, u i)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = t * Real.exp (-(∑ i, u i)) := by rw [hms]
  have hi : ∀ i : Fin m, Real.exp s * (1 + u i - s) ≤ Real.exp (u i) := by
    intro i
    have hlin := Real.add_one_le_exp (u i - s)
    calc
      Real.exp s * (1 + u i - s) = Real.exp s * ((u i - s) + 1) := by ring
      _ ≤ Real.exp s * Real.exp (u i - s) := mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
      _ = Real.exp (u i) := by rw [← Real.exp_add]; congr 1; ring
  have hsum : ∑ i : Fin m, Real.exp s * (1 + u i - s) ≤ ∑ i : Fin m, Real.exp (u i) :=
    Finset.sum_le_sum fun i _ ↦ hi i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
  rw [show t ^ (1 / ((m + 1 : ℕ) : ℝ)) = Real.exp s from hes.symm]
  have hcomb := add_le_add h0 hsum
  calc
    ((m + 1 : ℕ) : ℝ) * Real.exp s
        = Real.exp s * (1 + (m : ℝ) * s - ∑ i, u i) +
            Real.exp s * ((m : ℝ) + ∑ i, u i - (m : ℝ) * s) := by push_cast; ring
    _ ≤ t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := hcomb

lemma phi_one_coord_sq_le {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) (j : Fin m) :
    (u j) ^ 2 / (4 * (m : ℝ) ^ 2) ≤ Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hexp_ge : Real.exp (|u j| / (m : ℝ)) ≤ Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
    rcases le_total 0 (u j) with huj | huj
    · rw [abs_of_nonneg huj]
      have hdiv : u j / (m : ℝ) ≤ u j := div_le_self huj hmR
      have h1 : Real.exp (u j / (m : ℝ)) ≤ Real.exp (u j) := Real.exp_le_exp.mpr hdiv
      have h2 : Real.exp (u j) ≤ ∑ i, Real.exp (u i) :=
        Finset.single_le_sum (fun i _ ↦ (Real.exp_pos (u i)).le) (Finset.mem_univ j)
      linarith [Real.exp_pos (-(∑ i, u i))]
    · rw [abs_of_nonpos huj]
      let s : ℝ := -(u j) / (m : ℝ)
      have hms : (m : ℝ) * s = -(u j) := by dsimp [s]; field_simp [hm0.ne']
      have hsum_split : ∑ i : Fin m, u i = u j + ∑ i ∈ Finset.univ.erase j, u i :=
        (Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)).symm
      have h0 : Real.exp s * (1 + ((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) ≤
          Real.exp (-(∑ i, u i)) := by
        have hlin := Real.add_one_le_exp (((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i)
        calc
          Real.exp s * (1 + ((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i)
              = Real.exp s * ((((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) + 1) := by ring
          _ ≤ Real.exp s * Real.exp (((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) :=
              mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
          _ = Real.exp (-(∑ i, u i)) := by
              rw [← Real.exp_add, hsum_split]
              congr 1
              linarith [hms]
      have hi : ∀ i ∈ Finset.univ.erase j, Real.exp s * (1 + u i - s) ≤ Real.exp (u i) := by
        intro i _
        have hlin := Real.add_one_le_exp (u i - s)
        calc
          Real.exp s * (1 + u i - s) = Real.exp s * ((u i - s) + 1) := by ring
          _ ≤ Real.exp s * Real.exp (u i - s) := mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
          _ = Real.exp (u i) := by rw [← Real.exp_add]; congr 1; ring
      have herase := Finset.sum_le_sum hi
      have hcard : ((Finset.univ.erase j : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        simpa using Nat.cast_sub hm
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, hcard] at herase
      have hle_sum : ∑ i ∈ Finset.univ.erase j, Real.exp (u i) ≤ ∑ i : Fin m, Real.exp (u i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
          (fun i _ _ ↦ (Real.exp_pos (u i)).le)
      have hcomb : (m : ℝ) * Real.exp s ≤ Real.exp (-(∑ i, u i)) + ∑ i : Fin m, Real.exp (u i) := by
        have hadd := add_le_add h0 (herase.trans hle_sum)
        calc
          (m : ℝ) * Real.exp s = Real.exp s * (1 + ((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) +
              Real.exp s * ((m : ℝ) - 1 + ∑ i ∈ Finset.univ.erase j, u i - ((m : ℝ) - 1) * s) := by ring
          _ ≤ _ := hadd
      have h1m : Real.exp s ≤ (m : ℝ) * Real.exp s :=
        le_mul_of_one_le_left (Real.exp_pos s).le hmR
      exact h1m.trans hcomb
  have hsq : (u j) ^ 2 / (4 * (m : ℝ) ^ 2) ≤ Real.exp (|u j| / (m : ℝ)) := by
    have hn : 0 ≤ |u j| / (2 * (m : ℝ)) := by positivity
    have hle : |u j| / (2 * (m : ℝ)) ≤ Real.exp (|u j| / (2 * (m : ℝ))) := by
      linarith [Real.add_one_le_exp (|u j| / (2 * (m : ℝ)))]
    calc
      (u j) ^ 2 / (4 * (m : ℝ) ^ 2) = (|u j| / (2 * (m : ℝ))) ^ 2 := by
        rw [div_pow, sq_abs]; ring
      _ ≤ Real.exp (|u j| / (2 * (m : ℝ))) ^ 2 := pow_le_pow_left₀ hn hle 2
      _ = Real.exp (|u j| / (m : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  exact hsq.trans hexp_ge

lemma phi_one_sum_sq_le {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) :
    ∑ j : Fin m, (u j) ^ 2 / (4 * (m : ℝ) ^ 3) ≤
      Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ phi_one_coord_sq_le hm u j
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div] at hsum
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  calc
    ∑ j : Fin m, (u j) ^ 2 = ((∑ j : Fin m, (u j) ^ 2) / (4 * (m : ℝ) ^ 2)) * (4 * (m : ℝ) ^ 2) := by
      field_simp [hm0.ne']
    _ ≤ ((m : ℝ) * (Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) * (4 * (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)) * (4 * (m : ℝ) ^ 3) := by ring

lemma kernel_bound_multidim {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    ‖∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))‖ ≤
      ((∫ y : ℝ, Real.exp (-(1 / (8 * (m : ℝ) ^ 3)) * y ^ 2)) ^ m) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) / 2) * t ^ (1 / ((m + 1 : ℕ) : ℝ))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < 1 / (8 * (m : ℝ) ^ 3) := by positivity
  let f : (Fin m → ℝ) → ℝ :=
    fun u ↦ Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let g1 : ℝ → ℝ := fun y ↦ Real.exp (-(1 / (8 * (m : ℝ) ^ 3)) * y ^ 2)
  let g : (Fin m → ℝ) → ℝ := fun u ↦ ∏ j : Fin m, g1 (u j)
  have hg1 : Integrable g1 := integrable_exp_neg_mul_sq hc
  have hg : Integrable g := Integrable.fintype_prod (f := fun _ y ↦ g1 y) (fun _ ↦ hg1)
  let E_decay : ℝ := Real.exp (-(((m + 1 : ℕ) : ℝ) / 2) * t ^ (1 / ((m + 1 : ℕ) : ℝ)))
  have hmajor : ∀ u : Fin m → ℝ, f u ≤ E_decay * g u := by
    intro u
    have ht_pos : 0 < t := by linarith
    have ham := amgm_exp_lower m ht_pos u
    have hphi1 : Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) ≤
        t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
      have : 1 * Real.exp (-(∑ i, u i)) ≤ t * Real.exp (-(∑ i, u i)) :=
        mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
      linarith
    have hsq := (phi_one_sum_sq_le hm u).trans hphi1
    have hg_eq : g u = Real.exp (-(∑ j : Fin m, (1 / (8 * (m : ℝ) ^ 3)) * (u j) ^ 2)) := by
      dsimp [g, g1]
      rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    dsimp [f, E_decay]
    rw [hg_eq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq' : ∑ j : Fin m, (1 / (8 * (m : ℝ) ^ 3)) * (u j) ^ 2 =
        (1 / 2) * ∑ j : Fin m, (u j) ^ 2 / (4 * (m : ℝ) ^ 3) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq']
    linarith
  have hgp : Integrable (fun u ↦ E_decay * g u) := hg.const_mul E_decay
  have hfn : ∀ u, 0 ≤ f u := fun _ ↦ (Real.exp_pos _).le
  have hf : Integrable f := hgp.mono' (by dsimp [f]; fun_prop) (Eventually.of_forall fun u ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfn u)]
    exact hmajor u)
  change ‖∫ u, f u‖ ≤ ((∫ y, g1 y) ^ m) * E_decay
  have hprod_int : ∫ u : Fin m → ℝ, g u = (∫ y : ℝ, g1 y) ^ m := by
    simpa [g, Fintype.card_fin] using integral_fintype_prod_volume_eq_pow (ι := Fin m) g1
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hfn), mul_comm, ← hprod_int,
    ← integral_const_mul]
  exact integral_mono hf hgp hmajor

lemma kernel_continuousOn {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (fun t : ℝ ↦ ∫ u : Fin m → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) (Set.Ioi 0) := by
  intro t₀ ht₀
  rw [Set.mem_Ioi] at ht₀
  refine ContinuousAt.continuousWithinAt ?_
  let δ : ℝ := min 1 (t₀ / 2)
  have hδ0 : 0 < δ := lt_min zero_lt_one (half_pos ht₀)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < δ / (4 * (m : ℝ) ^ 3) := by positivity
  let g1 : ℝ → ℝ := fun y ↦ Real.exp (-(δ / (4 * (m : ℝ) ^ 3)) * y ^ 2)
  let bound : (Fin m → ℝ) → ℝ := fun u ↦ ∏ j : Fin m, g1 (u j)
  have hbound : Integrable bound :=
    Integrable.fintype_prod (f := fun _ y ↦ g1 y) (fun _ ↦ integrable_exp_neg_mul_sq hc)
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound ?_
  · exact Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Ioi_mem_nhds (half_lt_self ht₀)] with t ht
    refine Eventually.of_forall fun u ↦ ?_
    have htδ : δ ≤ t := (min_le_right 1 (t₀ / 2)).trans (Set.mem_Ioi.mp ht).le
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : δ * (Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)) ≤
        t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
      have ha : δ * Real.exp (-(∑ i, u i)) ≤ t * Real.exp (-(∑ i, u i)) :=
        mul_le_mul_of_nonneg_right htδ (Real.exp_pos _).le
      have hb : δ * ∑ i, Real.exp (u i) ≤ 1 * ∑ i, Real.exp (u i) :=
        mul_le_mul_of_nonneg_right hδ1 (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le)
      linarith
    have h2 := mul_le_mul_of_nonneg_left (phi_one_sum_sq_le hm u) hδ0.le
    have hbound_eq : bound u = Real.exp (-(∑ j : Fin m, (δ / (4 * (m : ℝ) ^ 3)) * (u j) ^ 2)) := by
      dsimp [bound, g1]
      rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    rw [hbound_eq]
    apply Real.exp_le_exp.mpr
    have hsum_eq : ∑ j : Fin m, (δ / (4 * (m : ℝ) ^ 3)) * (u j) ^ 2 =
        δ * ∑ j : Fin m, (u j) ^ 2 / (4 * (m : ℝ) ^ 3) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]
    linarith
  · exact Eventually.of_forall fun u ↦ Continuous.continuousAt (by fun_prop)

lemma pow_mul_exp_neg_le (k : ℕ) {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) :
    z ^ k * Real.exp (-(b * z)) ≤ ((k : ℝ) / b) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.exp_le_one_iff, mul_nonneg hb.le hz]
  · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hy : 0 ≤ b * z / (k : ℝ) := by positivity
    have hle : b * z / (k : ℝ) ≤ Real.exp (b * z / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (b * z / (k : ℝ))]
    have hp : (b / (k : ℝ)) ^ k * z ^ k ≤ Real.exp (b * z) := by
      calc
        (b / (k : ℝ)) ^ k * z ^ k = (b * z / (k : ℝ)) ^ k := by rw [← mul_pow]; ring_nf
        _ ≤ Real.exp (b * z / (k : ℝ)) ^ k := pow_le_pow_left₀ hy hle k
        _ = Real.exp (b * z) := by
          rw [← Real.exp_nat_mul]
          congr 1; field_simp [hkR.ne']
    have hc : ((k : ℝ) / b) ^ k * (b / (k : ℝ)) ^ k = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hb.ne', div_self hkR.ne', one_pow]
    apply le_of_mul_le_mul_right _ (show 0 < (b / (k : ℝ)) ^ k by positivity)
    rw [hc]
    calc
      z ^ k * Real.exp (-(b * z)) * (b / (k : ℝ)) ^ k
          = ((b / (k : ℝ)) ^ k * z ^ k) * Real.exp (-(b * z)) := by ring
      _ ≤ Real.exp (b * z) * Real.exp (-(b * z)) :=
          mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma ofReal_exp_cpow (x : ℝ) (z : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ z = Complex.exp (z * x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, mul_comm]

lemma integral_exp_mul_exp_neg_exp {s : ℂ} (hs : 0 < s.re) :
    ∫ u : ℝ, Complex.exp (s * u) * ((Real.exp (-Real.exp u) : ℝ) : ℂ) = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1))
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  rw [h]
  congr 1; funext u
  rw [abs_of_pos (Real.exp_pos u), ofReal_exp_cpow, Complex.real_smul, Complex.ofReal_exp u]
  have key : Complex.exp (s * u) = Complex.exp u * Complex.exp ((s - 1) * u) := by
    rw [← Complex.exp_add]; ring_nf
  rw [key]; ring

lemma integral_rexp_mul_exp_neg_exp {σ : ℝ} (hσ : 0 < σ) :
    ∫ u : ℝ, Real.exp (σ * u) * Real.exp (-Real.exp u) = Real.Gamma σ := by
  rw [Real.Gamma_eq_integral hσ]
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ => Real.exp (-y) * y ^ (σ - 1))
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  rw [h]
  congr 1; funext u
  rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, ← Real.exp_mul, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma integrable_rexp_mul_exp_neg_exp {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : ℝ => Real.exp (σ * u) * Real.exp (-Real.exp u)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rexp_mul_exp_neg_exp hσ]
  exact (Real.Gamma_pos_of_pos hσ).ne'

lemma split_exp_complex (t S A : ℝ) :
    ((Real.exp (-(t * Real.exp (-S) + A)) : ℝ) : ℂ) =
      Complex.exp (-(((Real.exp (-S) : ℝ) : ℂ) * (t : ℂ))) * ((Real.exp (-A) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 2; ring

lemma hasMellin_kernel_multidim (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ ((∫ u : Fin m → ℝ,
        Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ))
      s (Complex.Gamma s ^ (m + 1)) := by
  let F : ℝ → (Fin m → ℝ) → ℂ := fun t u ↦
    (t : ℂ) ^ (s - 1) * ((Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)
  have hint_t : ∀ u : Fin m → ℝ, ∫ t in Ioi (0 : ℝ), F t u =
      Complex.exp (s * (∑ i, u i : ℝ)) * Complex.Gamma s *
        ((Real.exp (-(∑ i, Real.exp (u i))) : ℝ) : ℂ) := by
    intro u
    dsimp only [F]
    simp_rw [split_exp_complex, ← mul_assoc]
    rw [integral_mul_const, Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (Real.exp_pos _)]
    congr 2
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, one_div, ← Real.exp_neg, neg_neg,
      ofReal_exp_cpow]
  have hint_norm : ∀ u : Fin m → ℝ, ∫ t in Ioi (0 : ℝ), ‖F t u‖ =
      Real.Gamma s.re * ∏ i, (Real.exp (s.re * u i) * Real.exp (-Real.exp (u i))) := by
    intro u
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), ‖F t u‖ =
        t ^ (s.re - 1) * Real.exp (-(Real.exp (-(∑ i, u i)) * t)) *
          Real.exp (-(∑ i, Real.exp (u i))) := by
      intro t ht
      dsimp only [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
      simp only [Complex.sub_re, Complex.one_re]
      congr 3; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs (Real.exp_pos _), one_div, ← Real.exp_neg,
      neg_neg, ← Real.exp_mul, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum,
      ← Finset.mul_sum, ← Finset.sum_neg_distrib]
    ring_nf
  have hmeas : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × (Fin m → ℝ) ↦ F p.1 p.2)
    dsimp only [F]; fun_prop
  have hI : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin m → ℝ))) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun u ↦ ?_
      apply Integrable.of_integral_ne_zero
      change ∫ t in Ioi (0 : ℝ), F t u ≠ 0
      rw [hint_t u]
      exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos hs))
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    · simp only [Function.uncurry_apply_pair, hint_norm]
      refine Integrable.const_mul ?_ _
      exact Integrable.fintype_prod (f := fun _ u ↦ Real.exp (s.re * u) * Real.exp (-Real.exp u))
        fun _ ↦ integrable_rexp_mul_exp_neg_exp hs
  have heq : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) •
      ((∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)) =
      fun t ↦ ∫ u : Fin m → ℝ, F t u := by
    funext t
    rw [← integral_complex_ofReal, smul_eq_mul, ← integral_const_mul]
  refine ⟨?_, ?_⟩
  · change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) •
      ((∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)) (Ioi 0)
    rw [heq]
    exact hI.integral_prod_left
  · change ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) •
      ((∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ) = _
    rw [heq, integral_integral_swap hI]
    simp_rw [hint_t]
    have hprod : ∀ u : Fin m → ℝ,
        Complex.exp (s * (∑ i, u i : ℝ)) * Complex.Gamma s *
          ((Real.exp (-(∑ i, Real.exp (u i))) : ℝ) : ℂ) =
        Complex.Gamma s *
          ∏ i, (Complex.exp (s * (u i : ℝ)) * ((Real.exp (-Real.exp (u i)) : ℝ) : ℂ)) := by
      intro u
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
        Complex.ofReal_prod, Complex.ofReal_sum, Finset.mul_sum]
      ring
    simp_rw [hprod]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_pow
      (fun x : ℝ => Complex.exp (s * (x : ℂ)) * ((Real.exp (-Real.exp x) : ℝ) : ℂ)),
      integral_exp_mul_exp_neg_exp hs, Fintype.card_fin, pow_succ']

lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : ℕ → α → E}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  have hlin : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i ↦
    (ofReal_integral_norm_eq_lintegral_enorm (hF_int i)).symm
  have hfin : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun i ↦ (hF_int i).aestronglyMeasurable.enorm)]
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ a ∂μ, HasSum (fun i ↦ F i a) (∑' i, F i a) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun i ↦
      (hF_int i).aestronglyMeasurable.enorm) hfin] with a ha
    have h1 : Summable (fun i ↦ ‖F i a‖₊) := ENNReal.tsum_coe_ne_top_iff_summable.1 ha.ne
    have h2 : Summable (fun i ↦ ‖F i a‖) := by
      simpa only [coe_nnnorm] using NNReal.summable_coe.2 h1
    exact h2.of_norm.hasSum
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n a ↦ ∑ i ∈ Finset.range n, F i a)
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hF_int i).aestronglyMeasurable)
    (hae.mono fun a h ↦ h.tendsto_sum_nat), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun _ ↦ enorm_tsum_le_tsum_enorm) ?_
  exact lt_top_iff_ne_top.2 hfin

lemma integral_norm_comp_mul_left (g : ℝ → ℂ) (s : ℂ) {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ =
      b ^ (-s.re) * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g t‖ := by
  have key := integral_comp_mul_left_Ioi (fun y : ℝ ↦ ‖(y : ℂ) ^ (s - 1) • g y‖) 0 hb
  rw [mul_zero] at key
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖((b * t : ℝ) : ℂ) ^ (s - 1) • g (b * t)‖ =
      b ^ (s.re - 1) * ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ := by
    intro t ht
    rw [norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hb ht),
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Real.mul_rpow hb.le (le_of_lt ht)]
    simp only [Complex.sub_re, Complex.one_re]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, smul_eq_mul] at key
  have hb1 : b ^ (s.re - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hpow : b ^ (-s.re) * b ^ (s.re - 1) = b⁻¹ := by
    rw [← Real.rpow_add hb, show -s.re + (s.re - 1) = -1 by ring, Real.rpow_neg_one]
  have hIb : ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ =
      (b ^ (s.re - 1))⁻¹ * (b⁻¹ * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g t‖) := by
    rw [← key]; field_simp
  rw [hIb, ← hpow]; field_simp

lemma hasMellin_tsum_unit {a : ℕ → ℂ} (ha0 : a 0 = 0) {W : ℝ → ℂ} {s M : ℂ}
    (hW : HasMellin W s M) (hs : LSeriesSummable a s) :
    HasMellin (fun x : ℝ ↦ ∑' n : ℕ, a n * W ((n : ℝ) * x)) s (M * LSeries a s) := by
  let F : ℕ → ℝ → ℂ := fun n t ↦ (t : ℂ) ^ (s - 1) * (a n * W ((n : ℝ) * t))
  have hterm : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [F, ha0, zero_mul, mul_zero]; exact integrable_zero _ _ _
    · have hb : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 : MellinConvergent (fun t ↦ W ((n : ℝ) * t)) s :=
        (MellinConvergent.comp_mul_left hb).2 hW.1
      have h2 := h1.const_smul (a n)
      simpa only [F, MellinConvergent, smul_eq_mul, IntegrableOn] using h2
  have hnorm : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ =
      (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • W t‖) * ‖LSeries.term a s n‖ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, ha0]
    · have hb : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn0 : n ≠ 0 := hn.ne'
      have h := integral_norm_comp_mul_left W s hb
      have hpt : ∀ t, ‖F n t‖ = ‖a n‖ * ‖(t : ℂ) ^ (s - 1) • W ((n : ℝ) * t)‖ := fun t ↦ by
        simp only [F, norm_mul, norm_smul]; ring
      simp_rw [hpt]
      rw [integral_const_mul, h, LSeries.norm_term_eq, if_neg hn0, Real.rpow_neg (Nat.cast_nonneg n)]
      field_simp
  have hsumI : Summable fun n ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hnorm]; exact hs.norm.mul_left _
  have hintegrand : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W ((n : ℝ) * t)) =
      fun t ↦ ∑' n, F n t := funext fun t ↦ by rw [smul_eq_mul, ← tsum_mul_left]
  refine ⟨?_, ?_⟩
  · change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W ((n : ℝ) * t)) (Ioi 0)
    rw [hintegrand]; exact integrable_tsum_of_summable_integral_norm hterm hsumI
  · change ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W ((n : ℝ) * t) = _
    rw [hintegrand, ← integral_tsum_of_summable_integral_norm hterm hsumI, LSeries, ← tsum_mul_left]
    congr 1; funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, ha0]
    · have hb : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn0 : n ≠ 0 := hn.ne'
      have hm := mellin_comp_mul_left W s hb
      have hval : ∫ t in Ioi (0 : ℝ), F n t = a n * mellin (fun t ↦ W ((n : ℝ) * t)) s := by
        rw [mellin, ← integral_const_mul]
        congr 1; funext t; simp only [F, smul_eq_mul]; ring
      rw [hval, hm, hW.2, LSeries.term_of_ne_zero hn0, smul_eq_mul,
        Complex.ofReal_natCast, Complex.cpow_neg (n : ℂ)]
      ring

lemma lSeriesSummable_and_bound_of_three_le_re {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) {s : ℂ} (hs : 3 ≤ s.re) :
    LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) s ∧
      ‖LSeries (fun n : ℕ ↦ (W.LFunction n : ℂ)) s‖ ≤
        ∑' n : ℕ, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 := by
  have h3 := lFunction_summable_three K W
  have hdom : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ ↦ (W.LFunction n : ℂ)) s n‖ ≤
      ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, if_neg hn.ne']
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpow : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hn1 hs
      rw [Real.rpow_ofNat] at hpow
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hpow
  have hLS : LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) s :=
    summable_norm_iff.mp (h3.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom)
  refine ⟨hLS, ?_⟩
  calc
    ‖LSeries (fun n : ℕ ↦ (W.LFunction n : ℂ)) s‖
        = ‖∑' n : ℕ, LSeries.term (fun n : ℕ ↦ (W.LFunction n : ℂ)) s n‖ := rfl
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ ↦ (W.LFunction n : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hLS.norm
    _ ≤ ∑' n : ℕ, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 := hLS.norm.tsum_le_tsum hdom h3

lemma theta_stretched_atTop {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (ha : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ 3) {m : ℕ} (hm : 1 ≤ m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 1 ≤ x →
      ‖∑' n : ℕ, a n * ((∫ u : Fin m → ℝ,
        Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)‖ ≤
        A * Real.exp (-((((m + 1 : ℕ) : ℝ) / 4) * x ^ (1 / ((m + 1 : ℕ) : ℝ)))) := by
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  let G : ℝ := (∫ y : ℝ, Real.exp (-(1 / (8 * (m : ℝ) ^ 3)) * y ^ 2)) ^ m
  have hG : 0 ≤ G := pow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) m
  let B : ℝ := (((3 * (m + 1) : ℕ) : ℝ) / (d / 4)) ^ (3 * (m + 1))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let v : ℕ → ℝ := fun n ↦ ‖a n‖ / (n : ℝ) ^ 3
  have hv : ∀ n, 0 ≤ v n := fun n ↦ by dsimp [v]; positivity
  refine ⟨(∑' n, v n) * (G * B), mul_nonneg (tsum_nonneg hv) (mul_nonneg hG hB), ?_⟩
  intro x hx
  let ex : ℝ := Real.exp (-((d / 4) * x ^ (1 / d)))
  have hex : 0 ≤ ex := (Real.exp_pos _).le
  let term : ℕ → ℂ := fun n ↦ a n * ((∫ u : Fin m → ℝ,
    Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)
  have hmaj : ∀ n : ℕ, ‖term n‖ ≤ v n * (G * B * ex) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [term, v, ha0]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnx1 : 1 ≤ (n : ℝ) * x := one_le_mul_of_one_le_of_one_le hn1 hx
      have hW := kernel_bound_multidim hm hnx1
      let un : ℝ := (n : ℝ) ^ (1 / d)
      let vx : ℝ := x ^ (1 / d)
      have hun1 : 1 ≤ un := Real.one_le_rpow hn1 (by positivity)
      have hvx1 : 1 ≤ vx := Real.one_le_rpow hx (by positivity)
      have huv_mul : ((n : ℝ) * x) ^ (1 / d) = un * vx :=
        Real.mul_rpow (Nat.cast_nonneg n) (by linarith)
      have huv_ineq : (d / 4) * un + (d / 4) * vx ≤ (d / 2) * (un * vx) := by
        have : un + vx ≤ 2 * (un * vx) := by nlinarith
        nlinarith
      have hexp_split : Real.exp (-(d / 2) * ((n : ℝ) * x) ^ (1 / d)) ≤
          Real.exp (-((d / 4) * un)) * ex := by
        dsimp [ex]
        rw [← Real.exp_add, huv_mul]
        apply Real.exp_le_exp.mpr
        linarith
      have hun_pow : un ^ (3 * (m + 1)) = (n : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast un (3 * (m + 1)), ← Real.rpow_mul (Nat.cast_nonneg n)]
        have hexp : (1 / d) * ((3 * (m + 1) : ℕ) : ℝ) = 3 := by
          dsimp [d]; push_cast; field_simp [hd.ne']
        rw [hexp, Real.rpow_ofNat]
      have hpoly_exp : (n : ℝ) ^ 3 * Real.exp (-((d / 4) * un)) ≤ B := by
        rw [← hun_pow]
        exact pow_mul_exp_neg_le (3 * (m + 1)) (by positivity) (by positivity)
      have hn3_pos : 0 < (n : ℝ) ^ 3 := by positivity
      have ha_split : ‖a n‖ = v n * (n : ℝ) ^ 3 := by
        dsimp [v]; field_simp [hn3_pos.ne']
      dsimp [term]
      rw [norm_mul, Complex.norm_real, ha_split]
      calc
        v n * (n : ℝ) ^ 3 * ‖∫ u : Fin m → ℝ,
            Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))‖
            ≤ v n * (n : ℝ) ^ 3 * (G * Real.exp (-(d / 2) * ((n : ℝ) * x) ^ (1 / d))) :=
              mul_le_mul_of_nonneg_left hW (by positivity)
        _ ≤ v n * (n : ℝ) ^ 3 * (G * (Real.exp (-((d / 4) * un)) * ex)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split hG) (by positivity)
        _ = v n * G * ((n : ℝ) ^ 3 * Real.exp (-((d / 4) * un))) * ex := by ring
        _ ≤ v n * G * B * ex :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpoly_exp (mul_nonneg (hv n) hG)) hex
        _ = v n * (G * B * ex) := by ring
  have hsum_maj : Summable fun n ↦ v n * (G * B * ex) := ha.mul_right _
  have hsum_norm : Summable fun n ↦ ‖term n‖ :=
    hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj
  calc
    ‖∑' n, term n‖ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n, v n * (G * B * ex) := hsum_norm.tsum_le_tsum hmaj hsum_maj
    _ = (∑' n, v n) * (G * B) * ex := by rw [tsum_mul_right]; ring

lemma theta_continuousAt {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (ha : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ 3) {m : ℕ} (hm : 1 ≤ m)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt (fun x : ℝ ↦ ∑' n : ℕ, a n * ((∫ u : Fin m → ℝ,
      Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)) x₀ := by
  let δ : ℝ := min 1 (x₀ / 2)
  have hδ0 : 0 < δ := lt_min zero_lt_one (half_pos hx₀)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  let c_g : ℝ := δ / (8 * (m : ℝ) ^ 3)
  have hcg : 0 < c_g := by dsimp [c_g]; positivity
  let Gδ : ℝ := (∫ y : ℝ, Real.exp (-c_g * y ^ 2)) ^ m
  have hGδ : 0 ≤ Gδ := pow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) m
  let bδ : ℝ := (d / 2) * δ ^ (1 / d)
  have hbδ : 0 < bδ := by dsimp [bδ]; positivity
  let Bδ : ℝ := (((3 * (m + 1) : ℕ) : ℝ) / bδ) ^ (3 * (m + 1))
  let ub : ℕ → ℝ := fun n ↦ (‖a n‖ / (n : ℝ) ^ 3) * (Gδ * Bδ)
  have hub_sum : Summable ub := ha.mul_right (Gδ * Bδ)
  let F : ℕ → ℝ → ℂ := fun n x ↦ a n * ((∫ u : Fin m → ℝ,
    Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)
  have hcont_on : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, F n x) (Ioi δ) := by
    refine continuousOn_tsum (u := ub) ?_ hub_sum ?_
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hzero : F 0 = fun _ ↦ 0 := by ext x; simp [F, ha0]
        rw [hzero]; exact continuousOn_const
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hW_cont := kernel_continuousOn hm
        have hmul_maps : MapsTo (fun x : ℝ ↦ (n : ℝ) * x) (Ioi δ) (Ioi 0) := by
          intro x hx; rw [Set.mem_Ioi] at hx ⊢
          exact mul_pos hn_pos (hδ0.trans hx)
        have hcomp : ContinuousOn (fun x : ℝ ↦ ∫ u : Fin m → ℝ,
            Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) (Ioi δ) :=
          hW_cont.comp (Continuous.continuousOn (by fun_prop)) hmul_maps
        exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcomp)
    · intro n x hx
      rw [Set.mem_Ioi] at hx
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [F, ub, ha0]
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hx_pos : 0 < x := hδ0.trans hx
        have hnx_pos : 0 < (n : ℝ) * x := mul_pos (by linarith) hx_pos
        have hnx_ge_δ : δ ≤ (n : ℝ) * x := by
          calc δ = 1 * δ := (one_mul δ).symm
            _ ≤ (n : ℝ) * x := mul_le_mul hn1 hx.le hδ0.le (by linarith)
        let f_int : (Fin m → ℝ) → ℝ :=
          fun u ↦ Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
        let g1 : ℝ → ℝ := fun y ↦ Real.exp (-c_g * y ^ 2)
        let g : (Fin m → ℝ) → ℝ := fun u ↦ ∏ j : Fin m, g1 (u j)
        have hg : Integrable g :=
          Integrable.fintype_prod (f := fun _ y ↦ g1 y) (fun _ ↦ integrable_exp_neg_mul_sq hcg)
        let E_n : ℝ := Real.exp (-(bδ * (n : ℝ) ^ (1 / d)))
        have hmaj_u : ∀ u : Fin m → ℝ, f_int u ≤ E_n * g u := by
          intro u
          have ham := amgm_exp_lower m hnx_pos u
          have hnx_rpow : δ ^ (1 / d) * (n : ℝ) ^ (1 / d) ≤ ((n : ℝ) * x) ^ (1 / d) := by
            rw [Real.mul_rpow (by linarith) hx_pos.le, mul_comm]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hδ0.le hx.le (by positivity)) (by positivity)
          have hhalf1 : bδ * (n : ℝ) ^ (1 / d) ≤
              (1 / 2) * ((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)) := by
            have hd_mul : d * (δ ^ (1 / d) * (n : ℝ) ^ (1 / d)) ≤
                d * ((n : ℝ) * x) ^ (1 / d) :=
              mul_le_mul_of_nonneg_left hnx_rpow hd.le
            dsimp [bδ, d] at hd_mul ⊢
            linarith
          have hphi_δ : δ * (Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)) ≤
              (n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
            have ha1 : δ * Real.exp (-(∑ i, u i)) ≤ (n : ℝ) * x * Real.exp (-(∑ i, u i)) :=
              mul_le_mul_of_nonneg_right hnx_ge_δ (Real.exp_pos _).le
            have hb1 : δ * ∑ i, Real.exp (u i) ≤ 1 * ∑ i, Real.exp (u i) :=
              mul_le_mul_of_nonneg_right hδ1 (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le)
            linarith
          have hsq := (mul_le_mul_of_nonneg_left (phi_one_sum_sq_le hm u) hδ0.le).trans hphi_δ
          have hg_eq : g u = Real.exp (-(∑ j : Fin m, c_g * (u j) ^ 2)) := by
            dsimp [g, g1]
            rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
            congr 1; apply Finset.sum_congr rfl; intro j _; ring
          have hsq' : ∑ j : Fin m, c_g * (u j) ^ 2 =
              (1 / 2) * (δ * ∑ j : Fin m, (u j) ^ 2 / (4 * (m : ℝ) ^ 3)) := by
            dsimp [c_g]; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          dsimp [f_int, E_n]
          rw [hg_eq, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [hsq']
          linarith
        have hgp : Integrable (fun u ↦ E_n * g u) := hg.const_mul E_n
        have hfn : ∀ u, 0 ≤ f_int u := fun _ ↦ (Real.exp_pos _).le
        have hf_int : Integrable f_int := hgp.mono' (by dsimp [f_int]; fun_prop)
          (Eventually.of_forall fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hfn u)]; exact hmaj_u u)
        have hprod_int : ∫ u : Fin m → ℝ, g u = Gδ := by
          simpa [g, Gδ, g1, Fintype.card_fin] using
            integral_fintype_prod_volume_eq_pow (ι := Fin m) g1
        have hW_le : ‖∫ u, f_int u‖ ≤ Gδ * E_n := by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hfn), mul_comm, ← hprod_int,
            ← integral_const_mul]
          exact integral_mono hf_int hgp hmaj_u
        have hun_pow : ((n : ℝ) ^ (1 / d)) ^ (3 * (m + 1)) = (n : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast _ (3 * (m + 1)), ← Real.rpow_mul (Nat.cast_nonneg n)]
          have hexp : (1 / d) * ((3 * (m + 1) : ℕ) : ℝ) = 3 := by
            dsimp [d]; push_cast; field_simp [hd.ne']
          rw [hexp, Real.rpow_ofNat]
        have hpoly_exp : (n : ℝ) ^ 3 * E_n ≤ Bδ := by
          dsimp [E_n, Bδ]
          rw [← hun_pow]
          exact pow_mul_exp_neg_le (3 * (m + 1)) (by positivity) hbδ
        have hn3_pos : 0 < (n : ℝ) ^ 3 := by positivity
        have ha_split : ‖a n‖ = (‖a n‖ / (n : ℝ) ^ 3) * (n : ℝ) ^ 3 := by
          field_simp [hn3_pos.ne']
        dsimp [F, ub]
        rw [norm_mul, Complex.norm_real]
        calc
          ‖a n‖ * ‖∫ u, f_int u‖
              ≤ ((‖a n‖ / (n : ℝ) ^ 3) * (n : ℝ) ^ 3) * (Gδ * E_n) := by
                rw [← ha_split]
                exact mul_le_mul_of_nonneg_left hW_le (norm_nonneg _)
          _ = (‖a n‖ / (n : ℝ) ^ 3) * Gδ * ((n : ℝ) ^ 3 * E_n) := by ring
          _ ≤ (‖a n‖ / (n : ℝ) ^ 3) * Gδ * Bδ :=
                mul_le_mul_of_nonneg_left hpoly_exp (by positivity)
          _ = (‖a n‖ / (n : ℝ) ^ 3) * (Gδ * Bδ) := by ring
  exact hcont_on.continuousAt (Ioi_mem_nhds ((min_le_right 1 (x₀ / 2)).trans_lt (half_lt_self hx₀)))

lemma pow_mul_exp_neg_le_aux (k : ℕ) {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) :
    z ^ k * Real.exp (-(b * z)) ≤ ((k : ℝ) / b) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.exp_le_one_iff, mul_nonneg hb.le hz]
  · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hy : 0 ≤ b * z / (k : ℝ) := by positivity
    have hle : b * z / (k : ℝ) ≤ Real.exp (b * z / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (b * z / (k : ℝ))]
    have hp : (b / (k : ℝ)) ^ k * z ^ k ≤ Real.exp (b * z) := by
      calc
        (b / (k : ℝ)) ^ k * z ^ k = (b * z / (k : ℝ)) ^ k := by rw [← mul_pow]; ring_nf
        _ ≤ Real.exp (b * z / (k : ℝ)) ^ k := pow_le_pow_left₀ hy hle k
        _ = Real.exp (b * z) := by
          rw [← Real.exp_nat_mul]
          congr 1; field_simp [hkR.ne']
    have hc : ((k : ℝ) / b) ^ k * (b / (k : ℝ)) ^ k = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hb.ne', div_self hkR.ne', one_pow]
    apply le_of_mul_le_mul_right _ (show 0 < (b / (k : ℝ)) ^ k by positivity)
    rw [hc]
    calc
      z ^ k * Real.exp (-(b * z)) * (b / (k : ℝ)) ^ k
          = ((b / (k : ℝ)) ^ k * z ^ k) * Real.exp (-(b * z)) := by ring
      _ ≤ Real.exp (b * z) * Real.exp (-(b * z)) :=
          mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma kernel_degree_one {d : ℕ} (hd : d = 1) (t : ℝ) :
    (∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) = Real.exp (-t) := by
  subst hd
  change (∫ u : Fin 0 → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) = Real.exp (-t)
  have hm : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 :=
    Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))
  simp [Measure.real, hm]

lemma kernel_degree_two {d : ℕ} (hd : d = 2) (t : ℝ) :
    (∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) =
    ∫ u : ℝ, Real.exp (-(t * Real.exp (-u) + Real.exp u)) := by
  subst hd
  change (∫ u : Fin 1 → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) =
    ∫ u : ℝ, Real.exp (-(t * Real.exp (-u) + Real.exp u))
  have hcongr : (fun u : Fin 1 → ℝ ↦
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) =
      (fun y : ℝ ↦ Real.exp (-(t * Real.exp (-y) + Real.exp y))) ∘
        MeasurableEquiv.funUnique (Fin 1) ℝ := by
    funext u
    simp
  rw [hcongr]
  exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (fun y : ℝ ↦ Real.exp (-(t * Real.exp (-y) + Real.exp y)))

lemma theta_deg1_continuousOn {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (ha : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ 3) :
    ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-((n : ℝ) * x)) : ℂ)) (Ioi 0) := by
  intro x₀ hx₀
  rw [Set.mem_Ioi] at hx₀
  refine ContinuousAt.continuousWithinAt ?_
  let δ : ℝ := x₀ / 2
  have hδ : 0 < δ := half_pos hx₀
  let B : ℝ := ((3 : ℝ) / δ) ^ 3
  let ub : ℕ → ℝ := fun n ↦ (‖a n‖ / (n : ℝ) ^ 3) * B
  have hub : Summable ub := ha.mul_right B
  let F : ℕ → ℝ → ℂ := fun n x ↦ a n * (Real.exp (-((n : ℝ) * x)) : ℂ)
  have hcont_on : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, F n x) (Ioi δ) := by
    refine continuousOn_tsum (u := ub) ?_ hub ?_
    · intro n
      exact Continuous.continuousOn (by dsimp [F]; fun_prop)
    · intro n x hx
      rw [Set.mem_Ioi] at hx
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [F, ub, ha0]
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hn3_pos : 0 < (n : ℝ) ^ 3 := by positivity
        have hexp_le : Real.exp (-((n : ℝ) * x)) ≤ Real.exp (-(δ * (n : ℝ))) := by
          apply Real.exp_le_exp.mpr
          nlinarith
        have hpoly : (n : ℝ) ^ 3 * Real.exp (-(δ * (n : ℝ))) ≤ B :=
          pow_mul_exp_neg_le_aux 3 (Nat.cast_nonneg n) hδ
        have hsplit : ‖a n‖ = (‖a n‖ / (n : ℝ) ^ 3) * (n : ℝ) ^ 3 := by
          field_simp [hn3_pos.ne']
        dsimp [F, ub]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        calc
          ‖a n‖ * Real.exp (-((n : ℝ) * x))
              = (‖a n‖ / (n : ℝ) ^ 3) * (n : ℝ) ^ 3 * Real.exp (-((n : ℝ) * x)) :=
                congrArg (· * Real.exp (-((n : ℝ) * x))) hsplit
          _ ≤ (‖a n‖ / (n : ℝ) ^ 3) * (n : ℝ) ^ 3 * Real.exp (-(δ * (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = (‖a n‖ / (n : ℝ) ^ 3) * ((n : ℝ) ^ 3 * Real.exp (-(δ * (n : ℝ)))) := by ring
          _ ≤ (‖a n‖ / (n : ℝ) ^ 3) * B :=
                mul_le_mul_of_nonneg_left hpoly (by positivity)
  exact hcont_on.continuousAt (Ioi_mem_nhds (half_lt_self hx₀))

lemma theta_deg1_isBigO_atTop {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (ha : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ 3) (r : ℝ) :
    (fun x : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-((n : ℝ) * x)) : ℂ))
      =O[atTop] (fun x : ℝ ↦ x ^ (-r)) := by
  let B : ℝ := ((3 : ℝ) / (1 / 2 : ℝ)) ^ 3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let v : ℕ → ℝ := fun n ↦ ‖a n‖ / (n : ℝ) ^ 3
  have hv : ∀ n, 0 ≤ v n := fun n ↦ by dsimp [v]; positivity
  have hexp_O : (fun x : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-((n : ℝ) * x)) : ℂ))
      =O[atTop] (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x)) := by
    refine IsBigO.of_bound ((∑' n, v n) * B) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    let ex : ℝ := Real.exp (-(1 / 2 : ℝ) * x)
    have hex : 0 ≤ ex := (Real.exp_pos _).le
    let term : ℕ → ℂ := fun n ↦ a n * (Real.exp (-((n : ℝ) * x)) : ℂ)
    have hmaj : ∀ n : ℕ, ‖term n‖ ≤ v n * (B * ex) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [term, v, ha0]
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hn3_pos : 0 < (n : ℝ) ^ 3 := by positivity
        have hsplit_exp : Real.exp (-((n : ℝ) * x)) ≤
            Real.exp (-((1 / 2 : ℝ) * (n : ℝ))) * ex := by
          dsimp [ex]
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        have hpoly : (n : ℝ) ^ 3 * Real.exp (-((1 / 2 : ℝ) * (n : ℝ))) ≤ B :=
          pow_mul_exp_neg_le_aux 3 (Nat.cast_nonneg n) (by norm_num)
        have ha_eq : ‖a n‖ = v n * (n : ℝ) ^ 3 := by dsimp [v]; field_simp [hn3_pos.ne']
        dsimp [term]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ha_eq]
        calc
          v n * (n : ℝ) ^ 3 * Real.exp (-((n : ℝ) * x))
              ≤ v n * (n : ℝ) ^ 3 * (Real.exp (-((1 / 2 : ℝ) * (n : ℝ))) * ex) :=
                mul_le_mul_of_nonneg_left hsplit_exp (by positivity)
          _ = v n * ((n : ℝ) ^ 3 * Real.exp (-((1 / 2 : ℝ) * (n : ℝ)))) * ex := by ring
          _ ≤ v n * B * ex :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (hv n)) hex
          _ = v n * (B * ex) := by ring
    have hsum_maj : Summable fun n ↦ v n * (B * ex) := ha.mul_right _
    have hsum_norm : Summable fun n ↦ ‖term n‖ :=
      hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      ‖∑' n, term n‖ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n, v n * (B * ex) := hsum_norm.tsum_le_tsum hmaj hsum_maj
      _ = ((∑' n, v n) * B) * ex := by rw [tsum_mul_right]; ring
  exact hexp_O.trans (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) (-r)).isBigO

lemma stretched_exp_isBigO_rpow_atTop {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (r : ℝ) :
    (fun x : ℝ ↦ Real.exp (-(c * x ^ α))) =O[atTop] (fun x : ℝ ↦ x ^ (-r)) := by
  have hT : Tendsto (fun x : ℝ ↦ x ^ α) atTop atTop := tendsto_rpow_atTop hα
  have h1 : (fun y : ℝ ↦ Real.exp (-c * y)) =O[atTop] (fun y : ℝ ↦ y ^ (-r / α)) :=
    (isLittleO_exp_neg_mul_rpow_atTop hc (-r / α)).isBigO
  refine (h1.comp_tendsto hT).congr' ?_ ?_
  · filter_upwards with x
    dsimp only [Function.comp_apply]
    congr 1; ring
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul hx.le]
    congr 1
    field_simp [hα.ne']

lemma equationFiber_natCard_le_two_aux {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) (x : F) :
    Nat.card {y : F // W.Equation x y} ≤ 2 := by
  let p : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : p.natDegree = 2 := by dsimp [p]; compute_degree <;> norm_num
  have hp0 : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; omega
  rw [show Nat.card {y : F // W.Equation x y} = Set.ncard {y : F | W.Equation x y} from rfl]
  have hset : {y : F | W.Equation x y} = p.rootSet F := by
    ext y
    rw [Polynomial.mem_rootSet_of_ne hp0, aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self,
      Polynomial.map_id, Set.mem_setOf_eq, WeierstrassCurve.Affine.equation_iff]
    dsimp [p]
    simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    constructor <;> intro h <;> linear_combination h
  rw [hset]
  exact (Polynomial.ncard_rootSet_le p F).trans hdeg.le

lemma natCard_point_bounds_aux {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  letI : Fintype F := Fintype.ofFinite F
  let encode : W.Point → Option {xy : F × F // W.Equation xy.1 xy.2}
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hinj : Function.Injective encode := by
    intro P Q h; cases P <;> cases Q <;> simp_all [encode]
  letI : Finite W.Point := Finite.of_injective encode hinj
  let eqv : {xy : F × F // W.Equation xy.1 xy.2} ≃ Σ x : F, {y : F // W.Equation x y} :=
    { toFun := fun xy ↦ ⟨xy.1.1, xy.1.2, xy.2⟩
      invFun := fun xy ↦ ⟨(xy.1, xy.2.1), xy.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨@Nat.card_pos W.Point ⟨.zero⟩ _, ?_⟩
  calc
    Nat.card W.Point ≤ Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := Finite.card_option
    _ = (∑ x : F, Nat.card {y : F // W.Equation x y}) + 1 := by
      rw [Nat.card_congr eqv, Nat.card_sigma]
    _ ≤ (∑ _x : F, 2) + 1 := by gcongr with x; exact equationFiber_natCard_le_two_aux W x
    _ = 2 * Nat.card F + 1 := by simp [Nat.card_eq_fintype_card, mul_comm]

lemma powerSeries_inv_recurrence {a b : ℤ} (F : PowerSeries ℤ)
    (hF : F * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1) :
    F.coeff 0 = 1 ∧ F.coeff 1 = a ∧
      ∀ n : ℕ, F.coeff (n + 2) = a * F.coeff (n + 1) - b * F.coeff n := by
  have hpoly : ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]
  rw [hpoly] at hF
  have h0 : F.coeff 0 = 1 := by
    have hc := congrArg (PowerSeries.coeff 0) hF
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [mul_add, mul_sub, mul_one, map_add, map_sub, map_mul] using hc
  have hmul1 : ∀ k : ℕ, (F * (PowerSeries.C a * PowerSeries.X)).coeff (k + 1) = a * F.coeff k := by
    intro k
    have : F * (PowerSeries.C a * PowerSeries.X) = (PowerSeries.C a * F) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  have hmul2_one : (F * (PowerSeries.C b * PowerSeries.X ^ 2)).coeff 1 = 0 := by
    have : F * (PowerSeries.C b * PowerSeries.X ^ 2) =
        ((PowerSeries.C b * F) * PowerSeries.X) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have hmul2 : ∀ k : ℕ, (F * (PowerSeries.C b * PowerSeries.X ^ 2)).coeff (k + 2) = b * F.coeff k := by
    intro k
    have : F * (PowerSeries.C b * PowerSeries.X ^ 2) =
        ((PowerSeries.C b * F) * PowerSeries.X) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  have h1 : F.coeff 1 = a := by
    have hc := congrArg (PowerSeries.coeff 1) hF
    rw [mul_add, mul_sub, mul_one, map_add, map_sub, hmul1 0, hmul2_one, add_zero, h0, mul_one,
      PowerSeries.coeff_one, if_neg one_ne_zero] at hc
    exact sub_eq_zero.mp hc
  refine ⟨h0, h1, fun n ↦ ?_⟩
  have hn := congrArg (PowerSeries.coeff (n + 2)) hF
  rw [mul_add, mul_sub, mul_one, map_add, map_sub, hmul1 (n + 1), hmul2 n,
    PowerSeries.coeff_one, if_neg (by omega)] at hn
  linarith

lemma powerSeries_inv_eleven_eighths {a b q : ℤ} (hq : 2 ≤ q) (ha : |a| ≤ q) (hb : |b| ≤ q)
    (F : PowerSeries ℤ)
    (hF : F * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1) :
    ∀ m : ℕ, |((F.coeff m : ℤ) : ℝ)| ≤ ((11 / 8 : ℝ) * (q : ℝ)) ^ m := by
  obtain ⟨h0, h1, hrec⟩ := powerSeries_inv_recurrence F hF
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have haR : |(a : ℝ)| ≤ (q : ℝ) := by exact_mod_cast ha
  have hbR : |(b : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hb
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | n
    · rw [h0]; simp
    · rw [h1, pow_one]; linarith
    · have hrecR : ((F.coeff (n + 2) : ℤ) : ℝ) =
          (a : ℝ) * ((F.coeff (n + 1) : ℤ) : ℝ) - (b : ℝ) * ((F.coeff n : ℤ) : ℝ) := by
        exact_mod_cast hrec n
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hpow0 : 0 ≤ ((11 / 8 : ℝ) * (q : ℝ)) ^ n := pow_nonneg (by positivity) n
      rw [hrecR]
      calc
        |(a : ℝ) * ((F.coeff (n + 1) : ℤ) : ℝ) - (b : ℝ) * ((F.coeff n : ℤ) : ℝ)|
            ≤ |(a : ℝ) * ((F.coeff (n + 1) : ℤ) : ℝ)| + |(b : ℝ) * ((F.coeff n : ℤ) : ℝ)| :=
              abs_sub _ _
        _ = |(a : ℝ)| * |((F.coeff (n + 1) : ℤ) : ℝ)| + |(b : ℝ)| * |((F.coeff n : ℤ) : ℝ)| := by
              rw [abs_mul, abs_mul]
        _ ≤ (q : ℝ) * ((11 / 8 : ℝ) * (q : ℝ)) ^ (n + 1) +
              (q : ℝ) * ((11 / 8 : ℝ) * (q : ℝ)) ^ n :=
              add_le_add (mul_le_mul haR ih1 (abs_nonneg _) (by linarith))
                (mul_le_mul hbR ih0 (abs_nonneg _) (by linarith))
        _ = ((11 / 8 : ℝ) * (q : ℝ) ^ 2 + (q : ℝ)) * ((11 / 8 : ℝ) * (q : ℝ)) ^ n := by
              rw [pow_succ]; ring
        _ ≤ (((11 / 8 : ℝ) * (q : ℝ)) ^ 2) * ((11 / 8 : ℝ) * (q : ℝ)) ^ n := by
              apply mul_le_mul_of_nonneg_right _ hpow0
              have hq_sq : (q : ℝ) ≤ (1 / 2 : ℝ) * (q : ℝ) ^ 2 := by nlinarith
              nlinarith
        _ = ((11 / 8 : ℝ) * (q : ℝ)) ^ (n + 2) := by rw [pow_add]; ring

lemma powerSeries_inv_hasse {a q : ℤ} (hq : 2 ≤ q) (ha : a ^ 2 ≤ 4 * q)
    (F : PowerSeries ℤ)
    (hF : F * ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1) :
    ∀ m : ℕ, |((F.coeff m : ℤ) : ℝ)| ≤ ((m + 1 : ℕ) : ℝ) * (Real.sqrt (q : ℝ)) ^ m := by
  obtain ⟨h0, h1, hrec⟩ := powerSeries_inv_recurrence F hF
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ q by omega)
  have hdisc : 0 ≤ 4 * (q : ℝ) - (a : ℝ) ^ 2 := by
    have : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast ha
    linarith
  let d_im : ℝ := Real.sqrt (4 * (q : ℝ) - (a : ℝ) ^ 2)
  let α : ℂ := (((a : ℝ) / 2 : ℝ) : ℂ) + ((d_im / 2 : ℝ) : ℂ) * I
  let β : ℂ := (((a : ℝ) / 2 : ℝ) : ℂ) + ((-(d_im / 2) : ℝ) : ℂ) * I
  have hsum_ab : α + β = (a : ℂ) := by
    dsimp [α, β]; push_cast; ring
  have hprod_ab : α * β = (q : ℂ) := by
    dsimp [α, β]
    have hsq : (d_im : ℂ) ^ 2 = ((4 * (q : ℝ) - (a : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hdisc]
    calc
      ((((a : ℝ) / 2 : ℝ) : ℂ) + ((d_im / 2 : ℝ) : ℂ) * I) *
          ((((a : ℝ) / 2 : ℝ) : ℂ) + ((-(d_im / 2) : ℝ) : ℂ) * I)
          = ((a : ℂ) ^ 2 - (d_im : ℂ) ^ 2 * I ^ 2) / 4 := by push_cast; ring
      _ = (q : ℂ) := by rw [I_sq, hsq]; push_cast; ring
  have hnorm_α : ‖α‖ = Real.sqrt (q : ℝ) := by
    dsimp [α]
    rw [Complex.norm_add_mul_I]
    congr 1
    have hsq : d_im ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt hdisc
    linarith [show ((a : ℝ) / 2) ^ 2 + (d_im / 2) ^ 2 = ((a : ℝ) ^ 2 + d_im ^ 2) / 4 by ring]
  have hnorm_β : ‖β‖ = Real.sqrt (q : ℝ) := by
    dsimp [β]
    rw [Complex.norm_add_mul_I]
    congr 1
    have hsq : d_im ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt hdisc
    linarith [show ((a : ℝ) / 2) ^ 2 + (-(d_im / 2)) ^ 2 = ((a : ℝ) ^ 2 + d_im ^ 2) / 4 by ring]
  let s_seq : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j)
  have hseq_eq : ∀ m : ℕ, ((F.coeff m : ℤ) : ℂ) = s_seq m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | n
      · simp [s_seq, h0]
      · simp [s_seq, Finset.sum_range_succ, h1, ← hsum_ab, add_comm]
      · have hrecC : ((F.coeff (n + 2) : ℤ) : ℂ) =
            (a : ℂ) * ((F.coeff (n + 1) : ℤ) : ℂ) - (q : ℂ) * ((F.coeff n : ℤ) : ℂ) := by
          exact_mod_cast hrec n
        rw [hrecC, ih (n + 1) (by omega), ih n (by omega), ← hsum_ab, ← hprod_ab]
        have hs1 : s_seq (n + 2) = α * s_seq (n + 1) + β ^ (n + 2) := by
          dsimp [s_seq]
          rw [Finset.sum_range_succ' _ (n + 2), Finset.mul_sum]
          simp only [pow_zero, one_mul, Nat.sub_zero]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ', Nat.succ_sub_succ_eq_sub, mul_assoc]
        have hs2 : β * s_seq (n + 1) = (α * β) * s_seq n + β ^ (n + 2) := by
          dsimp [s_seq]
          rw [Finset.sum_range_succ' _ (n + 1), mul_add, Finset.mul_sum, Finset.mul_sum]
          simp only [pow_zero, one_mul, Nat.sub_zero, ← pow_succ']
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ', Nat.succ_sub_succ_eq_sub]
          ring
        linear_combination -hs1 + hs2
  intro m
  have hnorm_eq : |((F.coeff m : ℤ) : ℝ)| = ‖((F.coeff m : ℤ) : ℂ)‖ :=
    (Complex.norm_intCast _).symm
  rw [hnorm_eq, hseq_eq m]
  calc
    ‖s_seq m‖ ≤ ∑ j ∈ Finset.range (m + 1), ‖α ^ j * β ^ (m - j)‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (m + 1), (Real.sqrt (q : ℝ)) ^ m := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hle : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow, hnorm_α, hnorm_β, ← pow_add, Nat.add_sub_of_le hle]
    _ = ((m + 1 : ℕ) : ℝ) * (Real.sqrt (q : ℝ)) ^ m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma comap_maximalIdeal_adicCompletionIntegers_aux {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap (𝓞 K) K x : K) : v.adicCompletion K) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

lemma adicCompletionIntegers_residueField_equiv_aux {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty ((𝓞 K ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) := by
  refine ⟨RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
    (le_of_eq (comap_maximalIdeal_adicCompletionIntegers_aux v).symm)) ⟨?_, ?_⟩⟩
  · exact Ideal.quotientMap_injective' (le_of_eq (comap_maximalIdeal_adicCompletionIntegers_aux v))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hball : {z : v.adicCompletion K | Valued.v (z - (x : v.adicCompletion K)) < 1} ∈
        nhds (x : v.adicCompletion K) := by
      rw [Valued.mem_nhds]; exact ⟨1, fun z hz ↦ by simpa using hz⟩
    obtain ⟨w, hwball, z, rfl⟩ :=
      mem_closure_iff_nhds.mp ((v.denseRange_algebraMap K) (x : v.adicCompletion K)) _ hball
    rw [Set.mem_setOf_eq] at hwball
    have hz1 : v.valuation K z ≤ 1 := by
      rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
        (v.valuedAdicCompletion_eq_valuation' z).symm]
      calc Valued.v (algebraMap K (v.adicCompletion K) z)
          = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
              + (x : v.adicCompletion K)) := by ring_nf
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ 1 := max_le hwball.le x.2
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine Ideal.Quotient.eq.mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      (WithZero (Multiplicative ℤ))))).mpr ?_
    have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
        algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), ← map_sub,
        show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap (𝓞 K) K a)) =
          v.valuation K (z - algebraMap (𝓞 K) K a) from v.valuedAdicCompletion_eq_valuation' _,
        Valuation.map_sub_swap]
      simpa using ha
    rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    calc Valued.v ((x : v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) a)
        = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
            + (algebraMap K (v.adicCompletion K) z - algebraMap (𝓞 K) (v.adicCompletion K) a)) := by
          ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

lemma local_card_eq_norm_aux {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm := by
  obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv_aux v
  exact Nat.card_congr e.symm.toEquiv

lemma prime_norm_rpow_summable (K : Type*) [Field K] [NumberField K] {t : ℝ} (ht : 1 < t) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ t)⁻¹) := by
  classical
  let A : ℕ → ℂ := fun n ↦ Nat.card {I : Ideal (𝓞 K) | I.absNorm = n}
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨x, hx, hxt⟩ :=
    (hn.and ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds)).exists
  have hxS : LSeriesSummable A x := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
  have htS : LSeriesSummable A (t : ℂ) := hxS.of_re_le_re (by simpa using hxt.le)
  have hnorm := summable_norm_iff.mpr htS
  let F : Ideal (𝓞 K) → ℝ := fun I ↦ ((I.absNorm : ℝ) ^ t)⁻¹
  have hId : Summable F := by
    apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I | I.absNorm = n})
      (fun I ↦ by dsimp [F]; positivity)
      (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
    have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) | I.absNorm = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    constructor
    · intro n
      letI : Fintype {I : Ideal (𝓞 K) | I.absNorm = n} := @Fintype.ofFinite _ (hfin n)
      exact (hasSum_fintype _).summable
    · apply hnorm.congr
      intro n
      letI : Fintype {I : Ideal (𝓞 K) | I.absNorm = n} := @Fintype.ofFinite _ (hfin n)
      change ‖LSeries.term A (t : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) | I.absNorm = n}), F i.val
      rw [LSeries.norm_term_eq]
      have he (i : {I : Ideal (𝓞 K) | I.absNorm = n}) : F i.val = ((n : ℝ) ^ t)⁻¹ :=
        congrArg (fun a : ℕ ↦ ((a : ℝ) ^ t)⁻¹) i.property
      simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Complex.ofReal_re]
      by_cases h : n = 0
      · simp [h, Real.zero_rpow (by linarith : t ≠ 0)]
      · simp [h, A, div_eq_mul_inv]
  exact hId.comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

lemma boundedSums_mul_rpow {σ B D : ℝ} (hσ : 0 ≤ σ) {f g : ArithmeticFunction ℤ}
    (hf : ∀ S : Finset ℕ, ∑ n ∈ S, |((f n : ℤ) : ℝ)| / (n : ℝ) ^ σ ≤ B)
    (hg : ∀ S : Finset ℕ, ∑ n ∈ S, |((g n : ℤ) : ℝ)| / (n : ℝ) ^ σ ≤ D) :
    ∀ S : Finset ℕ, ∑ n ∈ S, |(((f * g) n : ℤ) : ℝ)| / (n : ℝ) ^ σ ≤ B * D := by
  classical
  intro S
  let wf : ℕ → ℝ := fun n ↦ |((f n : ℤ) : ℝ)| / (n : ℝ) ^ σ
  let wg : ℕ → ℝ := fun n ↦ |((g n : ℤ) : ℝ)| / (n : ℝ) ^ σ
  let H : ℕ × ℕ → ℝ := fun p ↦ wf p.1 * wg p.2
  have hterm (n : ℕ) : |(((f * g) n : ℤ) : ℝ)| / (n : ℝ) ^ σ ≤ ∑ p ∈ n.divisorsAntidiagonal, H p := by
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc
      _ ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ) ^ σ :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro p hp
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [← he, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          Int.cast_mul, abs_mul]
        dsimp [H, wf, wg]
        ring
  let pairs := S.biUnion Nat.divisorsAntidiagonal
  have hdis : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦ h
      ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : pairs ⊆ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd) :=
    fun p hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ hterm n
    _ = ∑ p ∈ pairs, H p := (sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd), H p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by dsimp [H, wf, wg]; positivity
    _ = (∑ i ∈ pairs.image Prod.fst, wf i) * ∑ j ∈ pairs.image Prod.snd, wg j := by
      rw [sum_product, sum_mul_sum]
    _ ≤ B * D := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ by dsimp [wg]; positivity)
      (by simpa [Real.zero_rpow] using (sum_nonneg (s := (∅ : Finset ℕ)) fun n _ ↦
        show 0 ≤ wf n by dsimp [wf]; positivity).trans (hf ∅))

lemma linear_half_pow_le_three_quarters (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ 4 * (3 / 4 : ℝ) ^ k := by
  suffices h : ((k + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ k ≤ 4 by
    have hpos : 0 < (3 / 4 : ℝ) ^ k := by positivity
    have heq : (1 / 2 : ℝ) ^ k = (2 / 3 : ℝ) ^ k * (3 / 4 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hpos.le
  induction k with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | m
    · norm_num
    · have hm : ((m + 4 : ℕ) : ℝ) * (2 / 3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by
        push_cast; linarith
      calc
        ((m + 1 + 1 + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (m + 1 + 1)
            = (((m + 4 : ℕ) : ℝ) * (2 / 3 : ℝ)) * (2 / 3 : ℝ) ^ (m + 1) := by
              rw [pow_succ']; push_cast; ring
        _ ≤ ((m + 3 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (m + 1) :=
              mul_le_mul_of_nonneg_right hm (by positivity)
        _ ≤ 4 := by simpa [Nat.add_assoc] using ih

lemma lSeries_analyticOnNhd_of_hasse
    (hHasse : ∀ (F : Type) [Field F] [Fintype F],
      ringChar F ≠ 2 →
      ∀ (W : WeierstrassCurve.Affine F) [W.IsElliptic],
        ((Fintype.card F : ℤ) + 1 - (Nat.card W.Point : ℤ)) ^ 2 ≤ 4 * (Fintype.card F : ℤ))
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) :
    AnalyticOnNhd ℂ W.LSeries {s : ℂ | (3 / 2 : ℝ) < s.re} := by
  let fL : ℕ → ℂ := (Int.cast : ℤ → ℂ) ∘ W.LFunction
  suffices hsum : ∀ {s : ℂ}, (3 / 2 : ℝ) < s.re → LSeriesSummable fL s by
    have habs : LSeries.abscissaOfAbsConv fL ≤ ((3 / 2 : ℝ) : EReal) := by
      apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      intro y hy
      exact hsum (by simpa using hy)
    intro z hz
    exact LSeries_analyticOnNhd fL z (habs.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
  intro s hs
  classical
  let σ : ℝ := s.re
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith
  let q : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ v.asIdeal.absNorm
  let G : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let F : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v ↦ ofPowerSeries (q v) (G v)
  letI : Northcott q := ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩
  have hfin_res : ∀ v : HeightOneSpectrum (𝓞 K),
      Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
    intro v
    obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv_aux v
    haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) e.toEquiv
  have hq2 : ∀ v, 1 < q v := by
    intro v
    letI : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      @Fintype.ofFinite _ (hfin_res v)
    dsimp [q]
    rw [← local_card_eq_norm_aux v, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have h0 : ∀ v, (G v).constantCoeff = 1 := fun v ↦ by simp [G, localPowerSeries]
  let b : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
    if (2 : 𝓞 K) ∈ v.asIdeal then 63 else 16 * ((q v : ℝ) ^ (σ - 1 / 2))⁻¹
  have hb0 : ∀ v, 0 ≤ b v := by
    intro v; dsimp [b]; split_ifs <;> positivity
  have hS2_fin : {v : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∈ v.asIdeal}.Finite :=
    (Ring.HasFiniteQuotients.finite_setOfPred_mem (2 : 𝓞 K) (by norm_num)).preimage
      (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)
  have hbsu : Summable b := by
    have hmain : Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ 16 * ((q v : ℝ) ^ (σ - 1 / 2))⁻¹) :=
      (prime_norm_rpow_summable K (by dsimp [σ]; linarith)).mul_left 16
    refine hmain.congr_cofinite ?_
    filter_upwards [hS2_fin.eventually_cofinite_notMem] with v hv
    dsimp [b]
    exact (if_neg hv).symm
  have hloc : ∀ v, ∀ S : Finset ℕ, ∑ n ∈ S, |((F v n : ℤ) : ℝ)| / (n : ℝ) ^ σ ≤ 1 + b v := by
    intro v S
    let w : ℕ → ℝ := fun n ↦ |((F v n : ℤ) : ℝ)| / (n : ℝ) ^ σ
    have hoff (n : ℕ) (hn : n ∉ Set.range (q v ^ ·)) : w n = 0 := by
      simp [w, F, ofPowerSeries_apply (hq2 v), Function.extend_apply' _ _ _ hn]
    have hinj := Nat.pow_right_injective (hq2 v)
    have hsub : Function.support w ⊆ Set.range (q v ^ ·) := fun n hn ↦ by
      by_contra he; exact hn (hoff n he)
    have hqv2 : (2 : ℝ) ≤ q v := by exact_mod_cast hq2 v
    let Rv := v.adicCompletionIntegers K
    let Wv := W.baseChange (v.adicCompletion K)
    letI : Finite (IsLocalRing.ResidueField Rv) := hfin_res v
    letI : Fintype (IsLocalRing.ResidueField Rv) := Fintype.ofFinite _
    have hFp : Wv.localPowerSeries Rv * (Wv.localPolynomial Rv : PowerSeries ℤ) = 1 := by
      have hc : PowerSeries.constantCoeff (Wv.localPolynomial Rv : PowerSeries ℤ) = 1 := by
        unfold localPolynomial; split_ifs <;> simp
      exact PowerSeries.invOfUnit_mul _ _ hc
    by_cases hv2 : (2 : 𝓞 K) ∈ v.asIdeal
    · dsimp [b]; rw [if_pos hv2]
      have hcoeff_2 : ∀ m : ℕ, |(((G v).coeff m : ℤ) : ℝ)| ≤ ((11 / 8 : ℝ) * (q v : ℝ)) ^ m := by
        intro m
        have hq_int : (2 : ℤ) ≤ (Nat.card (IsLocalRing.ResidueField Rv) : ℤ) := by
          rw [local_card_eq_norm_aux v]; exact_mod_cast (hq2 v)
        obtain ⟨a₀, b₀, ha₀, hb₀, hp⟩ : ∃ a₀ b₀ : ℤ,
            |a₀| ≤ Nat.card (IsLocalRing.ResidueField Rv) ∧
            |b₀| ≤ Nat.card (IsLocalRing.ResidueField Rv) ∧
            Wv.localPolynomial Rv = 1 - C a₀ * X + C b₀ * X ^ 2 := by
          unfold localPolynomial
          split_ifs
          · let C' := ((Wv.minimal Rv).reduction Rv).toAffine
            obtain ⟨hlo, hhi⟩ := natCard_point_bounds_aux C'
            dsimp only [C'] at hlo hhi
            refine ⟨_, _, ?_, ?_, rfl⟩
            · rw [abs_le]; constructor <;> omega
            · rw [abs_of_nonneg (by positivity)]
          · exact ⟨1, 0, by rw [abs_one]; linarith [hq_int], by simp, by simp⟩
          · refine ⟨-1, 0, by rw [abs_neg, abs_one]; linarith [hq_int], by simp, ?_⟩
            ext k; rcases k with _ | _ | k <;> simp
          · exact ⟨0, 0, by simp, by simp, by simp⟩
        rw [hp] at hFp
        dsimp only [G, q]
        rw [← local_card_eq_norm_aux v]
        exact powerSeries_inv_eleven_eighths hq_int ha₀ hb₀ _ hFp m
      let r : ℝ := (63 / 64 : ℝ)
      have hr_lt : (11 / 8 : ℝ) * (q v : ℝ) / (q v : ℝ) ^ σ ≤ r := by
        have hpow_ge : (q v : ℝ) ^ (3 / 2 : ℝ) ≤ (q v : ℝ) ^ σ :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [σ]; linarith)
        have hdiv_le : (11 / 8 : ℝ) * (q v : ℝ) / (q v : ℝ) ^ σ ≤
            (11 / 8 : ℝ) * (q v : ℝ) / (q v : ℝ) ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
        have h32 : (q v : ℝ) ^ (3 / 2 : ℝ) = (q v : ℝ) * Real.sqrt (q v : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
            Real.rpow_one, Real.sqrt_eq_rpow]
        rw [h32] at hdiv_le
        have hsimp : (11 / 8 : ℝ) * (q v : ℝ) / ((q v : ℝ) * Real.sqrt (q v : ℝ)) =
            (11 / 8 : ℝ) / Real.sqrt (q v : ℝ) := by field_simp
        rw [hsimp] at hdiv_le
        have hsq2 : Real.sqrt 2 ≤ Real.sqrt (q v : ℝ) := Real.sqrt_le_sqrt hqv2
        have h2_bound : (11 / 8 : ℝ) / Real.sqrt 2 ≤ (63 / 64 : ℝ) := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]
          have hsq_ineq : ((11 / 8 : ℝ)) ^ 2 ≤ ((63 / 64 : ℝ) * Real.sqrt 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        exact hdiv_le.trans ((div_le_div_of_nonneg_left (by norm_num)
          (Real.sqrt_pos.mpr two_pos) hsq2).trans h2_bound)
      have hw_le (m : ℕ) : w (q v ^ m) ≤ r ^ m := by
        dsimp [w, F]
        rw [ofPowerSeries_apply_pow (hq2 v), Nat.cast_pow,
          ← Real.rpow_natCast (q v : ℝ) m, ← Real.rpow_mul (by positivity),
          mul_comm (m : ℝ) σ, Real.rpow_mul (by positivity), Real.rpow_natCast]
        calc
          |(((G v).coeff m : ℤ) : ℝ)| / ((q v : ℝ) ^ σ) ^ m
              ≤ ((11 / 8 : ℝ) * (q v : ℝ)) ^ m / ((q v : ℝ) ^ σ) ^ m :=
                div_le_div_of_nonneg_right (hcoeff_2 m) (by positivity)
          _ = ((11 / 8 : ℝ) * (q v : ℝ) / (q v : ℝ) ^ σ) ^ m := (div_pow _ _ _).symm
          _ ≤ r ^ m := pow_le_pow_left₀ (by positivity) hr_lt m
      have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ r) (by norm_num : r < 1)
      have hwnn2 : ∀ n, 0 ≤ w n := fun n ↦
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
      have hcomp : Summable (w ∘ (q v ^ ·)) :=
        hgeom.summable.of_nonneg_of_le (fun m ↦ hwnn2 (q v ^ m)) hw_le
      have hw := (hinj.summable_iff hoff).mp hcomp
      calc
        ∑ n ∈ S, w n ≤ ∑' n, w n := hw.sum_le_tsum S (fun n _ ↦ hwnn2 n)
        _ = ∑' m : ℕ, w (q v ^ m) := (hinj.tsum_eq hsub).symm
        _ ≤ ∑' m : ℕ, r ^ m := hcomp.tsum_le_tsum hw_le hgeom.summable
        _ = (1 - r)⁻¹ := hgeom.tsum_eq
        _ = 1 + 63 := by norm_num [r]
    · dsimp [b]; rw [if_neg hv2]
      have hchar : ringChar (IsLocalRing.ResidueField Rv) ≠ 2 := by
        intro hch
        letI : CharP (IsLocalRing.ResidueField Rv) 2 := ringChar.of_eq hch
        have hzero : (2 : IsLocalRing.ResidueField Rv) = 0 := CharP.cast_eq_zero _ 2
        obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv_aux v
        apply hv2
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply e.injective
        change e 2 = e 0
        have h2e : e 2 = (2 : IsLocalRing.ResidueField Rv) := by
          rw [show (2 : 𝓞 K ⧸ v.asIdeal) = 1 + 1 by norm_num, map_add, map_one]
          change (1 + 1 : IsLocalRing.ResidueField Rv) = 2
          norm_num
        rw [h2e, _root_.map_zero]
        exact hzero
      have hcoeff_odd : ∀ m : ℕ, |(((G v).coeff m : ℤ) : ℝ)| ≤
          ((m + 1 : ℕ) : ℝ) * (Real.sqrt (q v : ℝ)) ^ m := by
        intro m
        have hq_int : (2 : ℤ) ≤ (Nat.card (IsLocalRing.ResidueField Rv) : ℤ) := by
          rw [local_card_eq_norm_aux v]; exact_mod_cast (hq2 v)
        unfold G
        change |(((Wv.localPowerSeries Rv).coeff m : ℤ) : ℝ)| ≤ _
        unfold localPolynomial at hFp
        split_ifs at hFp with hg hm hm'
        · haveI : ((Wv.minimal Rv).reduction Rv).IsElliptic :=
            (hasGoodReduction_iff_isElliptic_reduction Rv).mp hg
          let C' := ((Wv.minimal Rv).reduction Rv).toAffine
          haveI : C'.IsElliptic := inferInstanceAs ((Wv.minimal Rv).reduction Rv).IsElliptic
          have hh := hHasse (IsLocalRing.ResidueField Rv) hchar C'
          rw [← Nat.card_eq_fintype_card] at hh
          have hb_hasse := powerSeries_inv_hasse hq_int hh _ hFp m
          dsimp only [q]
          rwa [← local_card_eq_norm_aux v]
        · have h1_bound : |(((Wv.localPowerSeries Rv).coeff m : ℤ) : ℝ)| ≤ 1 := by
            obtain ⟨c0, c1, crec⟩ := powerSeries_inv_recurrence (a := 1) (b := 0) (Wv.localPowerSeries Rv)
              (by simpa using hFp)
            have hall : ∀ k, (Wv.localPowerSeries Rv).coeff k = 1 := by
              intro k
              induction k using Nat.strong_induction_on with
              | h k ih =>
                rcases k with _ | _ | k'
                · exact c0
                · exact c1
                · rw [crec k', ih (k' + 1) (by omega)]; ring
            rw [hall m]; simp
          exact h1_bound.trans (by
            have hsq1 : (1 : ℝ) ≤ (Real.sqrt (q v : ℝ)) ^ m :=
              one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith))
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            nlinarith)
        · have h1_bound : |(((Wv.localPowerSeries Rv).coeff m : ℤ) : ℝ)| ≤ 1 := by
            have hFp' : Wv.localPowerSeries Rv *
                ((1 - C (-1 : ℤ) * X + C (0 : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1 := by
              convert hFp using 2; congr 1; ext k; rcases k with _ | _ | k <;> simp
            obtain ⟨c0, c1, crec⟩ := powerSeries_inv_recurrence _ hFp'
            have hall : ∀ k, |(Wv.localPowerSeries Rv).coeff k| = 1 := by
              intro k
              induction k using Nat.strong_induction_on with
              | h k ih =>
                rcases k with _ | _ | k'
                · rw [c0]; simp
                · rw [c1]; simp
                · rw [crec k']; simpa using ih (k' + 1) (by omega)
            exact_mod_cast (hall m).le
          exact h1_bound.trans (by
            have hsq1 : (1 : ℝ) ≤ (Real.sqrt (q v : ℝ)) ^ m :=
              one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith))
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            nlinarith)
        · have h0_bound : |(((Wv.localPowerSeries Rv).coeff m : ℤ) : ℝ)| ≤ 1 := by
            have hFp' : Wv.localPowerSeries Rv = 1 := by simpa using hFp
            rw [hFp', PowerSeries.coeff_one]; split_ifs <;> simp
          exact h0_bound.trans (by
            have hsq1 : (1 : ℝ) ≤ (Real.sqrt (q v : ℝ)) ^ m :=
              one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith))
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            nlinarith)
      let u_v : ℝ := ((q v : ℝ) ^ (σ - 1 / 2))⁻¹
      have huv_pos : 0 ≤ u_v := by dsimp [u_v]; positivity
      have huv_half : u_v ≤ 1 / 2 := by
        dsimp [u_v]
        have hge2 : (2 : ℝ) ≤ (q v : ℝ) ^ (σ - 1 / 2) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (q v : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow zero_le_two hqv2 zero_le_one
            _ ≤ (q v : ℝ) ^ (σ - 1 / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [σ]; linarith)
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        simpa using hge2
      have hw0 : w 1 = 1 := by
        dsimp only [w, F]
        rw [show (1 : ℕ) = q v ^ 0 from (pow_zero _).symm, ofPowerSeries_apply_pow (hq2 v),
          pow_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0 v]
        simp
      have hw_succ (k : ℕ) : w (q v ^ (k + 1)) ≤ (4 * u_v) * (3 / 4 : ℝ) ^ k := by
        dsimp only [w, F]
        rw [ofPowerSeries_apply_pow (hq2 v), Nat.cast_pow,
          ← Real.rpow_natCast (q v : ℝ) (k + 1), ← Real.rpow_mul (by positivity),
          mul_comm ((k + 1 : ℕ) : ℝ) σ, Real.rpow_mul (by positivity), Real.rpow_natCast]
        have hdiv_eq : Real.sqrt (q v : ℝ) / (q v : ℝ) ^ σ = u_v := by
          dsimp only [u_v]
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (by positivity),
            ← Real.rpow_add (by positivity), ← Real.rpow_neg (by positivity)]
          congr 1; ring
        calc
          |(((G v).coeff (k + 1) : ℤ) : ℝ)| / ((q v : ℝ) ^ σ) ^ (k + 1)
              ≤ ((k + 1 + 1 : ℕ) : ℝ) * (Real.sqrt (q v : ℝ)) ^ (k + 1) / ((q v : ℝ) ^ σ) ^ (k + 1) :=
                div_le_div_of_nonneg_right (hcoeff_odd (k + 1)) (by positivity)
          _ = ((k + 2 : ℕ) : ℝ) * (Real.sqrt (q v : ℝ) / (q v : ℝ) ^ σ) ^ (k + 1) := by
                rw [mul_div_assoc, div_pow]
          _ = u_v * (((k + 2 : ℕ) : ℝ) * u_v ^ k) := by rw [hdiv_eq, pow_succ']; ring
          _ ≤ u_v * (((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ huv_pos huv_half k) (by positivity))
                  huv_pos
          _ ≤ u_v * (4 * (3 / 4 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left (linear_half_pow_le_three_quarters k) huv_pos
          _ = (4 * u_v) * (3 / 4 : ℝ) ^ k := by ring
      let maj : ℕ → ℝ := fun m ↦ if m = 0 then 1 else (4 * u_v) * (3 / 4 : ℝ) ^ (m - 1)
      have hmaj_le (m : ℕ) : w (q v ^ m) ≤ maj m := by
        rcases m with _ | k
        · rw [pow_zero, hw0]; dsimp only [maj]; norm_num
        · dsimp only [maj]; simpa only [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel] using hw_succ k
      have hgeom34 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (4 * u_v)
      have hmaj_sum : HasSum maj (1 + 16 * u_v) := by
        have hshift : HasSum (fun k : ℕ ↦ maj (k + 1)) (1 + 16 * u_v - ∑ i ∈ Finset.range 1, maj i) := by
          have hval : (4 * u_v) * (1 - 3 / 4 : ℝ)⁻¹ = 1 + 16 * u_v - ∑ i ∈ Finset.range 1, maj i := by
            simp only [Finset.sum_range_one, maj, ↓reduceIte]
            ring
          rw [← hval]
          refine hgeom34.congr_fun fun k ↦ ?_
          dsimp only [maj]
          rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
        exact (hasSum_nat_add_iff' (f := maj) 1).mp hshift
      have hwnn : ∀ n, 0 ≤ w n := fun n ↦
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
      have hcomp : Summable (w ∘ (q v ^ ·)) :=
        hmaj_sum.summable.of_nonneg_of_le (fun m ↦ hwnn (q v ^ m)) hmaj_le
      have hw := (hinj.summable_iff hoff).mp hcomp
      calc
        ∑ n ∈ S, w n ≤ ∑' n, w n := hw.sum_le_tsum S (fun n _ ↦ hwnn n)
        _ = ∑' m : ℕ, w (q v ^ m) := (hinj.tsum_eq hsub).symm
        _ ≤ ∑' m : ℕ, maj m := hcomp.tsum_le_tsum hmaj_le hmaj_sum.summable
        _ = 1 + 16 * u_v := hmaj_sum.tsum_eq
  have hprod (T : Finset (HeightOneSpectrum (𝓞 K))) :
      ∀ S : Finset ℕ, ∑ n ∈ S, |(((∏ v ∈ T, F v) n : ℤ) : ℝ)| / (n : ℝ) ^ σ ≤ ∏ v ∈ T, (1 + b v) := by
    induction T using Finset.induction_on with
    | empty =>
      intro S
      have he (n : ℕ) : |(((1 : ArithmeticFunction ℤ) n : ℤ) : ℝ)| / (n : ℝ) ^ σ =
          if n = 1 then 1 else 0 := by
        by_cases h : n = 1 <;> simp [h]
      simp_rw [Finset.prod_empty, he]
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    | insert v T hv ih =>
      intro S
      rw [prod_insert hv, prod_insert hv]
      exact boundedSums_mul_rpow hσ_pos.le (hloc v) ih S
  have hstab := tendsTo_eulerProduct_ofPowerSeries q G h0
  have heqF : W.LFunction = eulerProduct F := by
    unfold WeierstrassCurve.LFunction localEulerFactor
    simp only [F, q, G, local_card_eq_norm_aux]
  have hB : ∀ S : Finset ℕ, ∑ n ∈ S, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ σ ≤
      Real.exp (∑' v, b v) := by
    intro S
    rw [heqF]
    obtain ⟨T, hT⟩ := (S.eventually_all.mpr fun n _ ↦ hstab n).exists
    calc
      ∑ n ∈ S, ‖((eulerProduct F n : ℤ) : ℂ)‖ / (n : ℝ) ^ σ
          = ∑ n ∈ S, |(((∏ v ∈ T, F v) n : ℤ) : ℝ)| / (n : ℝ) ^ σ := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [Complex.norm_intCast, ← hT n hn]
      _ ≤ ∏ v ∈ T, (1 + b v) := hprod T S
      _ ≤ Real.exp (∑ v ∈ T, b v) := Real.prod_one_add_le_exp_sum T hb0
      _ ≤ Real.exp (∑' v, b v) := Real.exp_le_exp.mpr (hbsu.sum_le_tsum T (fun v _ ↦ hb0 v))
  have hsum_div : Summable (fun n : ℕ ↦ ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ σ) :=
    summable_of_sum_le (fun n ↦ by positivity) hB
  refine summable_norm_iff.mp (hsum_div.congr fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz0 : fL 0 = 0 := by
      change ((W.LFunction 0 : ℤ) : ℂ) = 0
      rw [ArithmeticFunction.map_zero, Int.cast_zero]
    simp [hz0, Real.zero_rpow hσ_pos.ne']
  · rw [LSeries.norm_term_eq, if_neg hn.ne']
    rfl

lemma continuation_of_flat_theta
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (hLan : AnalyticOnNhd ℂ W.LSeries {s : ℂ | (3 / 2 : ℝ) < s.re})
    {θ : ℝ → ℂ} (hcont : ContinuousOn θ (Ioi 0))
    (htop : ∀ r : ℝ, θ =O[atTop] (fun x : ℝ ↦ x ^ (-r)))
    (hbot : ∀ r : ℝ, θ =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-r)))
    (hmellin : ∀ s : ℂ, 3 < s.re → mellin θ s = Complex.Gamma s ^ 1 * W.LSeries s) :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation W L := by
  have hloc : LocallyIntegrableOn θ (Ioi 0) := hcont.locallyIntegrableOn measurableSet_Ioi
  have hm_diff : Differentiable ℂ (mellin θ) := fun s ↦
    mellin_differentiableAt_of_isBigO_rpow hloc (htop (s.re + 1)) (lt_add_one s.re)
      (hbot (s.re - 1)) (sub_one_lt s.re)
  have hinv_diff : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) := by
    simpa only [one_div] using Complex.differentiable_one_div_Gamma
  let L : ℂ → ℂ := fun z ↦ (Complex.Gamma z)⁻¹ * mellin θ z
  have hL_diff : Differentiable ℂ L := hinv_diff.mul hm_diff
  have hL_an : AnalyticOnNhd ℂ L univ := hL_diff.differentiableOn.analyticOnNhd isOpen_univ
  refine ⟨L, fun z ↦ (hL_an z trivial).meromorphicAt, fun s hs ↦ ?_⟩
  let U : Set ℂ := {z : ℂ | (3 / 2 : ℝ) < z.re}
  have hLU : AnalyticOnNhd ℂ L U := fun z _ ↦ hL_an z trivial
  have hnear : L =ᶠ[𝓝 (4 : ℂ)] W.LSeries := by
    have hmem : (4 : ℂ) ∈ {z : ℂ | (3 : ℝ) < z.re} := by change (3 : ℝ) < (4 : ℂ).re; norm_num
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem] with z hz
    change (3 : ℝ) < z.re at hz
    have hg_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    dsimp [L]
    rw [hmellin z hz, pow_one, ← mul_assoc, inv_mul_cancel₀ hg_ne, one_mul]
  exact hLU.eqOn_of_preconnected_of_eventuallyEq hLan
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (4 : ℂ) ∈ U by change (3 / 2 : ℝ) < (4 : ℂ).re; norm_num) hnear hs

lemma frequently_real_ray_four :
    ∃ᶠ z in 𝓝[≠] (4 : ℂ), ∃ x : ℝ, 3 < x ∧ z = (x : ℂ) := by
  have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] (4 : ℝ)) (𝓝[≠] (4 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (Complex.continuous_ofReal.tendsto (4 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using
        (fun h : (x : ℂ) = 4 ↦ hx (by exact_mod_cast h))
  refine ht.frequently ?_
  have hev : ∀ᶠ x in 𝓝[≠] (4 : ℝ), (3 : ℝ) < x :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (3 : ℝ) < 4))
  exact (hev.mono fun x hx ↦ ⟨x, hx, rfl⟩).frequently

lemma continuation_of_entire_ratio_real_ray
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (hLan : AnalyticOnNhd ℂ W.LSeries {s : ℂ | (3 / 2 : ℝ) < s.re})
    {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hG4 : G 4 ≠ 0) (hray : ∀ x : ℝ, 3 < x → F x = G x * W.LSeries x) :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation W L := by
  classical
  have hFan : AnalyticOnNhd ℂ F univ := hF.differentiableOn.analyticOnNhd isOpen_univ
  have hGan : AnalyticOnNhd ℂ G univ := hG.differentiableOn.analyticOnNhd isOpen_univ
  let U : Set ℂ := {z : ℂ | (3 / 2 : ℝ) < z.re}
  have hFU : AnalyticOnNhd ℂ F U := fun z _ ↦ hFan z trivial
  have hGLU : AnalyticOnNhd ℂ (fun z ↦ G z * W.LSeries z) U :=
    fun z hz ↦ (hGan z trivial).mul (hLan z hz)
  have hfreq : ∃ᶠ z in 𝓝[≠] (4 : ℂ), F z = G z * W.LSeries z :=
    frequently_real_ray_four.mono fun z ⟨x, hx, hz⟩ ↦ hz ▸ hray x hx
  have heq : EqOn F (fun z ↦ G z * W.LSeries z) U :=
    hFU.eqOn_of_preconnected_of_frequently_eq hGLU
      (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
      (show (4 : ℂ) ∈ U by change (3 / 2 : ℝ) < (4 : ℂ).re; norm_num) hfreq
  let L : ℂ → ℂ := fun z ↦ if (3 / 2 : ℝ) < z.re then W.LSeries z else F z / G z
  refine ⟨L, ?_, fun z hz ↦ if_pos hz⟩
  intro z
  have hnon : ∀ᶠ y in 𝓝[≠] z, G y ≠ 0 := by
    by_contra! hh
    have hz0 : EqOn G 0 univ :=
      hGan.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z) hh
    exact hG4 (hz0 (mem_univ (4 : ℂ)))
  apply ((hFan z trivial).meromorphicAt.div (hGan z trivial).meromorphicAt).congr
  filter_upwards [hnon] with w hw
  change F w / G w = (if (3 / 2 : ℝ) < w.re then W.LSeries w else F w / G w)
  split_ifs with h
  · rw [div_eq_iff hw, heq h, mul_comm]
  · rfl

lemma hasMellin_finset_sum_aux {ι : Type*} (I : Finset ι) {s : ℂ}
    {u : ι → ℝ → ℂ} {v : ι → ℂ} (h : ∀ i ∈ I, HasMellin (u i) s (v i)) :
    HasMellin (∑ i ∈ I, u i) s (∑ i ∈ I, v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin]
  | insert i I hi ih =>
    have hu := h i (Finset.mem_insert_self i I)
    have hv := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    have ha := hasMellin_add hu.1 hv.1
    rw [hu.2, hv.2] at ha
    simp only [Finset.sum_insert hi]
    exact ha

lemma hasMellin_cutoffPowers_aux {k : ℕ} (b a : Fin k → ℂ) {s : ℂ}
    (h : ∀ j, 0 < s.re + (a j).re) :
    HasMellin (∑ j, b j • (Set.Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j)) s
      (∑ j, b j / (s + a j)) := by
  refine hasMellin_finset_sum_aux Finset.univ (fun j _ ↦ ?_)
  have hu := hasMellin_cpow_Ioc (a j) (h j)
  have hj := hasMellin_const_smul hu.1 (b j)
  rw [hu.2] at hj
  change HasMellin (fun t : ℝ ↦ b j • (Set.Ioc 0 1).indicator (fun x : ℝ ↦ (x : ℂ) ^ a j) t) s _
  simpa only [smul_eq_mul, div_eq_mul_inv, one_mul] using hj

lemma locallyIntegrable_of_mellin_two_aux {f : ℝ → ℂ} (h : MellinConvergent f 2) :
    LocallyIntegrableOn f (Ioi 0) := by
  have hw : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * f t) (Ioi 0) := by
    simpa only [MellinConvergent, show (2 : ℂ) - 1 = 1 by norm_num, cpow_one, smul_eq_mul] using h
  have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ)⁻¹) (Ioi 0) :=
    continuous_ofReal.continuousOn.inv₀ fun t ht ↦ ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
  refine (hw.locallyIntegrableOn.continuousOn_mul hc isOpen_Ioi.isLocallyClosed).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'), one_mul]

lemma continuation_of_polar_theta (d : ℕ)
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (hLan : AnalyticOnNhd ℂ W.LSeries {s : ℂ | (3 / 2 : ℝ) < s.re})
    {θ : ℝ → ℂ} (hcont : ContinuousOn θ (Ioi 0))
    (htop : ∀ r : ℝ, θ =O[atTop] (fun x : ℝ ↦ x ^ r))
    (hmellin : ∀ s : ℂ, 3 < s.re → mellin θ s = Complex.Gamma s ^ d * W.LSeries s)
    {k : ℕ} (b a : Fin k → ℂ) (ha : ∀ j, -(3 / 2 : ℝ) ≤ (a j).re)
    (hzero : ∀ r : ℝ,
      (θ - ∑ j, b j • (Set.Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j))
        =O[𝓝[>] 0] (fun x ↦ x ^ r)) :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation W L := by
  let P : ℝ → ℂ := ∑ j, b j • (Set.Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j)
  let g : ℝ → ℂ := θ - P
  have hθ_loc : LocallyIntegrableOn θ (Ioi 0) := hcont.locallyIntegrableOn measurableSet_Ioi
  have hp_loc : LocallyIntegrableOn P (Ioi 0) := locallyIntegrable_of_mellin_two_aux
    (hasMellin_cutoffPowers_aux b a (s := 2) (fun j ↦ by
      norm_num [show (2 : ℂ).re = 2 by norm_num]; linarith [ha j])).1
  have hg_loc : LocallyIntegrableOn g (Ioi 0) := hθ_loc.sub hp_loc
  have heq_top : g =ᶠ[atTop] θ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hn : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ ht.not_ge h.2
    simp [g, P, Finset.sum_apply, Set.indicator_of_notMem hn]
  have hg_top : ∀ r : ℝ, g =O[atTop] (fun x ↦ x ^ r) :=
    fun r ↦ (htop r).congr' heq_top.symm EventuallyEq.rfl
  have hmg_diff : Differentiable ℂ (mellin g) := fun s ↦
    mellin_differentiableAt_of_isBigO_rpow hg_loc (hg_top (-(s.re + 1))) (by linarith)
      (hzero (-(s.re - 1))) (by linarith)
  have hmg_an : AnalyticOnNhd ℂ (mellin g) univ :=
    hmg_diff.differentiableOn.analyticOnNhd isOpen_univ
  let S_polar : ℂ → ℂ := ∑ j : Fin k, fun s : ℂ ↦ b j / (s + a j)
  have hS_mero : Meromorphic S_polar := by
    dsimp [S_polar]
    apply Meromorphic.sum
    intro j _
    exact (Meromorphic.const _).fun_div
      (fun w ↦ (by fun_prop : AnalyticAt ℂ (fun s ↦ s + a j) w).meromorphicAt)
  let F_tot : ℂ → ℂ := fun s ↦ mellin g s + S_polar s
  have hF_mero : Meromorphic F_tot :=
    fun z ↦ (hmg_an z trivial).meromorphicAt.add (hS_mero z)
  have hinv_diff : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) := by
    simpa only [one_div] using Complex.differentiable_one_div_Gamma
  have hinv_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) univ :=
    hinv_diff.differentiableOn.analyticOnNhd isOpen_univ
  let L : ℂ → ℂ := fun z ↦ ((Complex.Gamma z)⁻¹) ^ d * F_tot z
  have hL_mero : Meromorphic L :=
    fun z ↦ ((hinv_an z trivial).pow d).meromorphicAt.mul (hF_mero z)
  let U : Set ℂ := {z : ℂ | (3 / 2 : ℝ) < z.re}
  have hS_anU : AnalyticOnNhd ℂ S_polar U := by
    intro z hz
    change (3 / 2 : ℝ) < z.re at hz
    dsimp [S_polar]
    refine Finset.analyticAt_sum (Finset.univ : Finset (Fin k)) fun j _ ↦ ?_
    have hne : z + a j ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re] at hre
      linarith [ha j]
    exact analyticAt_const.div (analyticAt_id.add analyticAt_const) hne
  have hL_anU : AnalyticOnNhd ℂ L U := fun z hz ↦
    ((hinv_an z trivial).pow d).mul ((hmg_an z trivial).add (hS_anU z hz))
  refine ⟨L, hL_mero, fun s hs ↦ ?_⟩
  have hnear : L =ᶠ[𝓝 (4 : ℂ)] W.LSeries := by
    have hmem : (4 : ℂ) ∈ {z : ℂ | (3 : ℝ) < z.re} := by change (3 : ℝ) < (4 : ℂ).re; norm_num
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem] with z hz
    change (3 : ℝ) < z.re at hz
    have hconv_g := mellinConvergent_of_isBigO_rpow hg_loc (hg_top (-(z.re + 1))) (by linarith)
      (hzero (-(z.re - 1))) (by linarith)
    have hconv_P := hasMellin_cutoffPowers_aux b a (s := z) (fun j ↦ by linarith [ha j])
    have hadd_m := hasMellin_add hconv_g hconv_P.1
    change HasMellin (g + P) z _ at hadd_m
    have hgp : g + P = θ := sub_add_cancel θ P
    rw [hgp] at hadd_m
    have hF_eq : F_tot z = mellin θ z := by
      dsimp [F_tot, S_polar]
      rw [Finset.sum_apply, ← hconv_P.2]
      exact hadd_m.2.symm
    have hg_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    dsimp [L]
    rw [hF_eq, hmellin z hz, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hg_ne, one_pow, one_mul]
  exact hL_anU.eqOn_of_preconnected_of_eventuallyEq hLan
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (4 : ℂ) ∈ U by change (3 / 2 : ℝ) < (4 : ℂ).re; norm_num) hnear hs

/-- Finite-field Hasse bound in odd characteristic: for any elliptic curve over a finite field F
of characteristic different from 2, the Frobenius trace satisfies (q + 1 - #W(F))^2 <= 4q. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    ringChar F ≠ 2 →
    ∀ (W : WeierstrassCurve.Affine F) [W.IsElliptic],
      ((Fintype.card F : ℤ) + 1 - (Nat.card W.Point : ℤ)) ^ 2 ≤ 4 * (Fintype.card F : ℤ)

/-- Rational modularity for short integral Weierstrass curves y^2 = x^3 + A x + B (A, B : Z):
each such elliptic curve over Q matches the width-one q-expansion of a weight-two Gamma_0(N) cusp form. -/
def H2 : Prop :=
  ∀ (A B : ℤ),
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    W.IsElliptic →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

/-- Potential-modularity Brauer ratio continuation over totally real and CM number fields:
for every short integral elliptic curve y^2 = x^3 + A x + B (A, B : O_K), two entire functions
F, G with G(4) != 0 satisfy F(x) = G(x) * W.LSeries(x) along the real ray x > 3. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    2 ≤ Module.finrank ℚ K →
    (NumberField.IsTotallyReal K ∨
      (NumberField.IsTotallyComplex K ∧
        2 * Module.finrank ℚ (NumberField.maximalRealSubfield K) = Module.finrank ℚ K)) →
    ∀ (A B : 𝓞 K),
      let W : WeierstrassCurve K := ⟨0, 0, 0, algebraMap (𝓞 K) K A, algebraMap (𝓞 K) K B⟩
      W.IsElliptic →
      ∃ F G : ℂ → ℂ, Differentiable ℂ F ∧ Differentiable ℂ G ∧ G 4 ≠ 0 ∧
        ∀ x : ℝ, 3 < x → F x = G x * W.LSeries x

/-- Non-totally-real, non-CM number fields of degree [K : Q] >= 3: for every short integral elliptic
curve y^2 = x^3 + A x + B (A, B : O_K), the multivariable hyper-Bessel theta series admits a finite
small-argument polar expansion near 0+ with exponents Re(a_j) >= -3/2. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    3 ≤ Module.finrank ℚ K →
    ¬ NumberField.IsTotallyReal K →
    2 * Module.finrank ℚ (NumberField.maximalRealSubfield K) ≠ Module.finrank ℚ K ∨
      ¬ NumberField.IsTotallyComplex K →
    ∀ (A B : 𝓞 K),
      let W : WeierstrassCurve K := ⟨0, 0, 0, algebraMap (𝓞 K) K A, algebraMap (𝓞 K) K B⟩
      let d := Module.finrank ℚ K
      let Ker := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
        Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
      let θ := fun x : ℝ ↦ ∑' n : ℕ, (W.LFunction n : ℂ) * (Ker (n * x) : ℂ)
      W.IsElliptic →
      ∃ (k : ℕ) (b a : Fin k → ℂ), (∀ j, -(3 / 2 : ℝ) ≤ (a j).re) ∧
        ∀ r : ℝ, (θ - ∑ j, b j • (Set.Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j))
          =O[𝓝[>] 0] (fun x ↦ x ^ r)

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H1 := by
  intro h1 h2 h3 h4 K _ _ _ E _
  have hcongr : ∀ {K' : Type} [Field K'] [NumberField K'] {W₀ : WeierstrassCurve K'} {L : ℂ → ℂ},
      W₀.LFunction = E.LFunction → HasseWeil.HasMeromorphicContinuation W₀ L →
      HasseWeil.HasMeromorphicContinuation E L := by
    rintro K' _ _ W₀ L hLF ⟨hM, hEq⟩
    exact ⟨hM, fun s hs ↦ (hEq s hs).trans (by simp only [WeierstrassCurve.LSeries, hLF])⟩
  have hd_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rcases lt_trichotomy (Module.finrank ℚ K) 2 with hd_lt2 | hd_eq2 | hd_gt2
  · have hd1 : Module.finrank ℚ K = 1 := by omega
    let e : K ≃+* ℚ := (RingEquiv.ofBijective (algebraMap ℚ K)
      ((Algebra.finrank_eq_one_iff_bijective_algebraMap (F := ℚ) (E := K)).mp hd1)).symm
    let EQ : WeierstrassCurve ℚ := E.map e.toRingHom
    haveI : EQ.IsElliptic := by dsimp [EQ]; infer_instance
    have hLF_e : EQ.LFunction = E.LFunction := LFunction_map e E
    obtain ⟨A, B, hW₀_ell, hW₀_LF⟩ := exists_short_int_rat_model EQ
    let W₀ : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    letI : W₀.IsElliptic := hW₀_ell
    obtain ⟨N, hN, f, hf⟩ := h2 A B hW₀_ell
    letI : NeZero N := hN
    have hLan : AnalyticOnNhd ℂ W₀.LSeries {s : ℂ | (3 / 2 : ℝ) < s.re} :=
      lSeries_analyticOnNhd_of_hasse h1 ℚ W₀
    have ha0 : (fun n : ℕ ↦ (W₀.LFunction n : ℂ)) 0 = 0 := by
      change ((W₀.LFunction 0 : ℤ) : ℂ) = 0
      rw [ArithmeticFunction.map_zero, Int.cast_zero]
    have ha_sum : Summable fun n : ℕ ↦ ‖(W₀.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 :=
      lFunction_summable_three ℚ W₀
    let θ₁ : ℝ → ℂ := fun x ↦ ∑' n : ℕ, (W₀.LFunction n : ℂ) * (Real.exp (-((n : ℝ) * x)) : ℂ)
    have hcont : ContinuousOn θ₁ (Ioi 0) := theta_deg1_continuousOn ha0 ha_sum
    have htop : ∀ r : ℝ, θ₁ =O[atTop] (fun x : ℝ ↦ x ^ (-r)) := theta_deg1_isBigO_atTop ha0 ha_sum
    have hbot : ∀ r : ℝ, θ₁ =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-r)) :=
      fun r ↦ theta_flat_from_cusp W₀ f hf (-r)
    have hmellin : ∀ s : ℂ, 3 < s.re → mellin θ₁ s = Complex.Gamma s ^ 1 * W₀.LSeries s := by
      intro s hs
      have hW := hasMellin_kernel_multidim 0 (by linarith : 0 < s.re)
      have hfun : (fun t : ℝ ↦ ((∫ u : Fin 0 → ℝ,
          Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)) =
          (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) :=
        funext fun t ↦ congrArg Complex.ofReal (kernel_degree_one rfl t)
      rw [hfun, Nat.zero_add] at hW
      have hLS := (lSeriesSummable_and_bound_of_three_le_re W₀ (by linarith : 3 ≤ s.re)).1
      exact (hasMellin_tsum_unit ha0 hW hLS).2
    obtain ⟨L, hL⟩ := continuation_of_flat_theta W₀ hLan hcont htop hbot hmellin
    exact ⟨L, hcongr (hW₀_LF.trans hLF_e) hL⟩
  · obtain ⟨A, B, hW₀_ell, hW₀_LF⟩ := exists_short_integral_model K E
    let W₀ : WeierstrassCurve K := ⟨0, 0, 0, algebraMap (𝓞 K) K A, algebraMap (𝓞 K) K B⟩
    have hcm := quadratic_totallyReal_or_cm K hd_eq2
    obtain ⟨F, G, hF, hG, hG4, hray⟩ := h3 K (by omega) hcm A B hW₀_ell
    have hLan : AnalyticOnNhd ℂ W₀.LSeries {s : ℂ | (3 / 2 : ℝ) < s.re} :=
      lSeries_analyticOnNhd_of_hasse h1 K W₀
    obtain ⟨L, hL⟩ := continuation_of_entire_ratio_real_ray W₀ hLan hF hG hG4 hray
    exact ⟨L, hcongr hW₀_LF hL⟩
  · obtain ⟨A, B, hW₀_ell, hW₀_LF⟩ := exists_short_integral_model K E
    let W₀ : WeierstrassCurve K := ⟨0, 0, 0, algebraMap (𝓞 K) K A, algebraMap (𝓞 K) K B⟩
    have hLan : AnalyticOnNhd ℂ W₀.LSeries {s : ℂ | (3 / 2 : ℝ) < s.re} :=
      lSeries_analyticOnNhd_of_hasse h1 K W₀
    by_cases hcm : NumberField.IsTotallyReal K ∨
        (NumberField.IsTotallyComplex K ∧
          2 * Module.finrank ℚ (NumberField.maximalRealSubfield K) = Module.finrank ℚ K)
    · obtain ⟨F, G, hF, hG, hG4, hray⟩ := h3 K (by omega) hcm A B hW₀_ell
      obtain ⟨L, hL⟩ := continuation_of_entire_ratio_real_ray W₀ hLan hF hG hG4 hray
      exact ⟨L, hcongr hW₀_LF hL⟩
    · have hnTR : ¬ NumberField.IsTotallyReal K := fun h ↦ hcm (Or.inl h)
      have hnCM : 2 * Module.finrank ℚ (NumberField.maximalRealSubfield K) ≠ Module.finrank ℚ K ∨
          ¬ NumberField.IsTotallyComplex K := by
        by_cases htc : NumberField.IsTotallyComplex K
        · exact Or.inl (fun heq ↦ hcm (Or.inr ⟨htc, heq⟩))
        · exact Or.inr htc
      obtain ⟨k, b, a, ha, hzero⟩ := h4 K hd_gt2 hnTR hnCM A B hW₀_ell
      let d : ℕ := Module.finrank ℚ K
      let m : ℕ := d - 1
      have hm : 1 ≤ m := by dsimp [m, d]; omega
      have hm1 : m + 1 = d := by dsimp [m, d]; omega
      have ha0 : (fun n : ℕ ↦ (W₀.LFunction n : ℂ)) 0 = 0 := by
        change ((W₀.LFunction 0 : ℤ) : ℂ) = 0
        rw [ArithmeticFunction.map_zero, Int.cast_zero]
      have ha_sum : Summable fun n : ℕ ↦ ‖(W₀.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 :=
        lFunction_summable_three K W₀
      let Wc : ℝ → ℂ := fun t ↦ ((∫ u : Fin m → ℝ,
        Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)
      let θ : ℝ → ℂ := fun x ↦ ∑' n : ℕ, (W₀.LFunction n : ℂ) * Wc ((n : ℝ) * x)
      have hcont : ContinuousOn θ (Ioi 0) :=
        fun x₀ hx₀ ↦ (theta_continuousAt ha0 ha_sum hm hx₀).continuousWithinAt
      obtain ⟨M_top, _, hM_bound⟩ := theta_stretched_atTop ha0 ha_sum hm
      have htop : ∀ r : ℝ, θ =O[atTop] (fun x : ℝ ↦ x ^ r) := by
        intro r
        let c : ℝ := ((m + 1 : ℕ) : ℝ) / 4
        let α : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
        have hc : 0 < c := by dsimp [c]; positivity
        have hα : 0 < α := by dsimp [α]; positivity
        have hO1 : θ =O[atTop] (fun x : ℝ ↦ Real.exp (-(c * x ^ α))) := by
          refine IsBigO.of_bound M_top ?_
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hM_bound x hx
        simpa only [neg_neg] using hO1.trans (stretched_exp_isBigO_rpow_atTop hc hα (-r))
      have hmellin : ∀ s : ℂ, 3 < s.re → mellin θ s = Complex.Gamma s ^ d * W₀.LSeries s := by
        intro s hs
        have hW := hasMellin_kernel_multidim m (by linarith : 0 < s.re)
        rw [hm1] at hW
        have hLS := (lSeriesSummable_and_bound_of_three_le_re W₀ (by linarith : 3 ≤ s.re)).1
        exact (hasMellin_tsum_unit ha0 hW hLS).2
      obtain ⟨L, hL⟩ := continuation_of_polar_theta d W₀ hLan hcont htop hmellin b a ha hzero
      exact ⟨L, hcongr hW₀_LF hL⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4
