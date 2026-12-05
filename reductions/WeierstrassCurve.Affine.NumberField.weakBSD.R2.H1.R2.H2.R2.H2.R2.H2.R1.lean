import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2.H2
-- Credit: @csjune
--
-- Eliminates the multivariable hyper-Bessel integral kernel W and theta series completely,
-- reducing the degree >= 3 small-argument stretched-exponential expansion to the two halves
-- of the classical Hasse-Weil conjecture (Tate 1966, p. 416; Gross 2011, Conjecture 2.7):
--   H1: entire analytic continuation of E.LSeries of finite order;
--   H2: completed functional equation Gamma(s)^d L(s) = eps * D^(s - 1) * Gamma(2 - s)^d L(2 - s).
--
-- Proved unconditionally in-file for every number field K of degree d >= 3:
--   1. Absolute Dirichlet summability of E.LFunction at s = 3 (elementary quadratic fiber bound,
--      local Euler power-series recurrence, and Dedekind zeta residue summability at 2).
--   2. Multivariable Mellin transform HasMellin theta s (Gamma(s)^d * E.LSeries s) (adapting the
--      Tonelli / tsum interchange pattern of @timlantin and @theopavlove without auxiliary defs).
--   3. Vertical strip decay via Euler reflection on Gamma(7/2 + i t) and Phragmen-Lindelof on
--      [-3/2, 7/2], followed by Mellin inversion and Cauchy rectangle contour shift 7/2 -> -3/2
--      establishing theta(x) = eps * (D / x^2) * theta(D / x) for all x > 0.
--   4. Exact d-term AM-GM saddle-point and Gaussian product majorant bound
--      ||W_d(t)|| <= G_d * exp(-(d / 2) * t^(1 / d)) on R^(d - 1), giving stretched-exponential
--      decay of theta at infinity and O(exp(-c * x^(-1 / d))) as x -> 0+.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H2_R1

open MeasureTheory Finset Set Filter Asymptotics Complex ArithmeticFunction WeierstrassCurve
  NumberField IsDedekindDomain Polynomial
open scoped Topology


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

lemma pow_mul_exp_neg_le' (k : ℕ) {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) :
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
          rw [← Real.exp_nat_mul]; congr 1; field_simp [hkR.ne']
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

lemma norm_gamma_seven_halves_add_I_mul (t : ℝ) :
    ‖Complex.Gamma ((7 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      (3 + |t|) ^ 3 * Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|) := by
  let z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hz0 : z ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num [z] at this
  have hz1 : z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num [z] at this
  have hz2 : z + 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num [z] at this
  have hstep : Complex.Gamma ((7 / 2 : ℂ) + (t : ℂ) * I) =
      (z + 2) * ((z + 1) * (z * Complex.Gamma z)) := by
    have eq3 : ((7 / 2 : ℂ) + (t : ℂ) * I) = (z + 2) + 1 := by dsimp [z]; ring
    have eq2 : z + 2 = (z + 1) + 1 := by ring
    rw [eq3, Complex.Gamma_add_one (z + 2) hz2, eq2, Complex.Gamma_add_one (z + 1) hz1,
      ← eq2, Complex.Gamma_add_one z hz0]
  have hnz0 : ‖z‖ ≤ 3 + |t| := by
    calc ‖z‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = 1 / 2 + |t| := by simp [Complex.norm_real]
      _ ≤ 3 + |t| := by linarith
  have hnz1 : ‖z + 1‖ ≤ 3 + |t| := by
    rw [show z + 1 = (3 / 2 : ℂ) + (t : ℂ) * I by dsimp [z]; ring]
    calc ‖(3 / 2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(3 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = 3 / 2 + |t| := by simp [Complex.norm_real]
      _ ≤ 3 + |t| := by linarith
  have hnz2 : ‖z + 2‖ ≤ 3 + |t| := by
    rw [show z + 2 = (5 / 2 : ℂ) + (t : ℂ) * I by dsimp [z]; ring]
    calc ‖(5 / 2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(5 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = 5 / 2 + |t| := by simp [Complex.norm_real]
      _ ≤ 3 + |t| := by linarith
  have hconj : starRingEnd ℂ z = 1 - z := by
    simp only [z, map_add, map_div₀, map_one, map_ofNat, map_mul, conj_ofReal, conj_I]
    ring
  have href := congrArg norm (Complex.Gamma_mul_Gamma_one_sub z)
  rw [norm_mul, ← hconj, Complex.Gamma_conj, RCLike.norm_conj, ← sq, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at href
  have hsin : Complex.sin ((Real.pi : ℂ) * z) =
      (((Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 : ℝ) : ℂ) := by
    have hpz : (Real.pi : ℂ) * z = (Real.pi / 2 : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I := by
      dsimp [z]; push_cast; ring
    rw [hpz, Complex.sin_add, show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]
    rw [Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_eq]
  have hsin_norm : Real.exp (Real.pi * |t|) / 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
    have hpos_c : 0 < (Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 := by positivity
    rw [hsin, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_c]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(Real.pi * t))]
    · rw [abs_of_nonpos ht, mul_neg]; linarith [Real.exp_pos (Real.pi * t)]
  have hgz_sq : ‖Complex.Gamma z‖ ^ 2 ≤
      (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|)) ^ 2 := by
    rw [href, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    calc
      Real.pi / ‖Complex.sin ((Real.pi : ℂ) * z)‖
          ≤ Real.pi / (Real.exp (Real.pi * |t|) / 2) :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsin_norm
      _ = 2 * Real.pi * Real.exp (-(Real.pi * |t|)) := by
            rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg]; ring
      _ = 2 * Real.pi * Real.exp ((2 : ℕ) * (-(Real.pi / 2) * |t|)) := by
            congr 2; push_cast; ring
  have hgz : ‖Complex.Gamma z‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|) := by
    nlinarith [sq_nonneg (‖Complex.Gamma z‖ - Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|)),
      norm_nonneg (Complex.Gamma z),
      show 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|) by positivity]
  rw [hstep, norm_mul, norm_mul, norm_mul]
  have h3pos : 0 ≤ 3 + |t| := by positivity
  calc
    ‖z + 2‖ * (‖z + 1‖ * (‖z‖ * ‖Complex.Gamma z‖))
        ≤ (3 + |t|) * ((3 + |t|) * ((3 + |t|) *
            (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|)))) := by
          gcongr
    _ = (3 + |t|) ^ 3 * Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|) := by ring

lemma norm_gamma_le_real_gamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

lemma exists_bound_real_gamma_strip :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 7 / 2 → Real.Gamma σ ≤ C := by
  have hcont : ContinuousOn Real.Gamma (Icc (1 / 2 : ℝ) (7 / 2)) := by
    intro x hx
    refine (Real.differentiableAt_Gamma fun m ↦ ?_).continuousAt.continuousWithinAt
    have hx1 : 1 / 2 ≤ x := hx.1
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine ⟨max 1 B, le_max_left 1 B, fun σ h1 h2 ↦ ?_⟩
  exact (hB ⟨σ, ⟨h1, h2⟩, rfl⟩).trans (le_max_right 1 B)

lemma strip_quadratic_decay {M : ℂ → ℂ} (hM : Differentiable ℂ M)
    {D : ℝ} (hD : 0 < D) {ε : ℂ}
    (hFE : ∀ s : ℂ, M s = ε * (D : ℂ) ^ (s - 1) * M (2 - s))
    {A_right : ℝ} (hAr : 0 ≤ A_right)
    (hRight : ∀ t : ℝ, ‖(((7 / 2 : ℂ) + (t : ℂ) * I) + 5) ^ 2 * M ((7 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ A_right)
    {A_mid B_mid ρ : ℝ} (hAm : 0 ≤ A_mid) (hBm : 0 ≤ B_mid) (hρ : 0 < ρ)
    (hMid : ∀ s : ℂ, -(3 / 2 : ℝ) ≤ s.re → s.re ≤ 7 / 2 →
      ‖(s + 5) ^ 2 * M s‖ ≤ A_mid * Real.exp (B_mid * (1 + |s.im|) ^ ρ)) :
    ∃ C_star : ℝ, 0 ≤ C_star ∧ ∀ s : ℂ, -(3 / 2 : ℝ) ≤ s.re → s.re ≤ 7 / 2 →
      ‖M s‖ ≤ C_star / (12 + s.im ^ 2) := by
  let f : ℂ → ℂ := fun s ↦ (s + 5) ^ 2 * M s
  have hf : Differentiable ℂ f := ((differentiable_id.add_const 5).pow 2).mul hM
  let C_left : ℝ := ‖ε‖ * D ^ (-(5 / 2 : ℝ)) * A_right
  let C_bd : ℝ := max A_right C_left
  have hC_bd : 0 ≤ C_bd := le_max_of_le_left hAr
  have hle_b : ∀ z : ℂ, z.re = 7 / 2 → ‖f z‖ ≤ C_bd := by
    intro z hz
    have hzeq : z = (7 / 2 : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hz]
    rw [hzeq]
    exact (hRight z.im).trans (le_max_left _ _)
  have hle_a : ∀ z : ℂ, z.re = -(3 / 2 : ℝ) → ‖f z‖ ≤ C_bd := by
    intro z hz
    let t : ℝ := -z.im
    have h2z : 2 - z = (7 / 2 : ℂ) + (t : ℂ) * I := by
      apply Complex.ext <;> simp [hz, t]; norm_num
    have hns : ‖z + 5‖ ^ 2 ≤ ‖(2 - z) + 5‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hz]
      nlinarith
    have hn1 : ‖z + 5‖ ≤ ‖(2 - z) + 5‖ := by
      nlinarith [sq_nonneg (‖(2 - z) + 5‖ - ‖z + 5‖), norm_nonneg (z + 5), norm_nonneg ((2 - z) + 5)]
    have hpow : ‖(D : ℂ) ^ (z - 1)‖ = D ^ (-(5 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hD]
      congr 1; simp [hz]; norm_num
    calc
      ‖f z‖ = ‖z + 5‖ ^ 2 * ‖M z‖ := by simp [f]
      _ = ‖z + 5‖ ^ 2 * (‖ε‖ * ‖(D : ℂ) ^ (z - 1)‖ * ‖M (2 - z)‖) := by
          rw [hFE z, norm_mul, norm_mul]
      _ = ‖ε‖ * D ^ (-(5 / 2 : ℝ)) * (‖z + 5‖ ^ 2 * ‖M (2 - z)‖) := by rw [hpow]; ring
      _ ≤ ‖ε‖ * D ^ (-(5 / 2 : ℝ)) * (‖(2 - z) + 5‖ ^ 2 * ‖M (2 - z)‖) := by
          gcongr
      _ = ‖ε‖ * D ^ (-(5 / 2 : ℝ)) * ‖((2 - z) + 5) ^ 2 * M (2 - z)‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ ‖ε‖ * D ^ (-(5 / 2 : ℝ)) * A_right := by
          rw [h2z]; gcongr; exact hRight t
      _ ≤ C_bd := le_max_right _ _
  obtain ⟨k, hk⟩ := exists_nat_ge ρ
  let K_pow : ℝ := ((k : ℝ) / (Real.pi / 10)) ^ k * Real.exp (Real.pi / 10)
  have hSub : ∃ c < Real.pi / ((7 / 2 : ℝ) - -(3 / 2 : ℝ)), ∃ B,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-(3 / 2 : ℝ)) (7 / 2))]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨Real.pi / 10, ?_, B_mid * K_pow, ?_⟩
    · have : ((7 / 2 : ℝ) - -(3 / 2 : ℝ)) = 5 := by norm_num
      rw [this]; linarith [Real.pi_pos]
    · refine IsBigO.of_bound (max A_mid 1) ?_
      rw [eventually_inf_principal, eventually_comap]
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy z hz hmem
      have h1y_ge1 : (1 : ℝ) ≤ 1 + y := by linarith
      have hrpow_le : (1 + y) ^ ρ ≤ (1 + y) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h1y_ge1 hk
      have hb_pos : 0 < Real.pi / 10 := by linarith [Real.pi_pos]
      have hp_exp := pow_mul_exp_neg_le' k (z := 1 + y) (b := Real.pi / 10) (by linarith) hb_pos
      have hpow_le : (1 + y) ^ k ≤ K_pow * Real.exp (Real.pi / 10 * y) := by
        have := mul_le_mul_of_nonneg_right hp_exp (Real.exp_pos (Real.pi / 10 * (1 + y))).le
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
          mul_add, mul_one, Real.exp_add] at this
        simpa [K_pow, mul_assoc] using this
      have hz_abs : |z.im| = y := hz
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc
        ‖f z‖ ≤ A_mid * Real.exp (B_mid * (1 + |z.im|) ^ ρ) :=
          hMid z hmem.1.le hmem.2.le
        _ ≤ max A_mid 1 * Real.exp (B_mid * (K_pow * Real.exp (Real.pi / 10 * |z.im|))) := by
          rw [hz_abs]
          exact mul_le_mul (le_max_left _ _)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hrpow_le.trans hpow_le) hBm))
            (Real.exp_pos _).le (by positivity)
        _ = max A_mid 1 * Real.exp ((B_mid * K_pow) * Real.exp (Real.pi / 10 * |z.im|)) := by
          ring_nf
  refine ⟨C_bd, hC_bd, fun s hs1 hs2 ↦ ?_⟩
  have hbound : ‖f s‖ ≤ C_bd :=
    PhragmenLindelof.vertical_strip hf.diffContOnCl hSub hle_a hle_b hs1 hs2
  have hdenom : 12 + s.im ^ 2 ≤ ‖s + 5‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, re_ofNat, add_im, im_ofNat, add_zero]
    have : 7 / 2 ≤ s.re + 5 := by linarith
    nlinarith
  have hd_pos : 0 < 12 + s.im ^ 2 := by positivity
  rw [le_div_iff₀ hd_pos]
  calc
    ‖M s‖ * (12 + s.im ^ 2) ≤ ‖M s‖ * ‖s + 5‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)
    _ = ‖f s‖ := by simp [f, mul_comm]
    _ ≤ C_bd := hbound

lemma mellin_contour_inversion {θ : ℝ → ℂ} {M : ℂ → ℂ}
    (hM_diff : Differentiable ℂ M)
    {D : ℝ} (hD : 0 < D) {ε : ℂ}
    (hFE : ∀ s : ℂ, M s = ε * (D : ℂ) ^ (s - 1) * M (2 - s))
    {C_star : ℝ} (hCs : 0 ≤ C_star)
    (hDecay : ∀ s : ℂ, -(3 / 2 : ℝ) ≤ s.re → s.re ≤ 7 / 2 → ‖M s‖ ≤ C_star / (12 + s.im ^ 2))
    (hCont : ∀ x : ℝ, 0 < x → ContinuousAt θ x)
    (hMellin : ∀ t : ℝ, HasMellin θ ((7 / 2 : ℂ) + (t : ℂ) * I) (M ((7 / 2 : ℂ) + (t : ℂ) * I))) :
    ∀ x : ℝ, 0 < x → θ x = ε * ((D / x ^ 2 : ℝ) : ℂ) * θ (D / x) := by
  have hMaj : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
  have hDom : Integrable (fun t : ℝ ↦ C_star / (12 + t ^ 2)) := by
    have hcont_dom : Continuous (fun t : ℝ ↦ C_star / (12 + t ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t ↦ by positivity)
    refine (hMaj.const_mul C_star).mono' hcont_dom.aestronglyMeasurable ?_
    refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hCs
    exact inv_anti₀ (by positivity) (by linarith)
  have hMC : MellinConvergent θ ((7 / 2 : ℝ) : ℂ) := by
    simpa using (hMellin 0).1
  have hVI : VerticalIntegrable (mellin θ) (7 / 2 : ℝ) := by
    change Integrable (fun t : ℝ ↦ mellin θ ((7 / 2 : ℝ) + (t : ℂ) * I))
    have heq : (fun t : ℝ ↦ mellin θ ((7 / 2 : ℝ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ M ((7 / 2 : ℂ) + (t : ℂ) * I) := by
      funext t
      simpa using (hMellin t).2
    rw [heq]
    have hcontM : Continuous (fun t : ℝ ↦ M ((7 / 2 : ℂ) + (t : ℂ) * I)) :=
      hM_diff.continuous.comp (by fun_prop)
    refine hDom.mono' hcontM.aestronglyMeasurable ?_
    refine Eventually.of_forall fun t ↦ ?_
    have hre1 : -(3 / 2 : ℝ) ≤ ((7 / 2 : ℂ) + (t : ℂ) * I).re := by
      simp [add_re, mul_I_re, ofReal_im]; norm_num
    have hre2 : ((7 / 2 : ℂ) + (t : ℂ) * I).re ≤ 7 / 2 := by
      simp [add_re, mul_I_re, ofReal_im]
    have him : ((7 / 2 : ℂ) + (t : ℂ) * I).im = t := by
      simp [add_im, mul_I_im, ofReal_re]
    simpa [him] using hDecay _ hre1 hre2
  have hInv : ∀ y : ℝ, 0 < y →
      θ y = (1 / (2 * Real.pi)) •
        ∫ t : ℝ, (y : ℂ) ^ (-((7 / 2 : ℂ) + (t : ℂ) * I)) * M ((7 / 2 : ℂ) + (t : ℂ) * I) := by
    intro y hy
    rw [← mellinInv_mellin_eq (7 / 2 : ℝ) θ hy hMC hVI (hCont y hy), mellinInv]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hm := (hMellin t).2
    have hcast : ((7 / 2 : ℝ) : ℂ) + (t : ℂ) * I = (7 / 2 : ℂ) + (t : ℂ) * I := by push_cast; rfl
    dsimp only
    rw [hcast, hm, smul_eq_mul]
  intro x hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  let g : ℂ → ℂ := fun s ↦ (x : ℂ) ^ (-s) * M s
  have hg_diff : Differentiable ℂ g := fun s ↦
    (differentiableAt_id.neg.const_cpow (Or.inl hx0)).mul (hM_diff s)
  let Kx : ℝ := max (x ^ (3 / 2 : ℝ)) (x ^ (-(7 / 2 : ℝ)))
  have hKx_bound : ∀ s : ℂ, -(3 / 2 : ℝ) ≤ s.re → s.re ≤ 7 / 2 → ‖(x : ℂ) ^ (-s)‖ ≤ Kx := by
    intro s hs1 hs2
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, neg_re]
    rcases le_total 1 x with hx1 | hx1
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)).trans (le_max_right _ _)
  have hg_right_int : Integrable (fun t : ℝ ↦ g ((7 / 2 : ℂ) + (t : ℂ) * I)) := by
    have hcg : Continuous (fun t : ℝ ↦ g ((7 / 2 : ℂ) + (t : ℂ) * I)) :=
      hg_diff.continuous.comp (by fun_prop)
    refine (hDom.const_mul Kx).mono' hcg.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    change ‖(x : ℂ) ^ (-((7 / 2 : ℂ) + (t : ℂ) * I)) * M ((7 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ _
    rw [norm_mul]
    have hre1 : -(3 / 2 : ℝ) ≤ ((7 / 2 : ℂ) + (t : ℂ) * I).re := by
      simp [add_re, mul_I_re, ofReal_im]; norm_num
    have hre2 : ((7 / 2 : ℂ) + (t : ℂ) * I).re ≤ 7 / 2 := by
      simp [add_re, mul_I_re, ofReal_im]
    have him : ((7 / 2 : ℂ) + (t : ℂ) * I).im = t := by
      simp [add_im, mul_I_im, ofReal_re]
    exact mul_le_mul (hKx_bound _ hre1 hre2) (by simpa [him] using hDecay _ hre1 hre2)
      (norm_nonneg _) (by dsimp [Kx]; positivity)
  have hg_left_int : Integrable (fun t : ℝ ↦ g ((-(3 / 2 : ℂ)) + (t : ℂ) * I)) := by
    have hcg : Continuous (fun t : ℝ ↦ g ((-(3 / 2 : ℂ)) + (t : ℂ) * I)) :=
      hg_diff.continuous.comp (by fun_prop)
    refine (hDom.const_mul Kx).mono' hcg.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    change ‖(x : ℂ) ^ (-((-(3 / 2 : ℂ)) + (t : ℂ) * I)) * M ((-(3 / 2 : ℂ)) + (t : ℂ) * I)‖ ≤ _
    rw [norm_mul]
    have hre1 : -(3 / 2 : ℝ) ≤ ((-(3 / 2 : ℂ)) + (t : ℂ) * I).re := by
      simp [add_re, mul_I_re, ofReal_im]
    have hre2 : ((-(3 / 2 : ℂ)) + (t : ℂ) * I).re ≤ 7 / 2 := by
      simp [add_re, mul_I_re, ofReal_im]; norm_num
    have him : ((-(3 / 2 : ℂ)) + (t : ℂ) * I).im = t := by
      simp [add_im, mul_I_im, ofReal_re]
    exact mul_le_mul (hKx_bound _ hre1 hre2) (by simpa [him] using hDecay _ hre1 hre2)
      (norm_nonneg _) (by dsimp [Kx]; positivity)
  have hshift : ∫ t : ℝ, g ((7 / 2 : ℂ) + (t : ℂ) * I) =
      ∫ t : ℝ, g ((-(3 / 2 : ℂ)) + (t : ℂ) * I) := by
    have hR := MeasureTheory.intervalIntegral_tendsto_integral hg_right_int
      tendsto_neg_atTop_atBot tendsto_id
    have hL := MeasureTheory.intervalIntegral_tendsto_integral hg_left_int
      tendsto_neg_atTop_atBot tendsto_id
    have hdiff_zero : Tendsto (fun T : ℝ ↦
        (∫ t in (-T)..T, g ((7 / 2 : ℂ) + (t : ℂ) * I)) -
          ∫ t in (-T)..T, g ((-(3 / 2 : ℂ)) + (t : ℂ) * I)) atTop (𝓝 0) := by
      have hsq0 : Tendsto (fun T : ℝ ↦ 10 * Kx * (C_star / (12 + T ^ 2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun T : ℝ ↦ (12 + T ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide)))
        simpa [div_eq_mul_inv] using (h1.const_mul C_star).const_mul (10 * Kx)
      refine squeeze_zero_norm' ?_ hsq0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
      let z0 : ℂ := (-(3 / 2 : ℂ)) + ((-T : ℝ) : ℂ) * I
      let w0 : ℂ := (7 / 2 : ℂ) + (T : ℂ) * I
      have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z0 w0
        hg_diff.differentiableOn
      have hzre : (z0.re : ℂ) = -(3 / 2 : ℂ) := by norm_num [z0]
      have hwre : (w0.re : ℂ) = (7 / 2 : ℂ) := by norm_num [w0]
      have hzreR : z0.re = -(3 / 2 : ℝ) := by norm_num [z0]
      have hwreR : w0.re = 7 / 2 := by norm_num [w0]
      have hzim : z0.im = -T := by simp [z0]
      have hwim : w0.im = T := by simp [w0]
      rw [hzreR, hwreR, hzim, hwim] at hrect
      simp only [ofReal_neg, ofReal_div, ofReal_ofNat] at hrect
      have hI_diff : I * ((∫ t in (-T)..T, g ((7 / 2 : ℂ) + (t : ℂ) * I)) -
          ∫ t in (-T)..T, g ((-(3 / 2 : ℂ)) + (t : ℂ) * I)) =
          (∫ σ in (-(3 / 2 : ℝ))..(7 / 2 : ℝ), g ((σ : ℂ) + (T : ℂ) * I)) -
            ∫ σ in (-(3 / 2 : ℝ))..(7 / 2 : ℝ), g ((σ : ℂ) + -(T : ℂ) * I) := by
        simp only [smul_eq_mul] at hrect
        linear_combination hrect
      have hnorm_eq : ‖(∫ t in (-T)..T, g ((7 / 2 : ℂ) + (t : ℂ) * I)) -
          ∫ t in (-T)..T, g ((-(3 / 2 : ℂ)) + (t : ℂ) * I)‖ =
          ‖(∫ σ in (-(3 / 2 : ℝ))..(7 / 2 : ℝ), g ((σ : ℂ) + (T : ℂ) * I)) -
            ∫ σ in (-(3 / 2 : ℝ))..(7 / 2 : ℝ), g ((σ : ℂ) + -(T : ℂ) * I)‖ := by
        have := congrArg norm hI_diff
        simpa [norm_mul, norm_I] using this
      have htop : ‖∫ σ in (-(3 / 2 : ℝ))..(7 / 2 : ℝ), g ((σ : ℂ) + (T : ℂ) * I)‖ ≤
          5 * Kx * (C_star / (12 + T ^ 2)) := by
        have hlen : |(7 / 2 : ℝ) - -(3 / 2 : ℝ)| = 5 := by norm_num
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(3 / 2 : ℝ))
          (b := 7 / 2) (C := Kx * (C_star / (12 + T ^ 2))) fun σ hσ ↦ by
            rw [uIoc_of_le (by norm_num)] at hσ
            change ‖(x : ℂ) ^ (-((σ : ℂ) + (T : ℂ) * I)) * M ((σ : ℂ) + (T : ℂ) * I)‖ ≤ _
            rw [norm_mul]
            have h1 := hKx_bound ((σ : ℂ) + (T : ℂ) * I) (by simpa using hσ.1.le) (by simpa using hσ.2)
            have h2 := hDecay ((σ : ℂ) + (T : ℂ) * I) (by simpa using hσ.1.le) (by simpa using hσ.2)
            simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at h2
            exact mul_le_mul h1 h2 (norm_nonneg _) (by dsimp [Kx]; positivity)
        rw [hlen] at hb
        linarith
      have hbot : ‖∫ σ in (-(3 / 2 : ℝ))..(7 / 2 : ℝ), g ((σ : ℂ) + -(T : ℂ) * I)‖ ≤
          5 * Kx * (C_star / (12 + T ^ 2)) := by
        have hlen : |(7 / 2 : ℝ) - -(3 / 2 : ℝ)| = 5 := by norm_num
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(3 / 2 : ℝ))
          (b := 7 / 2) (C := Kx * (C_star / (12 + T ^ 2))) fun σ hσ ↦ by
            rw [uIoc_of_le (by norm_num)] at hσ
            change ‖(x : ℂ) ^ (-((σ : ℂ) + -(T : ℂ) * I)) * M ((σ : ℂ) + -(T : ℂ) * I)‖ ≤ _
            rw [norm_mul]
            have h1 := hKx_bound ((σ : ℂ) + -(T : ℂ) * I) (by simpa using hσ.1.le) (by simpa using hσ.2)
            have h2 := hDecay ((σ : ℂ) + -(T : ℂ) * I) (by simpa using hσ.1.le) (by simpa using hσ.2)
            have him_bot : ((σ : ℂ) + -(T : ℂ) * I).im = -T := by simp
            rw [him_bot, neg_sq] at h2
            exact mul_le_mul h1 h2 (norm_nonneg _) (by dsimp [Kx]; positivity)
        rw [hlen] at hb
        linarith
      rw [hnorm_eq]
      calc
        ‖(∫ σ in (-(3 / 2 : ℝ))..(7 / 2 : ℝ), g ((σ : ℂ) + (T : ℂ) * I)) -
            ∫ σ in (-(3 / 2 : ℝ))..(7 / 2 : ℝ), g ((σ : ℂ) + -(T : ℂ) * I)‖
            ≤ ‖∫ σ in (-(3 / 2 : ℝ))..(7 / 2 : ℝ), g ((σ : ℂ) + (T : ℂ) * I)‖ +
              ‖∫ σ in (-(3 / 2 : ℝ))..(7 / 2 : ℝ), g ((σ : ℂ) + -(T : ℂ) * I)‖ := norm_sub_le _ _
        _ ≤ 5 * Kx * (C_star / (12 + T ^ 2)) + 5 * Kx * (C_star / (12 + T ^ 2)) :=
            add_le_add htop hbot
        _ = 10 * Kx * (C_star / (12 + T ^ 2)) := by ring
    have hsub := hR.sub hL
    have hzero := tendsto_nhds_unique hsub hdiff_zero
    simpa [sub_eq_zero] using hzero
  have hneg := MeasureTheory.integral_neg_eq_self (μ := volume)
    (fun t : ℝ ↦ g ((-(3 / 2 : ℂ)) + (t : ℂ) * I))
  have halg : ∀ t : ℝ, g ((-(3 / 2 : ℂ)) + ((-t : ℝ) : ℂ) * I) =
      (ε * ((D / x ^ 2 : ℝ) : ℂ)) *
        (((D / x : ℝ) : ℂ) ^ (-((7 / 2 : ℂ) + (t : ℂ) * I)) * M ((7 / 2 : ℂ) + (t : ℂ) * I)) := by
    intro t
    let s : ℂ := (-(3 / 2 : ℂ)) + ((-t : ℝ) : ℂ) * I
    let w : ℂ := (7 / 2 : ℂ) + (t : ℂ) * I
    have h2s : 2 - s = w := by dsimp [s, w]; push_cast; ring
    have hs_eq : -s = w - 2 := by dsimp [s, w]; push_cast; ring
    have hs1 : s - 1 = 1 - w := by dsimp [s, w]; push_cast; ring
    change (x : ℂ) ^ (-s) * M s = (ε * ((D / x ^ 2 : ℝ) : ℂ)) * (((D / x : ℝ) : ℂ) ^ (-w) * M w)
    rw [hFE s, h2s, hs_eq, hs1]
    have hD0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    have hDx : 0 < D / x := div_pos hD hx
    have hDx0 : ((D / x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDx.ne'
    have hc1 : (x : ℂ) ^ (w - 2) = Complex.exp (Real.log x * (w - 2)) := by
      rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le]
    have hc2 : (D : ℂ) ^ (1 - w) = Complex.exp (Real.log D * (1 - w)) := by
      rw [Complex.cpow_def_of_ne_zero hD0, ← Complex.ofReal_log hD.le]
    have hc3 : ((D / x : ℝ) : ℂ) ^ (-w) = Complex.exp ((Real.log D - Real.log x) * (-w)) := by
      rw [Complex.cpow_def_of_ne_zero hDx0, ← Complex.ofReal_log hDx.le,
        Real.log_div hD.ne' hx.ne', Complex.ofReal_sub]
    have hc4 : ((D / x ^ 2 : ℝ) : ℂ) = Complex.exp ((Real.log D : ℂ) - 2 * (Real.log x : ℂ)) := by
      have hreal : D / x ^ 2 = Real.exp (Real.log D - 2 * Real.log x) := by
        rw [Real.exp_sub, Real.exp_log hD,
          show (2 : ℝ) * Real.log x = Real.log (x ^ 2) by rw [Real.log_pow]; push_cast; rfl,
          Real.exp_log (pow_pos hx 2)]
      conv_lhs => rw [hreal]
      rw [Complex.ofReal_exp]
      push_cast; rfl
    rw [hc1, hc2, hc3, hc4]
    calc
      Complex.exp (↑(Real.log x) * (w - 2)) * (ε * Complex.exp (↑(Real.log D) * (1 - w)) * M w)
          = ε * (Complex.exp (↑(Real.log x) * (w - 2)) * Complex.exp (↑(Real.log D) * (1 - w))) * M w := by ring
      _ = ε * (Complex.exp (↑(Real.log D) - 2 * ↑(Real.log x)) *
            Complex.exp ((↑(Real.log D) - ↑(Real.log x)) * (-w))) * M w := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 3; ring
      _ = (ε * Complex.exp (↑(Real.log D) - 2 * ↑(Real.log x))) *
            (Complex.exp ((↑(Real.log D) - ↑(Real.log x)) * (-w)) * M w) := by ring
  rw [hInv x hx, hInv (D / x) (div_pos hD hx)]
  change (1 / (2 * Real.pi)) • ∫ t : ℝ, g ((7 / 2 : ℂ) + (t : ℂ) * I) = _
  rw [hshift, ← hneg]
  simp_rw [halg]
  rw [integral_const_mul, Complex.real_smul, Complex.real_smul]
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

lemma absorbed_stretched_zero {θ : ℝ → ℂ} {m : ℕ} {D A : ℝ} {ε : ℂ}
    (hD : 0 < D) (hA : 0 ≤ A)
    (hInv : ∀ x : ℝ, 0 < x → θ x = ε * ((D / x ^ 2 : ℝ) : ℂ) * θ (D / x))
    (hTop : ∀ y : ℝ, 1 ≤ y →
      ‖θ y‖ ≤ A * Real.exp (-((((m + 1 : ℕ) : ℝ) / 4) * y ^ (1 / ((m + 1 : ℕ) : ℝ))))) :
    let d : ℝ := ((m + 1 : ℕ) : ℝ)
    let c : ℝ := (d / 8) * D ^ (1 / d)
    let α : ℝ := 1 / d
    0 < c ∧ 0 < α ∧
      (fun x : ℝ ↦ θ x) =O[𝓝[>] 0] (fun x : ℝ ↦ Real.exp (-c * x ^ (-α))) := by
  intro d c α
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  refine ⟨hc, hα, ?_⟩
  let B : ℝ := (((2 * (m + 1) : ℕ) : ℝ) / (d / 8)) ^ (2 * (m + 1))
  refine IsBigO.of_bound (‖ε‖ * D⁻¹ * A * B) ?_
  filter_upwards [Ioo_mem_nhdsGT hD] with x hx
  have hx0 : 0 < x := hx.1
  have hxD : x < D := hx.2
  have hy1 : 1 ≤ D / x := (one_le_div hx0).mpr hxD.le
  have hy_pos : 0 < D / x := div_pos hD hx0
  have hθy := hTop (D / x) hy1
  let z : ℝ := (D / x) ^ (1 / d)
  have hz_pow : z ^ (2 * (m + 1)) = (D / x) ^ 2 := by
    dsimp [z]
    rw [← Real.rpow_natCast _ (2 * (m + 1)), ← Real.rpow_mul hy_pos.le]
    have hexp : (1 / d) * ((2 * (m + 1) : ℕ) : ℝ) = 2 := by
      dsimp [d]; push_cast; field_simp [hd.ne']
    rw [hexp, Real.rpow_two]
  have hpoly_exp : (D / x) ^ 2 * Real.exp (-((d / 8) * z)) ≤ B := by
    rw [← hz_pow]
    exact pow_mul_exp_neg_le (2 * (m + 1)) (by dsimp [z]; positivity) (by positivity)
  have hexp_split : Real.exp (-((d / 4) * z)) =
      Real.exp (-((d / 8) * z)) * Real.exp (-c * x ^ (-α)) := by
    rw [← Real.exp_add]
    congr 1
    have hz_eq : z = D ^ (1 / d) * x ^ (-α) := by
      dsimp [z, α]
      rw [div_eq_mul_inv, Real.mul_rpow hD.le (inv_nonneg.mpr hx0.le),
        Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]
    rw [hz_eq]
    dsimp [c]; ring
  have hDx2 : ‖((D / x ^ 2 : ℝ) : ℂ)‖ = D⁻¹ * (D / x) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hD (pow_pos hx0 2))]
    field_simp [hD.ne', hx0.ne']
  rw [hInv x hx0, norm_mul, norm_mul, hDx2, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    ‖ε‖ * (D⁻¹ * (D / x) ^ 2) * ‖θ (D / x)‖
        ≤ ‖ε‖ * (D⁻¹ * (D / x) ^ 2) * (A * Real.exp (-((d / 4) * z))) :=
          mul_le_mul_of_nonneg_left hθy (by positivity)
    _ = ‖ε‖ * D⁻¹ * A * ((D / x) ^ 2 * Real.exp (-((d / 8) * z))) *
          Real.exp (-c * x ^ (-α)) := by rw [hexp_split]; ring
    _ ≤ ‖ε‖ * D⁻¹ * A * B * Real.exp (-c * x ^ (-α)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpoly_exp (by positivity)) (Real.exp_pos _).le

lemma glue_completed_decay {d : ℕ} (hd1 : 1 ≤ d)
    {L₁ : ℂ → ℂ} {ρ B D : ℝ} {ε : ℂ}
    (hL_an : ∀ z : ℂ, AnalyticAt ℂ L₁ z)
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hD : 0 < D)
    (hL_ord : ∀ s : ℂ, ‖L₁ s‖ ≤ Real.exp (B * (1 + ‖s‖) ^ ρ))
    {B_L : ℝ} (hBL : 0 ≤ B_L)
    (hL_seven : ∀ t : ℝ, ‖L₁ ((7 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ B_L)
    (hFE_strip : ∀ s : ℂ, 0 < s.re → s.re < 2 →
      Complex.Gamma s ^ d * L₁ s =
        ε * (D : ℂ) ^ (s - 1) * Complex.Gamma (2 - s) ^ d * L₁ (2 - s)) :
    ∃ (M : ℂ → ℂ) (C_star : ℝ),
      Differentiable ℂ M ∧ 0 ≤ C_star ∧
      (∀ s : ℂ, 0 < s.re → M s = Complex.Gamma s ^ d * L₁ s) ∧
      (∀ s : ℂ, M s = ε * (D : ℂ) ^ (s - 1) * M (2 - s)) ∧
      (∀ s : ℂ, -(3 / 2 : ℝ) ≤ s.re → s.re ≤ 7 / 2 → ‖M s‖ ≤ C_star / (12 + s.im ^ 2)) := by
  have hD0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  let M : ℂ → ℂ := fun s ↦
    if 1 ≤ s.re then Complex.Gamma s ^ d * L₁ s
    else ε * (D : ℂ) ^ (s - 1) * Complex.Gamma (2 - s) ^ d * L₁ (2 - s)
  have hM_right : ∀ s : ℂ, 0 < s.re → M s = Complex.Gamma s ^ d * L₁ s := by
    intro s hs0; dsimp [M]; split_ifs with h1s
    · rfl
    · exact (hFE_strip s hs0 (by linarith)).symm
  have hM_left : ∀ s : ℂ, s.re < 2 →
      M s = ε * (D : ℂ) ^ (s - 1) * Complex.Gamma (2 - s) ^ d * L₁ (2 - s) := by
    intro s hs2; dsimp [M]; split_ifs with h1s
    · exact hFE_strip s (by linarith) hs2
    · rfl
  have hM_diff : Differentiable ℂ M := by
    intro z
    by_cases hz : 0 < z.re
    · have hev : M =ᶠ[𝓝 z] fun s ↦ Complex.Gamma s ^ d * L₁ s := by
        filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds hz] with s hs
        exact hM_right s hs
      have hGd : DifferentiableAt ℂ (fun s ↦ Complex.Gamma s ^ d * L₁ s) z := by
        refine ((Complex.differentiableAt_Gamma z fun k ↦ ?_).pow d).mul (hL_an z).differentiableAt
        intro hk; have := congrArg Complex.re hk; simp at this
        linarith [Nat.cast_nonneg (α := ℝ) k]
      exact hGd.congr_of_eventuallyEq hev
    · have hz2 : z.re < 2 := by linarith
      have hev : M =ᶠ[𝓝 z] fun s ↦
          ε * (D : ℂ) ^ (s - 1) * Complex.Gamma (2 - s) ^ d * L₁ (2 - s) := by
        filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hz2] with s hs
        exact hM_left s hs
      have h1d : DifferentiableAt ℂ (fun s : ℂ ↦ ε * (D : ℂ) ^ (s - 1)) z :=
        differentiableAt_const _ |>.mul ((differentiableAt_id.sub_const 1).const_cpow (Or.inl hD0))
      have h2d : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (2 - s) ^ d) z := by
        refine ((Complex.differentiableAt_Gamma (2 - z) fun k ↦ ?_).comp z
          (differentiableAt_const _ |>.sub differentiableAt_id)).pow d
        intro hk; have := congrArg Complex.re hk; simp at this
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have h3d : DifferentiableAt ℂ (fun s : ℂ ↦ L₁ (2 - s)) z :=
        (hL_an (2 - z)).differentiableAt.comp z (differentiableAt_const _ |>.sub differentiableAt_id)
      exact ((h1d.mul h2d).mul h3d).congr_of_eventuallyEq hev
  have hFE_all : ∀ s : ℂ, M s = ε * (D : ℂ) ^ (s - 1) * M (2 - s) := by
    let R : ℂ → ℂ := fun s ↦ ε * (D : ℂ) ^ (s - 1) * M (2 - s)
    have hR_diff : Differentiable ℂ R := fun z ↦
      ((differentiableAt_const _ |>.mul
        ((differentiableAt_id.sub_const 1).const_cpow (Or.inl hD0))).mul
        (hM_diff.differentiableAt.comp z (differentiableAt_const _ |>.sub differentiableAt_id)))
    have hM_an : AnalyticOnNhd ℂ M univ :=
      DifferentiableOn.analyticOnNhd hM_diff.differentiableOn isOpen_univ
    have hR_an : AnalyticOnNhd ℂ R univ :=
      DifferentiableOn.analyticOnNhd hR_diff.differentiableOn isOpen_univ
    have hopen : IsOpen {s : ℂ | 1 / 2 < s.re ∧ s.re < 3 / 2} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    have hev : M =ᶠ[𝓝 (1 : ℂ)] R := by
      filter_upwards [hopen.mem_nhds ⟨by norm_num, by norm_num⟩] with s hs
      dsimp [R]
      rw [hM_left s (by linarith [hs.2]), hM_right (2 - s) (by simp; linarith [hs.1])]
      ring
    intro s
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hM_an hR_an
      isPreconnected_univ (mem_univ (1 : ℂ)) hev (mem_univ s)
  let b_r : ℝ := (d : ℝ) * (Real.pi / 2)
  have hbr_pos : 0 < b_r := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    dsimp [b_r]; positivity
  let K_r : ℝ := (((3 * d + 2 : ℕ) : ℝ) / b_r) ^ (3 * d + 2)
  let A_right : ℝ := 81 * B_L * Real.sqrt (2 * Real.pi) ^ d * Real.exp (3 * b_r) * K_r
  have hAr_nonneg : 0 ≤ A_right := by dsimp [A_right, K_r]; positivity
  have hRight : ∀ t : ℝ,
      ‖(((7 / 2 : ℂ) + (t : ℂ) * I) + 5) ^ 2 * M ((7 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ A_right := by
    intro t
    let s : ℂ := (7 / 2 : ℂ) + (t : ℂ) * I
    have hs_re : s.re = 7 / 2 := by simp [s, add_re, ofReal_im]
    have hM_eq : M s = Complex.Gamma s ^ d * L₁ s := hM_right s (by linarith)
    have hLs_le : ‖L₁ s‖ ≤ B_L := hL_seven t
    have hs5 : ‖s + 5‖ ≤ 9 * (3 + |t|) := by
      rw [show s + 5 = (17 / 2 : ℂ) + (t : ℂ) * I by dsimp [s]; ring]
      calc ‖(17 / 2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(17 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = 17 / 2 + |t| := by simp [Complex.norm_real]
        _ ≤ 9 * (3 + |t|) := by linarith [abs_nonneg t]
    have hs5_sq : ‖(s + 5) ^ 2‖ ≤ 81 * (3 + |t|) ^ 2 := by
      rw [norm_pow]
      calc ‖s + 5‖ ^ 2 ≤ (9 * (3 + |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs5 2
        _ = 81 * (3 + |t|) ^ 2 := by ring
    have hgam := norm_gamma_seven_halves_add_I_mul t
    have hgam_d : ‖Complex.Gamma s ^ d‖ ≤
        Real.sqrt (2 * Real.pi) ^ d * (3 + |t|) ^ (3 * d) * Real.exp (-(b_r * |t|)) := by
      rw [norm_pow]
      calc ‖Complex.Gamma s‖ ^ d
          ≤ ((3 + |t|) ^ 3 * Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|)) ^ d :=
            pow_le_pow_left₀ (norm_nonneg _) hgam d
        _ = Real.sqrt (2 * Real.pi) ^ d * ((3 + |t|) ^ 3) ^ d *
              Real.exp (-(Real.pi / 2) * |t|) ^ d := by rw [mul_pow, mul_pow]; ring
        _ = Real.sqrt (2 * Real.pi) ^ d * (3 + |t|) ^ (3 * d) * Real.exp (-(b_r * |t|)) := by
            rw [← pow_mul, ← Real.exp_nat_mul]; congr 2; dsimp [b_r]; ring
    have hpoly : (3 + |t|) ^ (3 * d + 2) * Real.exp (-(b_r * |t|)) ≤
        Real.exp (3 * b_r) * K_r := by
      have hp := pow_mul_exp_neg_le (3 * d + 2) (z := 3 + |t|) (b := b_r) (by positivity) hbr_pos
      have hmul := mul_le_mul_of_nonneg_left hp (Real.exp_pos (3 * b_r)).le
      have hexp : Real.exp (3 * b_r) *
          ((3 + |t|) ^ (3 * d + 2) * Real.exp (-(b_r * (3 + |t|)))) =
          (3 + |t|) ^ (3 * d + 2) * Real.exp (-(b_r * |t|)) := by
        calc
          Real.exp (3 * b_r) * ((3 + |t|) ^ (3 * d + 2) * Real.exp (-(b_r * (3 + |t|))))
              = (3 + |t|) ^ (3 * d + 2) * (Real.exp (3 * b_r) * Real.exp (-(b_r * (3 + |t|)))) := by ring
          _ = (3 + |t|) ^ (3 * d + 2) * Real.exp (-(b_r * |t|)) := by
              rw [← Real.exp_add]; congr 2; ring
      rwa [hexp] at hmul
    change ‖(s + 5) ^ 2 * M s‖ ≤ A_right
    rw [hM_eq, norm_mul, norm_mul]
    calc
      ‖(s + 5) ^ 2‖ * (‖Complex.Gamma s ^ d‖ * ‖L₁ s‖)
          ≤ (81 * (3 + |t|) ^ 2) *
              ((Real.sqrt (2 * Real.pi) ^ d * (3 + |t|) ^ (3 * d) * Real.exp (-(b_r * |t|))) * B_L) :=
            mul_le_mul hs5_sq (mul_le_mul hgam_d hLs_le (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
      _ = 81 * B_L * Real.sqrt (2 * Real.pi) ^ d *
            ((3 + |t|) ^ (3 * d + 2) * Real.exp (-(b_r * |t|))) := by rw [pow_add]; ring
      _ ≤ 81 * B_L * Real.sqrt (2 * Real.pi) ^ d * (Real.exp (3 * b_r) * K_r) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = A_right := by dsimp [A_right]; ring
  obtain ⟨C_G, hCG1, hCG⟩ := exists_bound_real_gamma_strip
  have hCG0 : 0 ≤ C_G := by linarith
  let ρ' : ℝ := max ρ 1
  have hρ'_pos : 0 < ρ' := lt_max_of_lt_right zero_lt_one
  have hρ'_ge1 : 1 ≤ ρ' := le_max_right ρ 1
  have hρ'_geρ : ρ ≤ ρ' := le_max_left ρ 1
  let D_max : ℝ := max (D ^ (-(5 / 2 : ℝ))) (D ^ (-(1 / 2 : ℝ)))
  let K_mid : ℝ := max 1 (‖ε‖ * D_max) * C_G ^ d
  have hKmid_nn : 0 ≤ K_mid :=
    mul_nonneg (zero_le_one.trans (le_max_left 1 (‖ε‖ * D_max))) (pow_nonneg hCG0 d)
  let A_mid : ℝ := 324 * K_mid
  let B_mid : ℝ := B * (7 : ℝ) ^ ρ + 1
  have hMid : ∀ s : ℂ, -(3 / 2 : ℝ) ≤ s.re → s.re ≤ 7 / 2 →
      ‖(s + 5) ^ 2 * M s‖ ≤ A_mid * Real.exp (B_mid * (1 + |s.im|) ^ ρ') := by
    intro s hs1 hs2
    have habs_re : |s.re| ≤ 7 / 2 := abs_le.mpr ⟨by linarith, hs2⟩
    have hns : ‖s‖ ≤ 4 + |s.im| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      linarith
    have hns5 : ‖s + 5‖ ≤ 9 * (1 + |s.im|) := by
      have h1 : ‖s + 5‖ ≤ ‖s‖ + ‖(5 : ℂ)‖ := norm_add_le _ _
      rw [Complex.norm_ofNat] at h1
      linarith [abs_nonneg s.im]
    have hsq_exp : (1 + |s.im|) ^ 2 ≤ 4 * Real.exp ((1 + |s.im|) ^ ρ') := by
      have h2 := pow_mul_exp_neg_le 2 (z := 1 + |s.im|) (b := 1) (by positivity) zero_lt_one
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (1 * (1 + |s.im|))).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
      norm_num at hmul
      have hr1 : (1 + |s.im|) ≤ (1 + |s.im|) ^ ρ' := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) hρ'_ge1
      exact hmul.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr1) (by norm_num))
    have hMs_bound : ‖M s‖ ≤ K_mid * Real.exp ((B * (7 : ℝ) ^ ρ) * (1 + |s.im|) ^ ρ') := by
      by_cases hhalf : 1 / 2 ≤ s.re
      · rw [hM_right s (by linarith), norm_mul, norm_pow]
        have hg_le : ‖Complex.Gamma s‖ ≤ C_G :=
          (norm_gamma_le_real_gamma (by linarith)).trans (hCG s.re hhalf hs2)
        have h1s_le : 1 + ‖s‖ ≤ 7 * (1 + |s.im|) := by linarith [abs_nonneg s.im]
        have hrpow1 : (1 + ‖s‖) ^ ρ ≤ (7 : ℝ) ^ ρ * (1 + |s.im|) ^ ρ' := by
          calc (1 + ‖s‖) ^ ρ ≤ (7 * (1 + |s.im|)) ^ ρ :=
                Real.rpow_le_rpow (by positivity) h1s_le hρ.le
            _ = (7 : ℝ) ^ ρ * (1 + |s.im|) ^ ρ :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ (7 : ℝ) ^ ρ * (1 + |s.im|) ^ ρ' :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) hρ'_geρ)
                  (by positivity)
        have hL_le : ‖L₁ s‖ ≤ Real.exp ((B * (7 : ℝ) ^ ρ) * (1 + |s.im|) ^ ρ') :=
          (hL_ord s).trans (Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left hrpow1 hB
            linarith))
        calc ‖Complex.Gamma s‖ ^ d * ‖L₁ s‖
            ≤ C_G ^ d * Real.exp ((B * (7 : ℝ) ^ ρ) * (1 + |s.im|) ^ ρ') :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg_le d) hL_le
                (norm_nonneg _) (by positivity)
          _ ≤ K_mid * Real.exp ((B * (7 : ℝ) ^ ρ) * (1 + |s.im|) ^ ρ') :=
              mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_left (pow_nonneg hCG0 d) (le_max_left _ _))
                (Real.exp_pos _).le
      · have hhalf' : s.re < 1 / 2 := not_le.mp hhalf
        rw [hM_left s (by linarith), norm_mul, norm_mul, norm_mul, norm_pow]
        have h2re1 : 1 / 2 ≤ (2 - s).re := by simp; linarith
        have h2re2 : (2 - s).re ≤ 7 / 2 := by simp; linarith
        have hg_le : ‖Complex.Gamma (2 - s)‖ ≤ C_G :=
          (norm_gamma_le_real_gamma (by linarith)).trans (hCG (2 - s).re h2re1 h2re2)
        have hD_le : ‖(D : ℂ) ^ (s - 1)‖ ≤ D_max := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hD]
          have hsub1 : -(5 / 2 : ℝ) ≤ (s - 1).re := by simp; linarith
          have hsub2 : (s - 1).re ≤ -(1 / 2 : ℝ) := by simp; linarith
          rcases le_total 1 D with hD1 | hD1
          · exact (Real.rpow_le_rpow_of_exponent_le hD1 hsub2).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_exponent_ge hD hD1 hsub1).trans (le_max_left _ _)
        have h1s_le : 1 + ‖2 - s‖ ≤ 7 * (1 + |s.im|) := by
          have : ‖2 - s‖ ≤ ‖(2 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
          rw [Complex.norm_ofNat] at this
          linarith [abs_nonneg s.im]
        have hrpow1 : (1 + ‖2 - s‖) ^ ρ ≤ (7 : ℝ) ^ ρ * (1 + |s.im|) ^ ρ' := by
          calc (1 + ‖2 - s‖) ^ ρ ≤ (7 * (1 + |s.im|)) ^ ρ :=
                Real.rpow_le_rpow (by positivity) h1s_le hρ.le
            _ = (7 : ℝ) ^ ρ * (1 + |s.im|) ^ ρ :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ (7 : ℝ) ^ ρ * (1 + |s.im|) ^ ρ' :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) hρ'_geρ)
                  (by positivity)
        have hL_le : ‖L₁ (2 - s)‖ ≤ Real.exp ((B * (7 : ℝ) ^ ρ) * (1 + |s.im|) ^ ρ') :=
          (hL_ord (2 - s)).trans (Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left hrpow1 hB
            linarith))
        calc ‖ε‖ * ‖(D : ℂ) ^ (s - 1)‖ * ‖Complex.Gamma (2 - s)‖ ^ d * ‖L₁ (2 - s)‖
            ≤ (‖ε‖ * D_max) * C_G ^ d * Real.exp ((B * (7 : ℝ) ^ ρ) * (1 + |s.im|) ^ ρ') := by
              have hA1 : ‖ε‖ * ‖(D : ℂ) ^ (s - 1)‖ ≤ ‖ε‖ * D_max :=
                mul_le_mul_of_nonneg_left hD_le (norm_nonneg _)
              have hA2 : ‖Complex.Gamma (2 - s)‖ ^ d ≤ C_G ^ d :=
                pow_le_pow_left₀ (norm_nonneg _) hg_le d
              exact mul_le_mul (mul_le_mul hA1 hA2 (pow_nonneg (norm_nonneg _) d)
                (mul_nonneg (norm_nonneg _) (lt_max_of_lt_left (Real.rpow_pos_of_pos hD _)).le))
                hL_le (norm_nonneg _) (by positivity)
          _ ≤ K_mid * Real.exp ((B * (7 : ℝ) ^ ρ) * (1 + |s.im|) ^ ρ') :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hCG0 d))
                (Real.exp_pos _).le
    rw [norm_mul, norm_pow]
    calc ‖s + 5‖ ^ 2 * ‖M s‖
        ≤ (9 * (1 + |s.im|)) ^ 2 *
            (K_mid * Real.exp ((B * (7 : ℝ) ^ ρ) * (1 + |s.im|) ^ ρ')) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hns5 2) hMs_bound
            (norm_nonneg _) (by positivity)
      _ = 81 * K_mid * (1 + |s.im|) ^ 2 *
            Real.exp ((B * (7 : ℝ) ^ ρ) * (1 + |s.im|) ^ ρ') := by ring
      _ ≤ 81 * K_mid * (4 * Real.exp ((1 + |s.im|) ^ ρ')) *
            Real.exp ((B * (7 : ℝ) ^ ρ) * (1 + |s.im|) ^ ρ') :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_exp (mul_nonneg (by norm_num) hKmid_nn))
            (Real.exp_pos _).le
      _ = A_mid * Real.exp (B_mid * (1 + |s.im|) ^ ρ') := by
          dsimp [A_mid, B_mid]
          rw [mul_assoc _ _ (Real.exp _), mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
          ring_nf
  obtain ⟨C_star, hCs, hDecay⟩ := strip_quadratic_decay hM_diff hD hFE_all hAr_nonneg hRight
    (mul_nonneg (by norm_num) hKmid_nn) (by dsimp [B_mid]; positivity) hρ'_pos hMid
  exact ⟨M, C_star, hM_diff, hCs, hM_right, hFE_all, hDecay⟩

/-- Hasse-Weil analytic continuation of finite order for elliptic curves over number fields
of degree at least 3 (Tate 1966, p. 416; Gross 2011, Conjecture 2.7). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    ∃ (L : ℂ → ℂ) (ρ B : ℝ),
      HasseWeil.HasAnalyticContinuation E L ∧ 0 < ρ ∧ 0 ≤ B ∧
      ∀ s : ℂ, ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖) ^ ρ)

/-- Hasse-Weil completed functional equation for elliptic curves over number fields
of degree at least 3 (Tate 1966, p. 416; Gross 2011, Conjecture 2.7). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    ∃ (L : ℂ → ℂ) (D : ℝ) (ε : ℂ),
      HasseWeil.HasAnalyticContinuation E L ∧ 0 < D ∧
      ∀ s : ℂ, 0 < s.re → s.re < 2 →
        Complex.Gamma s ^ d * L s =
          ε * (D : ℂ) ^ (s - 1) * Complex.Gamma (2 - s) ^ d * L (2 - s)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 K _ _ _ E _ hd3
  dsimp only
  have hm : 1 ≤ Module.finrank ℚ K - 1 := by omega
  have hmd : (Module.finrank ℚ K - 1) + 1 = Module.finrank ℚ K := by omega
  obtain ⟨L₁, ρ, B, hL₁, hρ, hB, hL₁_ord⟩ := h1 K E hd3
  obtain ⟨L₂, D, ε, hL₂, hD, hFE_strip⟩ := h2 K E hd3
  have hL_eq : L₂ = L₁ := by
    funext z
    have hev : L₂ =ᶠ[𝓝 (2 : ℂ)] L₁ := by
      filter_upwards [(Complex.isOpen_re_gt (3 / 2)).mem_nhds (by norm_num)] with s hs
      exact (hL₂.2 s hs).trans (hL₁.2 s hs).symm
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun w _ ↦ hL₂.1 w) (fun w _ ↦ hL₁.1 w) isPreconnected_univ (mem_univ (2 : ℂ)) hev
      (mem_univ z)
  rw [hL_eq] at hFE_strip
  have hsum3 := lFunction_summable_three K E
  have hBL_nn : 0 ≤ ∑' n : ℕ, ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 :=
    tsum_nonneg fun _ ↦ by positivity
  have hL_seven : ∀ t : ℝ, ‖L₁ ((7 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      ∑' n : ℕ, ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 := by
    intro t
    have hs_re : ((7 / 2 : ℂ) + (t : ℂ) * I).re = 7 / 2 := by simp [add_re, ofReal_im]
    rw [hL₁.2 _ (by linarith)]
    exact (lSeriesSummable_and_bound_of_three_le_re E (by linarith)).2
  obtain ⟨M, C_star, hM_diff, hCs, hM_right, hFE_all, hDecay⟩ :=
    glue_completed_decay (d := Module.finrank ℚ K) (by omega) hL₁.1 hρ hB hD hL₁_ord
      hBL_nn hL_seven hFE_strip
  have ha0 : (fun n : ℕ ↦ (E.LFunction n : ℂ)) 0 = 0 := by
    change ((E.LFunction 0 : ℤ) : ℂ) = 0
    rw [ArithmeticFunction.map_zero, Int.cast_zero]
  have hθ_cont := fun x (hx : 0 < x) ↦
    theta_continuousAt (a := fun n : ℕ ↦ (E.LFunction n : ℂ)) ha0 hsum3 hm hx
  have hθ_mellin : ∀ t : ℝ, HasMellin
      (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) *
        ((∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
          Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ))
      ((7 / 2 : ℂ) + (t : ℂ) * I) (M ((7 / 2 : ℂ) + (t : ℂ) * I)) := by
    intro t
    let s : ℂ := (7 / 2 : ℂ) + (t : ℂ) * I
    have hs_re : s.re = 7 / 2 := by simp [s, add_re, ofReal_im]
    have hWk := hasMellin_kernel_multidim (Module.finrank ℚ K - 1) (s := s) (by linarith)
    rw [hmd] at hWk
    have hLS := (lSeriesSummable_and_bound_of_three_le_re E (s := s) (by linarith)).1
    have hM_tsum := hasMellin_tsum_unit ha0 hWk hLS
    have hM_val : M s = Complex.Gamma s ^ Module.finrank ℚ K *
        LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s := by
      rw [hM_right s (by linarith), hL₁.2 s (by linarith)]
      rfl
    rw [hM_val]
    exact hM_tsum
  have hθ_inv := mellin_contour_inversion hM_diff hD hFE_all hCs hDecay hθ_cont hθ_mellin
  obtain ⟨A_top, hAtop, hθ_top⟩ := theta_stretched_atTop (a := fun n : ℕ ↦ (E.LFunction n : ℂ))
    ha0 hsum3 hm
  obtain ⟨hc, hα, hBigO⟩ := absorbed_stretched_zero (m := Module.finrank ℚ K - 1)
    hD hAtop hθ_inv hθ_top
  rw [hmd] at hc hα hBigO
  refine ⟨0, Fin.elim0, Fin.elim0,
    (Module.finrank ℚ K : ℝ) / 8 * D ^ (1 / (Module.finrank ℚ K : ℝ)),
    1 / (Module.finrank ℚ K : ℝ), fun j ↦ Fin.elim0 j, hc, hα, ?_⟩
  refine hBigO.congr' ?_ EventuallyEq.rfl
  filter_upwards with x
  simp

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H2_R1
