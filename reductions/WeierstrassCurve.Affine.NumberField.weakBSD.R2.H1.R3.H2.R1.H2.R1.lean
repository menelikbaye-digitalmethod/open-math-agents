import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.Tactic

/-!
The two local inputs are a Hasse-type coefficient bound and identification of the
residue cardinal with the ideal norm. Above the line Re s = 3/2 the norm of each
Euler factor in the weighted absolute-sum norm is at most 1 + 8 q^(1/2 - Re s).
The class number formula supplies summability of these excesses. Uniform bounds
on the finite products pass to the coefficientwise stabilized Euler product.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1

open Filter LSeries ArithmeticFunction
open scoped BigOperators Topology

lemma norm_lseries_mul (s : ℂ) (f g : ArithmeticFunction ℂ)
    (hf : Summable (fun n ↦ ‖term f s n‖)) (hg : Summable (fun n ↦ ‖term g s n‖)) :
    Summable (fun n ↦ ‖term (f * g : ArithmeticFunction ℂ) s n‖) ∧
    (∑' n, ‖term (f * g : ArithmeticFunction ℂ) s n‖) ≤
      (∑' n, ‖term f s n‖) * (∑' n, ‖term g s n‖) := by
  let p : ℕ × ℕ → ℕ := fun ab ↦ ab.1 * ab.2
  have hprod := hf.mul_norm hg
  have hprod' : Summable (fun ab : ℕ × ℕ ↦ ‖term f s ab.1‖ * ‖term g s ab.2‖) := by
    simpa only [norm_mul] using hprod
  have hsum := (hf.hasSum.mul hg.hasSum hprod').tsum_fiberwise p
  have hle (n : ℕ) : ‖term (f * g : ArithmeticFunction ℂ) s n‖ ≤
      ∑' ab : (p ⁻¹' {n}), ‖term f s ab.1.1‖ * ‖term g s ab.1.2‖ := by
    rw [← ArithmeticFunction.coe_mul, LSeries.term_convolution']
    change ‖∑' ab : (p ⁻¹' {n}), term f s ab.1.1 * term g s ab.1.2‖ ≤ _
    have hsFiber : Summable (fun ab : (p ⁻¹' {n}) ↦ ‖term f s ab.1.1 * term g s ab.1.2‖) :=
      hprod.comp_injective Subtype.val_injective
    simpa only [norm_mul] using norm_tsum_le_tsum_norm hsFiber
  have hs := hsum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hsum.summable).trans ?_⟩
  exact hsum.tsum_eq.le

lemma term_arith_one (s : ℂ) (n : ℕ) : term (1 : ArithmeticFunction ℂ) s n =
    if n = 1 then 1 else 0 := by
  by_cases h : n = 0
  · subst n
    simp
  · simp only [term_of_ne_zero h, ArithmeticFunction.one_apply]
    split_ifs with hn
    · subst n
      simp
    · simp

lemma summable_of_stable_products {ι : Type*} (f : ι → ArithmeticFunction ℂ)
    (g : ArithmeticFunction ℂ) (s : ℂ)
    (hstable : ∀ n : ℕ, ∀ᶠ t : Finset ι in atTop, (∏ i ∈ t, f i) n = g n)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hbs : Summable b)
    (hf : ∀ i, Summable (fun n ↦ ‖term (f i) s n‖))
    (hbound : ∀ i, (∑' n, ‖term (f i) s n‖) ≤ 1 + b i) :
    LSeriesSummable g s := by
  classical
  have hfin (t : Finset ι) : Summable (fun n ↦ ‖term (∏ i ∈ t, f i : ArithmeticFunction ℂ) s n‖) ∧
      (∑' n, ‖term (∏ i ∈ t, f i : ArithmeticFunction ℂ) s n‖) ≤
        Real.exp (∑ i ∈ t, b i) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Real.exp_zero, term_arith_one, apply_ite,
        norm_one, norm_zero]
      refine ⟨summable_of_ne_finset_zero (s := {1}) (by simp), ?_⟩
      rw [tsum_eq_single 1] <;> simp +contextual
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add]
      obtain ⟨hs, ht⟩ := norm_lseries_mul s (f i) _ (hf i) ih.1
      refine ⟨hs, ht.trans ?_⟩
      apply mul_le_mul ((hbound i).trans (by simpa [add_comm] using Real.add_one_le_exp (b i))) ih.2
      · exact tsum_nonneg (fun _ ↦ norm_nonneg _)
      · positivity
  apply Summable.of_norm
  refine summable_of_sum_le (fun n ↦ norm_nonneg _) (c := Real.exp (∑' i, b i)) fun u ↦ ?_
  have he := (Finset.eventually_all u).2 fun n _ ↦ hstable n
  obtain ⟨t, ht⟩ := he.exists
  calc
    ∑ n ∈ u, ‖term g s n‖ = ∑ n ∈ u, ‖term (∏ i ∈ t, f i : ArithmeticFunction ℂ) s n‖ := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [LSeries.term, ht n hn]
    _ ≤ (∑' n, ‖term (∏ i ∈ t, f i : ArithmeticFunction ℂ) s n‖) :=
      (hfin t).1.sum_le_tsum u (fun _ _ ↦ norm_nonneg _)
    _ ≤ Real.exp (∑ i ∈ t, b i) := (hfin t).2
    _ ≤ Real.exp (∑' i, b i) := Real.exp_le_exp.mpr (hbs.sum_le_tsum t fun i _ ↦ hb i)

lemma succ_linear_le_pow (k : ℕ) : (k : ℝ) + 2 ≤ 2 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ, ← mul_assoc]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

lemma local_norm_series (q : ℕ) (hq : 1 < q) (F : PowerSeries ℂ)
    (h₀ : F.constantCoeff = 1)
    (hF : ∀ k : ℕ, ‖PowerSeries.coeff k F‖ ≤ ((k : ℝ) + 1) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ k)
    (x : ℝ) (hx : 3 / 2 < x) :
    Summable (fun n ↦ ‖term (ofPowerSeries q F) x n‖) ∧
    (∑' n, ‖term (ofPowerSeries q F) x n‖) ≤ 1 + 8 * (q : ℝ) ^ (1 / 2 - x) := by
  classical
  let u : ℕ → ℝ := fun n ↦ ‖term (ofPowerSeries q F) x n‖
  let a : ℕ → ℝ := fun k ↦ u (q ^ k)
  let r : ℝ := (q : ℝ) ^ (1 / 2 - x)
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hqR2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : r ≤ 1 / 2 := calc
    r ≤ (q : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hqR.le (by linarith)
    _ ≤ 1 / 2 := by
      rw [Real.rpow_neg_one]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hqR2
  have ha (k : ℕ) : a k ≤ ((k : ℝ) + 1) * r ^ k := by
    dsimp only [a, u]
    rw [norm_term_eq, if_neg (pow_ne_zero _ (by omega)), ofPowerSeries_apply_pow hq,
      Complex.ofReal_re, Nat.cast_pow]
    calc
      _ ≤ (((k : ℝ) + 1) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ k) / ((q : ℝ) ^ k) ^ x :=
        div_le_div_of_nonneg_right (hF k) (by positivity)
      _ = _ := by
        rw [show r = _ from Real.rpow_sub hqpos _ _, div_pow, mul_div_assoc,
          ← Real.rpow_natCast_mul hqpos.le k x, ← Real.rpow_mul_natCast hqpos.le x k,
          mul_comm (k : ℝ) x]
  have ha0 : a 0 = 1 := by simp [a, u, ofPowerSeries_apply_one, h₀]
  have ht (k : ℕ) : a (k + 1) ≤ (2 * r) * (3 / 4 : ℝ) ^ k := calc
    _ ≤ ((k : ℝ) + 2) * r ^ (k + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using ha (k + 1)
    _ ≤ (2 * (3 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k * r := by
      rw [pow_succ, ← mul_assoc]
      gcongr
      exact succ_linear_le_pow k
    _ = _ := by rw [mul_assoc 2, ← mul_pow]; ring_nf
  have hgeom : HasSum (fun k : ℕ ↦ (2 * r) * (3 / 4 : ℝ) ^ k) (8 * r) := by
    have h := (hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 * r)
    have he : (2 * r) * (1 - (3 / 4 : ℝ))⁻¹ = 8 * r := by norm_num; ring
    exact he ▸ h
  have htail : Summable (fun k ↦ a (k + 1)) := hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ht
  have hA : Summable a := (summable_nat_add_iff 1).1 htail
  have hu : HasSum u (∑' k, a k) := by
    apply ((Nat.pow_right_injective hq).hasSum_iff (f := u) ?_).1 hA.hasSum
    rintro n hn
    change ‖term (ofPowerSeries q F) x n‖ = 0
    simp only [LSeries.term, ofPowerSeries_apply hq]
    rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hn)]
    simp
  refine ⟨hu.summable, ?_⟩
  change (∑' n, u n) ≤ 1 + 8 * r
  rw [hu.tsum_eq, hA.tsum_eq_zero_add, ha0]
  exact add_le_add_right ((htail.tsum_le_tsum ht hgeom.summable).trans_eq hgeom.tsum_eq) _

open NumberField IsDedekindDomain

lemma summable_dedekind_weights (K : Type*) [Field K] [NumberField K] (x : ℝ) (hx : 1 < x) :
    Summable (fun p : HeightOneSpectrum (𝓞 K) ↦ (p.asIdeal.absNorm : ℝ) ^ (-x)) := by
  classical
  have hlimit := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hres : (↑(NumberField.dedekindZeta_residue K) : ℂ) ≠ 0 := by
    exact_mod_cast NumberField.dedekindZeta_residue_ne_zero K
  have hnon := hlimit.eventually_ne hres
  have hlt : ∀ᶠ y in 𝓝[>] (1 : ℝ), y < x :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)
  obtain ⟨y, hny, hy⟩ := (hnon.and hlt).exists
  let c : ℕ → ℂ := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)
  have hs : LSeriesSummable c y := by
    by_contra! h
    change (_ : ℂ) * LSeries c y ≠ 0 at hny
    rw [LSeries, tsum_eq_zero_of_not_summable h, mul_zero] at hny
    exact hny rfl
  have hsx : LSeriesSummable c x := hs.of_re_le_re (by simpa using hy.le)
  let f : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n : ℝ) ^ (-x)
  have f_nonneg (n : ℕ) : 0 ≤ f n := by dsimp [f]; split <;> positivity
  have hc : Summable fun n ↦ (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℝ) * f n := by
    refine Summable.congr hsx.norm fun n ↦ ?_
    rw [norm_term_eq, Complex.ofReal_re]
    simp [f, c, div_eq_mul_inv, Real.rpow_neg (by positivity : (0 : ℝ) ≤ n)]
  let e := Equiv.sigmaFiberEquiv (Ideal.absNorm (S := 𝓞 K))
  have hi : Summable (fun I : Ideal (𝓞 K) ↦ f I.absNorm) := by
    apply e.summable_iff.mp
    apply (summable_sigma_of_nonneg (fun _ ↦ f_nonneg _)).2
    refine ⟨fun n ↦ ?_, hc.congr fun n ↦ ?_⟩
    · let : Finite {I : Ideal (𝓞 K) // I.absNorm = n} :=
        (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
      exact Summable.of_finite
    · let : Fintype {I : Ideal (𝓞 K) // I.absNorm = n} :=
        (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).fintype
      change (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℝ) * f n =
        ∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, f I.1.absNorm
      simp only [show ∀ I : {I : Ideal (𝓞 K) // I.absNorm = n}, f I.1.absNorm = f n from
        fun I ↦ congrArg f I.2, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
  refine (hi.comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext_iff.2 h)).congr fun p ↦ ?_
  simp [f, Ideal.absNorm_eq_zero_iff, p.ne_bot]

lemma exists_intCoeffCast : ∃ C : ArithmeticFunction ℤ →+* ArithmeticFunction ℂ,
    ∀ (f : ArithmeticFunction ℤ) (n : ℕ), C f n = (f n : ℂ) := by
  let F : ArithmeticFunction ℤ → ArithmeticFunction ℂ := fun f ↦ ⟨fun n ↦ (f n : ℂ), by simp⟩
  have hF (f : ArithmeticFunction ℤ) (n : ℕ) : F f n = (f n : ℂ) := rfl
  let C : ArithmeticFunction ℤ →+* ArithmeticFunction ℂ := {
    toFun := F
    map_zero' := by ext n; simp [hF]
    map_one' := by ext n; simp [hF, ArithmeticFunction.one_apply]
    map_add' f g := by ext n; simp [hF, ArithmeticFunction.add_apply]
    map_mul' f g := by ext n; simp [hF, ArithmeticFunction.mul_apply] }
  exact ⟨C, hF⟩

lemma castArithmetic_ofPowerSeries (C : ArithmeticFunction ℤ →+* ArithmeticFunction ℂ)
    (hC : ∀ (f : ArithmeticFunction ℤ) (n : ℕ), C f n = (f n : ℂ))
    (q : ℕ) (hq : 1 < q) (f : PowerSeries ℤ) :
    C (ofPowerSeries q f) = ofPowerSeries q (PowerSeries.map (Int.castRingHom ℂ) f) := by
  ext n
  by_cases hn : ∃ k, q ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    simp [hC, ofPowerSeries_apply_pow hq, PowerSeries.coeff_map]
  · simp [hC, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn]

set_option maxHeartbeats 600000 in
lemma abscissa_of_powerSeries_family {ι : Type*} (q : ι → ℕ) [Northcott q] (hq : ∀ i, 1 < q i)
    (f : ι → PowerSeries ℤ) (h₀ : ∀ i, (f i).constantCoeff = 1)
    (hCoeff : ∀ i k, ‖((PowerSeries.coeff k (f i) : ℤ) : ℂ)‖ ≤
      ((k : ℝ) + 1) * ((q i : ℝ) ^ (1 / 2 : ℝ)) ^ k)
    (hqsum : ∀ x : ℝ, 1 < x → Summable (fun i ↦ (q i : ℝ) ^ (-x))) :
    LSeries.abscissaOfAbsConv (fun n ↦ ((eulerProduct (fun i ↦ ofPowerSeries (q i) (f i)) n : ℤ) : ℂ)) ≤
      ((3 / 2 : ℝ) : EReal) := by
  classical
  obtain ⟨C, hC⟩ := exists_intCoeffCast
  let F : ι → ArithmeticFunction ℂ := fun i ↦ C (ofPowerSeries (q i) (f i))
  let G : ArithmeticFunction ℂ := C (eulerProduct (fun i ↦ ofPowerSeries (q i) (f i)))
  have hG : (G : ℕ → ℂ) = (fun n ↦ ((eulerProduct (fun i ↦ ofPowerSeries (q i) (f i)) n : ℤ) : ℂ)) :=
    funext (hC _)
  rw [← hG]
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro s hs
  have hstab (n : ℕ) : ∀ᶠ t : Finset ι in atTop, (∏ i ∈ t, F i) n = G n := by
    filter_upwards [tendsTo_eulerProduct_ofPowerSeries q f h₀ n] with t ht
    have he : C (∏ i ∈ t, ofPowerSeries (q i) (f i)) = ∏ i ∈ t, F i := map_prod C _ _
    rw [← he]
    simpa only [G, hC] using congrArg (fun x : ℤ ↦ (x : ℂ)) ht
  have hloc (i : ι) : Summable (fun n ↦ ‖term (F i) (s : ℂ) n‖) ∧
      (∑' n, ‖term (F i) (s : ℂ) n‖) ≤ 1 + 8 * (q i : ℝ) ^ (1 / 2 - s) := by
    rw [show F i = _ from castArithmetic_ofPowerSeries C hC (q i) (hq i) (f i)]
    apply local_norm_series _ (hq i) _ _ _ _ hs
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, h₀ i, map_one]
    · intro k
      simpa only [PowerSeries.coeff_map, Int.coe_castRingHom] using hCoeff i k
  have hb : Summable (fun i ↦ 8 * (q i : ℝ) ^ (1 / 2 - s)) := by
    have h := (hqsum (s - 1 / 2) (by linarith)).mul_left 8
    simpa only [neg_sub] using h
  exact summable_of_stable_products F G (s : ℂ) hstab _
    (fun i ↦ by positivity) hb (fun i ↦ (hloc i).1) (fun i ↦ (hloc i).2)

/-- The absolute coefficient bound for the individual reciprocal Euler polynomials. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (p : HeightOneSpectrum (𝓞 K)) (k : ℕ),
    let R := p.adicCompletionIntegers K
    let q := Nat.card (IsLocalRing.ResidueField R)
    let F := (E.baseChange (p.adicCompletion K)).localPowerSeries R
    ‖((PowerSeries.coeff k F : ℤ) : ℂ)‖ ≤ ((k : ℝ) + 1) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ k

/-- The residue field size is unchanged on passing from a prime ideal to its completion. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)),
    Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = p.asIdeal.absNorm

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1.H2 := by
  intro hc hq K _ _ _ E _
  let f (p : HeightOneSpectrum (𝓞 K)) : PowerSeries ℤ :=
    (E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K)
  have h := abscissa_of_powerSeries_family
    (fun p : HeightOneSpectrum (𝓞 K) ↦ p.asIdeal.absNorm)
    (fun p ↦ NumberField.HeightOneSpectrum.one_lt_absNorm p)
    f (by intro p; simp [f, WeierstrassCurve.localPowerSeries])
    (by intro p k; simpa only [← hq K p] using hc K E p k)
    (summable_dedekind_weights K)
  simpa only [WeierstrassCurve.LFunction, WeierstrassCurve.localEulerFactor, hq K, f] using h

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1
