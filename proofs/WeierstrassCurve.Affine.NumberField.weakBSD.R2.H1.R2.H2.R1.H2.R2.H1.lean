import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2
import Mathlib

/-!
The inverse-Mellin kernel depends continuously on its positive argument by dominated
convergence. A fourth-power decay estimate and absolute convergence at 4 then give
uniform convergence on each half-line bounded away from zero.

The residue-field comparison uses Michael Stoll and the EllipticCurves contributors,
commit c4c72f486112ab61eca3b1a69135ec06789897f8, Apache-2.0. It and the prime-norm and
weighted Euler-product arguments are taken or adapted from the merged proof
proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H1.lean by @carterleffen.
The Euler estimate here uses an elementary quadratic bound on the local trace in
place of Hasse. The kernel majorant adapts the parent reduction's estimate.
-/

open WeierstrassCurve

namespace Worker3ThetaContinuity

private def pointCoords {k : Type*} [Field k] (C : Affine k) : C.Point → Option (k × k)
  | .zero => none
  | .some x y _ => some (x, y)

private lemma pointCoords_injective {k : Type*} [Field k] (C : Affine k) :
    Function.Injective (pointCoords C) := by
  intro x y h
  cases x <;> cases y <;> simp [pointCoords, Prod.mk.injEq] at h ⊢
  exact h

private lemma trace_bound {k : Type*} [Field k] [Finite k] (C : Affine k) :
    |((Nat.card k : ℝ) + 1 - Nat.card C.Point)| ≤ (Nat.card k : ℝ)^2 := by
  let _ := Fintype.ofFinite k
  have hq : 2 ≤ Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ Nat.card k := by exact_mod_cast hq
  have h := Nat.card_le_card_of_injective _ (pointCoords_injective C)
  rw [Nat.card_eq_fintype_card (α := Option (k × k)), Fintype.card_option,
    Fintype.card_prod, ← Nat.card_eq_fintype_card] at h
  have hR : (Nat.card C.Point : ℝ) ≤ Nat.card k * (Nat.card k : ℝ) + 1 := by exact_mod_cast h
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (show 0 ≤ (Nat.card k : ℝ)-2 by linarith)
    (show 0 ≤ (Nat.card k : ℝ)+1 by positivity), Nat.cast_nonneg (α := ℝ) (Nat.card C.Point)]

private lemma coeff_reciprocal_bound (a b : ℤ) (D : ℝ) (hD : 1 ≤ D)
    (ha : |(a : ℝ)| ≤ D) (hb : |(b : ℝ)| ≤ D) (F : PowerSeries ℤ)
    (hF : F * (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X^2) = 1) :
    ∀ n : ℕ, |((F.coeff n : ℤ) : ℝ)| ≤ (2*D)^n := by
  have h0 : F.coeff 0 = 1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
      congrArg (fun f : PowerSeries ℤ ↦ PowerSeries.coeff 0 f) hF
  have hcoeff_succ (c : ℤ) (n : ℕ) :
      (F * (PowerSeries.C c * PowerSeries.X)).coeff (n+1) = F.coeff n * c := by
    rw [← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]
  have h1 : F.coeff 1 = a := by
    have h := congrArg (fun f : PowerSeries ℤ ↦ PowerSeries.coeff 1 f) hF
    change (F * _).coeff (0+1) = _ at h
    rw [mul_add, mul_sub, mul_one, map_add, map_sub, hcoeff_succ a 0, h0, one_mul,
      pow_two, ← mul_assoc (PowerSeries.C b), ← mul_assoc F,
      PowerSeries.coeff_succ_mul_X, ← mul_assoc F, PowerSeries.coeff_zero_mul_X,
      PowerSeries.coeff_one] at h
    change F.coeff 1 - a + 0 = 0 at h
    omega
  have hrec (n : ℕ) : F.coeff (n+2) = F.coeff (n+1) * a - F.coeff n * b := by
    have h := congrArg (fun f : PowerSeries ℤ ↦ PowerSeries.coeff (n+2) f) hF
    change (F * _).coeff ((n+1)+1) = _ at h
    rw [mul_add, mul_sub, mul_one, map_add, map_sub, hcoeff_succ a (n+1), pow_two,
      ← mul_assoc (PowerSeries.C b), ← mul_assoc F, PowerSeries.coeff_succ_mul_X,
      hcoeff_succ b n, PowerSeries.coeff_one] at h
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false] at h
    change F.coeff (n+2) - F.coeff (n+1) * a + F.coeff n * b = 0 at h
    omega
  have r1 : 1 ≤ 2*D := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [h0]
    · simpa [h1] using ha.trans (show D ≤ 2*D by linarith)
    · rw [hrec, Int.cast_sub, Int.cast_mul, Int.cast_mul]
      calc
        _ ≤ |((F.coeff (n+1) : ℤ) : ℝ)| * |(a : ℝ)| + |((F.coeff n : ℤ) : ℝ)| * |(b : ℝ)| := by
          simpa only [sub_eq_add_neg, abs_neg, abs_mul] using
            (abs_add_le (((F.coeff (n+1) : ℤ) : ℝ) * a) (-(((F.coeff n : ℤ) : ℝ) * b)))
        _ ≤ (2*D)^(n+1) * D + (2*D)^n * D := by
          have hD0 : 0 ≤ D := zero_le_one.trans hD
          gcongr <;> apply ih <;> omega
        _ ≤ (2*D)^(n+1) * D + (2*D)^(n+1) * D := by
          gcongr
          exact Nat.le_succ _
        _ = _ := by rw [show n+2 = n+1+1 from rfl, pow_succ]; ring

set_option maxHeartbeats 500000 in
private theorem local_bound {R V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field V] [Algebra R V] [IsFractionRing R V] [Finite (IsLocalRing.ResidueField R)]
    (W : WeierstrassCurve V) (n : ℕ) :
    |(((W.localPowerSeries R).coeff n : ℤ) : ℝ)| ≤
      (2 * (Nat.card (IsLocalRing.ResidueField R) : ℝ)^2)^n := by
  classical
  let k := IsLocalRing.ResidueField R
  let q : ℕ := Nat.card k
  let F := W.localPowerSeries R
  let P := W.localPolynomial R
  let D : ℝ := (q : ℝ)^2
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.card_pos (α := k)
  have d1 : 1 ≤ D := one_le_pow₀ q1
  have hinv : F * (P : PowerSeries ℤ) = 1 := by
    have hc : PowerSeries.constantCoeff (P : PowerSeries ℤ) = 1 := by
      dsimp [P]; unfold localPolynomial; split_ifs <;> simp
    change PowerSeries.invOfUnit (P : PowerSeries ℤ) 1 * (P : PowerSeries ℤ) = 1
    exact PowerSeries.invOfUnit_mul _ _ hc
  have go (a b : ℤ) (ha : |(a : ℝ)| ≤ D) (hb : |(b : ℝ)| ≤ D)
      (hp : P = 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2) :
      |((F.coeff n : ℤ) : ℝ)| ≤ (2*D)^n := by
    apply coeff_reciprocal_bound a b D d1 ha hb F _ n
    simpa only [hp, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one] using hinv
  by_cases hg : (W.minimal R).HasGoodReduction R
  · refine go (↑q + 1 - ↑(Nat.card ((W.minimal R).reduction R).toAffine.Point)) q ?_ ?_ ?_
    · simpa [D, q, k, Int.cast_sub, Int.cast_add] using trace_bound ((W.minimal R).reduction R).toAffine
    · dsimp [D]; push_cast; rw [abs_of_nonneg (by positivity)]
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left q1 (show 0 ≤ (q : ℝ) by positivity)
    · exact if_pos hg
  · by_cases hm : (W.minimal R).HasSplitMultiplicativeReduction R
    · exact go 1 0 (by simpa using d1) (by simpa using zero_le_one.trans d1) (by simp [P, localPolynomial, hg, hm])
    · by_cases hn : (W.minimal R).HasMultiplicativeReduction R
      · exact go (-1) 0 (by simpa using d1) (by simpa using zero_le_one.trans d1) (by simp [P, localPolynomial, hg, hm, hn, sub_eq_add_neg])
      · exact go 0 0 (by simpa using zero_le_one.trans d1) (by simpa using zero_le_one.trans d1) (by simp [P, localPolynomial, hg, hm, hn])

end Worker3ThetaContinuity

/- ===== begin EllipticCurves/Mathlib/Basic.lean and
EllipticCurves/Mathlib/AdicCompletionExtension.lean (EllipticCurves @ c4c72f486112),
three declarations ===== -/
section

open IsDedekindDomain WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The maximal ideal of the ring of integers of the completion of `K` at `v` contracts
to `v` itself. -/
theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

variable (v : HeightOneSpectrum R)

/-- Any element of the ring of integers of the completion is congruent to an element of `R`
modulo the maximal ideal. -/
theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  -- approximate by an element of `K` first
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  -- the approximating element is integral at `v`
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  -- approximate the element of `K` by an element of `R`
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

/-- The residue field of `v` maps isomorphically onto the residue field of the ring of
integers of the completion at `v`. -/
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha

end IsDedekindDomain.HeightOneSpectrum

end
/- ===== end EllipticCurves/Mathlib ===== -/

/- ===== begin BSD/IdealNorms.lean (local library) ===== -/
section

/- # Prime norms and absolute convergence of norm weights -/

namespace BSDResearch

open Filter NumberField IsDedekindDomain
open scoped Topology

variable {K : Type*} [Field K] [NumberField K]

/-- The cardinality in Mathlib's local Euler factors is the absolute ideal norm. -/
theorem local_card_eq_norm (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm :=
  Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := K)).symm.toEquiv

theorem local_card_northcott : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
  simp only [local_card_eq_norm]
  exact ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩

/-- The Dedekind zeta residue implies convergence of the defining ideal series
at every real exponent greater than one. -/
theorem ideal_norm_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun I : Ideal (𝓞 K) ↦ ((I.absNorm : ℝ) ^ t)⁻¹) := by
  classical
  let A (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨x, hx, hxt⟩ := (hn.and ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds)).exists
  have hxS : LSeriesSummable A x := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
  have htS : LSeriesSummable A t := hxS.of_re_le_re hxt.le
  have hnorm := (summable_norm_iff.mpr htS)
  let F (I : Ideal (𝓞 K)) := ((I.absNorm : ℝ) ^ t)⁻¹
  apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I | I.absNorm = n})
    (fun I ↦ by dsimp [F]; positivity)
    (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
  have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) // I.absNorm = n} :=
    Ideal.finite_setOfPred_absNorm_eq n
  constructor
  · intro n
    let _ := @Fintype.ofFinite _ (hfin n)
    change Summable (fun i : {I : Ideal (𝓞 K) // I.absNorm = n} ↦ F i.val)
    exact (hasSum_fintype _).summable
  · apply hnorm.congr
    intro n
    let _ := @Fintype.ofFinite _ (hfin n)
    change ‖LSeries.term A (t : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) // I.absNorm = n}), F i.val
    rw [LSeries.norm_term_eq]
    have he (i : {I : Ideal (𝓞 K) // I.absNorm = n}) : F i.val = ((n : ℝ) ^ t)⁻¹ :=
      congrArg (fun a : ℕ ↦ ((a : ℝ) ^ t)⁻¹) i.property
    simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases h : n = 0
    · simp [h, Real.zero_rpow (by linarith : t ≠ 0)]
    · simp [h, A, div_eq_mul_inv]

theorem prime_norm_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ t)⁻¹) :=
  (ideal_norm_summable (K := K) t ht).comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

end BSDResearch

end
/- ===== end BSD/IdealNorms.lean ===== -/

/- ===== begin BSD/AbsoluteConvergence.lean (local library) ===== -/
section

/- # Absolute convergence of the global elliptic L-series on Re(s) > 3 with a coarse local coefficient bound -/

namespace BSDResearch

open Finset Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain
open scoped Topology

private noncomputable def weight (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : ℝ :=
  |(f n : ℝ)| / (n : ℝ) ^ t

private theorem weight_nonneg (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : 0 ≤ weight t f n := by
  unfold weight
  positivity

private def boundedSums (t : ℝ) (f : ArithmeticFunction ℤ) (B : ℝ) :=
  ∀ S : Finset ℕ, ∑ n ∈ S, weight t f n ≤ B

private theorem boundedSums_one (t : ℝ) : boundedSums t 1 1 := by
  intro S
  have he (n : ℕ) : weight t 1 n = if n = 1 then 1 else 0 := by
    by_cases h : n = 1 <;> simp [weight, h]
  simp_rw [he]
  simp
  split <;> norm_num

private theorem boundedSums_mul {t B D : ℝ} {f g : ArithmeticFunction ℤ}
    (hf : boundedSums t f B) (hg : boundedSums t g D) : boundedSums t (f*g) (B*D) := by
  classical
  intro S
  let H (p : ℕ × ℕ) := weight t f p.1 * weight t g p.2
  have h0 (p) : 0 ≤ H p := mul_nonneg (weight_nonneg ..) (weight_nonneg ..)
  have hterm (n : ℕ) : weight t (f*g) n ≤ ∑ p ∈ n.divisorsAntidiagonal, H p := by
    unfold weight
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc
      _ ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ)^t :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro p hp
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [← he, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), Int.cast_mul, abs_mul]
        unfold H weight
        ring
  let pairs := S.biUnion Nat.divisorsAntidiagonal
  have hdis : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦ h
      ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : pairs ⊆ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd) := by
    intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ hterm n
    _ = ∑ p ∈ pairs, H p := (sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd), H p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ h0 p
    _ = (∑ i ∈ pairs.image Prod.fst, weight t f i) * ∑ j ∈ pairs.image Prod.snd, weight t g j := by
      rw [sum_product, sum_mul_sum]
    _ ≤ _ := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ weight_nonneg ..)
      (by simpa using hf ∅)

private theorem boundedSums_local (G : PowerSeries ℤ) (t : ℝ) (q : ℕ) (hq₂ : 1 < q)
    (hG : ∀ m, |((G.coeff m : ℤ) : ℝ)| ≤ (2 * (q : ℝ)^2)^m)
    (hr : 2 * (q : ℝ)^2 / (q : ℝ)^t < 1) :
    boundedSums t (ofPowerSeries q G) (1 - 2 * (q : ℝ)^2 / (q : ℝ)^t)⁻¹ := by
  classical
  let w := weight t (ofPowerSeries q G)
  let r := 2 * (q : ℝ)^2 / (q : ℝ)^t
  have hgeom := hasSum_geometric_of_lt_one (by positivity : 0 ≤ r) hr
  have hcoeff (m : ℕ) : w (q ^ m) ≤ r ^ m := by
    simp only [w, weight, ofPowerSeries_apply_pow hq₂, Nat.cast_pow, r, div_pow]
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (m : ℝ) t, Real.rpow_mul_natCast (by positivity)]
    exact div_le_div_of_nonneg_right (hG m) (by positivity)
  have hoff (n : ℕ) (hn : n ∉ Set.range (q ^ ·)) : w n = 0 := by
    simp [w, weight, ofPowerSeries_apply hq₂, Function.extend_apply' _ _ _ hn]
  have hinj := Nat.pow_right_injective hq₂
  have hsub : Function.support w ⊆ Set.range (q ^ ·) := fun n hn ↦ by
    by_contra he
    exact hn (hoff n he)
  have hcomp : Summable (w ∘ (q ^ ·)) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ weight_nonneg ..) hcoeff
  have hw := (hinj.summable_iff hoff).mp hcomp
  intro S
  calc
    _ ≤ ∑' n, w n := hw.sum_le_tsum S (fun _ _ ↦ weight_nonneg ..)
    _ = ∑' m : ℕ, w (q ^ m) := (hinj.tsum_eq hsub).symm
    _ ≤ ∑' m : ℕ, r ^ m := hcomp.tsum_le_tsum hcoeff hgeom.summable
    _ = _ := hgeom.tsum_eq

variable {K : Type*} [Field K] [NumberField K]

private theorem summable_of_boundedSums (f : ArithmeticFunction ℤ) (s : ℂ) (B : ℝ)
    (hf : boundedSums s.re f B) : LSeriesSummable ((↑) ∘ f) s := by
  have hw := summable_of_sum_le (weight_nonneg s.re f) hf
  change Summable (LSeries.term _ s)
  apply summable_norm_iff.mp
  apply hw.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases h : n = 0
  · simp [weight, h]
  · simp [weight, h, Complex.norm_intCast]

private theorem euler_bound_of_stable {ι : Type*} (F : ι → ArithmeticFunction ℤ)
    (f : ArithmeticFunction ℤ) (t : ℝ) (b : ι → ℝ)
    (hs : ∀ n, ∀ᶠ T : Finset ι in atTop, (∏ v ∈ T, F v) n = f n)
    (hb : ∀ v, 0 ≤ b v) (hsu : Summable b) (hbound : ∀ v, boundedSums t (F v) (1 + b v)) :
    boundedSums t f (Real.exp (∑' v, b v)) := by
  classical
  have hprod (T : Finset ι) : boundedSums t (∏ v ∈ T, F v) (∏ v ∈ T, (1+b v)) := by
    induction T using Finset.induction_on with
    | empty => simpa using boundedSums_one t
    | insert v T hv h => simpa [prod_insert hv] using boundedSums_mul (hbound v) h
  intro S
  obtain ⟨T, hT⟩ := ((S.eventually_all).mpr fun n _ ↦ hs n).exists
  calc
    _ = ∑ n ∈ S, weight t (∏ v ∈ T, F v) n :=
      sum_congr rfl fun n hn ↦ by simp only [weight, hT n hn]
    _ ≤ _ := hprod T S
    _ ≤ _ := Real.prod_one_add_le_exp_sum T hb
    _ ≤ _ := Real.exp_le_exp.mpr (hsu.sum_le_tsum T (fun v _ ↦ hb v))

private theorem weighted_euler_product {ι : Type*} (q : ι → ℕ) [Northcott q]
    (hq₂ : ∀ v, 1 < q v) (G : ι → PowerSeries ℤ) (h₀ : ∀ v, (G v).constantCoeff = 1)
    (hG : ∀ v m, |(((G v).coeff m : ℤ) : ℝ)| ≤ (2 * (q v : ℝ)^2)^m)
    {s : ℂ} (hs : 3 < s.re)
    (hprimes : Summable (fun v ↦ ((q v : ℝ) ^ (s.re - 2))⁻¹)) :
    LSeriesSummable ((↑) ∘ eulerProduct (fun v ↦ ofPowerSeries (q v) (G v))) s := by
  classical
  let t := s.re
  let F (v : ι) := ofPowerSeries (q v) (G v)
  let η := 2 / (2 : ℝ) ^ (t-2)
  let u (v : ι) := ((q v : ℝ) ^ (t-2))⁻¹
  let C := 2 / (1-η)
  have ht : 1 < t-2 := by dsimp [t]; linarith
  have hη : η < 1 := by
    apply (div_lt_one (by positivity)).mpr
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht
  have hC : 0 ≤ C := div_nonneg (by norm_num) (sub_pos.mpr hη).le
  have hbound (v : ι) : boundedSums t (F v) (1+C*u v) := by
    have hq : (2 : ℝ) ≤ q v := by exact_mod_cast (hq₂ v : 2 ≤ q v)
    have hp : 0 < (q v : ℝ) := by linarith
    have hr : 2 * (q v : ℝ)^2 / (q v : ℝ)^t = 2*u v := by
      dsimp [u]
      rw [Real.rpow_sub hp, Real.rpow_two]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    have hle : 2*u v ≤ η := by
      unfold η u
      rw [← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact Real.rpow_le_rpow (by norm_num) hq (by linarith)
    have hl := boundedSums_local (G v) t (q v) (hq₂ v) (hG v) (hr ▸ hle.trans_lt hη)
    intro S
    apply (hl S).trans
    rw [hr]
    have hv : 0 < 1-2*u v := by linarith
    have he : (1-2*u v)⁻¹ = 1 + (2*u v)/(1-2*u v) := by field_simp; ring
    rw [he]
    have hu : 0 ≤ u v := by dsimp [u]; positivity
    have hd := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu)
      (sub_pos.mpr hη) (by linarith : 1-η ≤ 1-2*u v)
    unfold C
    linarith only [hd, show 2*u v/(1-η) = 2/(1-η)*u v by ring]
  have hu : ∀ v, 0 ≤ C*u v := fun v ↦ mul_nonneg hC (by dsimp [u]; positivity)
  have hsu : Summable (fun v ↦ C*u v) := hprimes.mul_left C
  apply summable_of_boundedSums (eulerProduct F) s (Real.exp (∑' v, C*u v))
  exact euler_bound_of_stable F (eulerProduct F) t _ (tendsTo_eulerProduct_ofPowerSeries q G h₀)
    hu hsu hbound

theorem eulerProduct_summable_of_local_bound
    (G : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ) (h₀ : ∀ v, (G v).constantCoeff = 1)
    (hG : ∀ v m, |(((G v).coeff m : ℤ) : ℝ)| ≤ (2 * (v.asIdeal.absNorm : ℝ)^2)^m)
    {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable ((↑) ∘ eulerProduct (fun v ↦ ofPowerSeries v.asIdeal.absNorm (G v))) s := by
  let _ : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal.absNorm) := by
    simpa only [local_card_eq_norm] using (local_card_northcott (K := K))
  apply weighted_euler_product (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal.absNorm) _ G h₀ hG hs
    (prime_norm_summable _ (by linarith))
  intro v
  let _ : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    @Fintype.ofFinite _ (Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv)
  rw [← local_card_eq_norm v, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem LSeriesSummable_of_three_lt_re (W : WeierstrassCurve K) {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable ((↑) ∘ W.LFunction) s := by
  classical
  unfold LFunction localEulerFactor
  simp only [local_card_eq_norm]
  apply eulerProduct_summable_of_local_bound _ (fun v ↦ by simp [localPowerSeries]) _ hs
  intro v m
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  rw [← local_card_eq_norm v]
  exact Worker3ThetaContinuity.local_bound (R := v.adicCompletionIntegers K)
    (W⁄(v.adicCompletion K)) m

end BSDResearch

end
/- ===== end BSD/AbsoluteConvergence.lean ===== -/

namespace Worker3ThetaContinuity

open MeasureTheory Set Filter Asymptotics
open scoped Topology

private lemma g_integrable {p : ℕ} (hp : 0 < p) :
    Integrable (fun u : ℝ ↦ Real.exp u * (Real.exp (-Real.exp u) * Real.exp u ^ (p-1))) := by
  have hr : (0 : ℝ) < p := by exact_mod_cast hp
  have hp' : (p : ℝ) - 1 = (↑(p-1) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
  have he : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi 0 := by rw [Set.image_univ, Real.range_exp]
  have hi : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ (p-1)) (Real.exp '' Set.univ) := by
    rw [he]
    simpa only [hp', Real.rpow_natCast] using Real.GammaIntegral_convergent hr
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ ↦ Real.exp (-y) * y ^ (p-1))).mp hi
  simpa only [integrableOn_univ, abs_of_pos (Real.exp_pos _), smul_eq_mul] using h

private lemma g_gamma {p : ℕ} (hp : 0 < p) :
    (∫ u : ℝ, Real.exp u * (Real.exp (-Real.exp u) * Real.exp u ^ (p-1))) = Real.Gamma p := by
  have hr : (0 : ℝ) < p := by exact_mod_cast hp
  have hp' : (p : ℝ) - 1 = (↑(p-1) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
  have he : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi 0 := by rw [Set.image_univ, Real.range_exp]
  calc
    _ = ∫ y in Real.exp '' (Set.univ : Set ℝ), Real.exp (-y) * y ^ (p-1) := by
      rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
      simp [abs_of_pos (Real.exp_pos _)]
    _ = _ := by rw [he, Real.Gamma_eq_integral hr, hp']; simp only [Real.rpow_natCast]

private lemma kernel_bound {p : ℕ} (hp : 0 < p) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    let F := fun u : Fin m → ℝ ↦ Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    Integrable F ∧ 0 ≤ (∫ u, F u) ∧ (∫ u, F u) ≤ ((p.factorial : ℝ) * (Real.Gamma p)^m) / t^p := by
  let g (u : ℝ) : ℝ := Real.exp u * (Real.exp (-Real.exp u) * Real.exp u ^ (p-1))
  let F (u : Fin m → ℝ) : ℝ := Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  have product_g (u : Fin m → ℝ) :
      ∏ i, g (u i) = Real.exp (-(∑ i, Real.exp (u i))) * (Real.exp (∑ i, u i)) ^ p := by
    have hg (i : Fin m) : g (u i) = Real.exp (-Real.exp (u i)) * (Real.exp (u i)) ^ p := by
      have h : (Real.exp (u i)) ^ p = (Real.exp (u i)) ^ (p - 1) * Real.exp (u i) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
      dsimp only [g]
      rw [h]
      ring
    simp_rw [hg]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Real.exp_sum, ← Real.exp_sum,
      Finset.sum_neg_distrib]
  let B (u : Fin m → ℝ) : ℝ := ((p.factorial : ℝ) / t^p) * ∏ i, g (u i)
  have hB : Integrable B := (Integrable.fin_nat_prod (μ := fun _ : Fin m ↦ volume)
    (f := fun _ ↦ g) (fun _ ↦ g_integrable hp)).const_mul _
  have hdom (u : Fin m → ℝ) : ‖F u‖ ≤ B u := by
    let v := t * Real.exp (-(∑ i, u i))
    have hv : 0 < v := by dsimp [v]; positivity
    have he : Real.exp (-v) ≤ (p.factorial : ℝ) / v^p := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hv _), one_mul]
      have hf : (0 : ℝ) < p.factorial := by positivity
      simpa only [mul_comm] using (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp v hv.le p)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_add, Real.exp_add]
    change Real.exp (-v) * _ ≤ _
    calc
      _ ≤ ((p.factorial : ℝ) / v^p) * Real.exp (-(∑ i, Real.exp (u i))) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = B u := by
        dsimp only [B, v]
        rw [product_g, Real.exp_neg, mul_pow, inv_pow]
        field_simp
  have hi : Integrable F := hB.mono'
    ((show Continuous F by dsimp [F]; fun_prop).aestronglyMeasurable) (.of_forall hdom)
  refine ⟨hi, integral_nonneg (fun u ↦ (Real.exp_pos _).le), ?_⟩
  calc
    _ ≤ ∫ u, B u := integral_mono hi hB fun u ↦ (le_abs_self _).trans (hdom u)
    _ = _ := by
      simp only [B, integral_const_mul, integral_fin_nat_prod_volume_eq_prod]
      have hg : ∫ u, g u = Real.Gamma p := g_gamma hp
      simp only [hg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring

private noncomputable def kernel (m : ℕ) (t : ℝ) : ℝ :=
  ∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))

private lemma continuousAt_kernel (m : ℕ) (t : ℝ) (ht : 0 < t) :
    ContinuousAt (kernel m) t := by
  let F (s : ℝ) (u : Fin m → ℝ) :=
    Real.exp (-(s * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  have hb : Integrable (F (t/2)) :=
    (kernel_bound (p := 4) (by decide) m (half_pos ht)).1
  exact continuousAt_of_dominated
    (Eventually.of_forall (fun s ↦ (show Continuous (F s) by dsimp [F]; fun_prop).aestronglyMeasurable))
    ((eventually_ge_nhds (half_lt_self ht)).mono (fun s hs ↦ Eventually.of_forall (fun u ↦ by
      dsimp [F]
      rw [abs_of_pos (Real.exp_pos _)]
      gcongr))) hb
    (Eventually.of_forall (fun u ↦ (show Continuous (fun s ↦ F s u) by dsimp [F]; fun_prop).continuousAt))

private theorem continuousOn_kernel_tsum (m : ℕ) {a : ℕ → ℂ} (ha : a 0 = 0)
    (hs : LSeriesSummable a 4) :
    ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, a n * (kernel m (n*t) : ℂ)) (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  let δ := t/2
  have hd : 0 < δ := half_pos ht0
  let B : ℝ := (Nat.factorial 4 : ℝ) * (Real.Gamma 4)^m / δ^4
  let w (n : ℕ) := B * ‖LSeries.term a 4 n‖
  have hw : Summable w := hs.norm.mul_left B
  have hc : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, a n * (kernel m (n*t) : ℂ)) (Ioi δ) := by
    refine continuousOn_tsum (fun n ↦ ?_) hw ?_
    · rcases n.eq_zero_or_pos with rfl | hn
      · simp [ha, continuousOn_const]
      · intro s hs'
        have hs0 : 0 < s := hd.trans hs'
        exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_kernel m _ (mul_pos (Nat.cast_pos.mpr hn) hs0)).comp
            (continuousAt_const.mul continuousAt_id)))).continuousWithinAt
    · intro n s hs'
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [ha, w, LSeries.term]
      have hs0 : 0 < s := hd.trans hs'
      have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      obtain ⟨_, hnon, hbound⟩ := kernel_bound (p := 4) (by decide) m (mul_pos hnr hs0)
      change ‖a n * (kernel m (n*s) : ℂ)‖ ≤ w n
      change 0 ≤ kernel m (n*s) at hnon
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnon]
      calc
        _ ≤ ‖a n‖ * ((Nat.factorial 4 : ℝ) * (Real.Gamma 4)^m / ((n : ℝ)*s)^4) :=
          mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
        _ ≤ ‖a n‖ * ((Nat.factorial 4 : ℝ) * (Real.Gamma 4)^m / ((n : ℝ)*δ)^4) := by
          gcongr
          exact le_of_lt hs'
        _ = w n := by
          dsimp [w, B]
          rw [LSeries.norm_term_eq, if_neg hn.ne', show (4 : ℂ).re = 4 by norm_num,
            show (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) by exact Real.rpow_natCast _ 4, mul_pow]
          ring
  exact (hc.continuousAt (Ioi_mem_nhds (half_lt_self ht0))).continuousWithinAt

end Worker3ThetaContinuity

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R2.H1 := by
  intro K _ _ _ E _
  exact Worker3ThetaContinuity.continuousOn_kernel_tsum _ (by simp)
    (BSDResearch.LSeriesSummable_of_three_lt_re E (s := 4) (by norm_num))
