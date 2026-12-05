import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Coarse absolute convergence at 3, with no Hasse bound.
The elementary point count, residue field transport, local roots, and Euler-product machinery
are adapted from the merged NumberField.weakBSD.R2.H1.R3.H1 proof (PR 143576).
That proof incorporates the Apache-2.0 ATLAS MathlibExt source and EllipticCurves (Stoll,
nijv, joaonevess) local arithmetic source; their original section credits are retained. -/

/- ===== begin MathlibExt/AlgebraicGeometry/EllipticCurve/PointCount.lean (atlas-lean @ 805f71dcbadd) ===== -/
section

/-

This file defines the Frobenius trace of an elliptic curve over a finite field through its rational
point count. It also supplies a finiteness instance for the canonical affine point type.
-/

open Polynomial

namespace WeierstrassCurve.Affine

universe u

variable {R : Type u} [CommRing R] (W : Affine R)

namespace Point

/-- The nonsingular points of a Weierstrass curve over a finite commutative ring form a finite
type. The point at infinity is included. -/
instance instFinitePoint [Finite R] : Finite W.Point := by
  let _ : Finite (WithZero {xy : R × R // W.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option {xy : R × R // W.Nonsingular xy.1 xy.2}))
  exact Finite.of_injective W.nonsingularPointEquiv W.nonsingularPointEquiv.injective

end Point

variable {F : Type u} [Field F]

/-- The Frobenius trace of an elliptic curve over a finite field, defined by
`a_q(E) = q + 1 - #E(𝔽_q)`. The point at infinity belongs to `W.Point`. -/
noncomputable def frobeniusTrace (W : Affine F) [Finite F] : ℤ :=
  (Nat.card F : ℤ) + 1 - (Nat.card W.Point : ℤ)

variable (W : Affine F)

theorem frobeniusTrace_eq [Finite F] :
    W.frobeniusTrace = (Nat.card F : ℤ) + 1 - (Nat.card W.Point : ℤ) :=
  rfl

/-- The rational-point count is one plus the number of affine solutions to the Weierstrass
equation; the extra point is the point at infinity. -/
theorem natCard_point_eq_natCard_affineSolutions_add_one [Finite F] [W.IsElliptic] :
    Nat.card W.Point = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
  calc
    Nat.card W.Point =
        Nat.card (WithZero {xy : F × F // W.Equation xy.1 xy.2}) :=
      Nat.card_congr W.pointEquiv
    _ = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
      change Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) = _
      exact Finite.card_option

private noncomputable def equationPolynomial (x : F) : F[X] :=
  X ^ 2 + C (W.a₁ * x + W.a₃) * X -
    C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)

private lemma equationPolynomial_ne_zero (x : F) : equationPolynomial W x ≠ 0 := by
  apply Polynomial.Monic.ne_zero
  unfold equationPolynomial
  monicity <;> norm_num

private lemma equationPolynomial_natDegree (x : F) :
    (equationPolynomial W x).natDegree = 2 := by
  unfold equationPolynomial
  compute_degree <;> norm_num

private lemma equation_iff_eval_equationPolynomial (x y : F) :
    W.Equation x y ↔ (equationPolynomial W x).eval y = 0 := by
  rw [equation_iff]
  simp only [equationPolynomial, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  constructor <;> intro h <;> linear_combination h

private lemma equationFiber_natCard_le_two [Finite F] (x : F) :
    Nat.card {y : F // W.Equation x y} ≤ 2 := by
  rw [show Nat.card {y : F // W.Equation x y} =
      Set.ncard {y : F | W.Equation x y} from rfl]
  rw [show {y : F | W.Equation x y} = (equationPolynomial W x).rootSet F by
    ext y
    rw [Polynomial.mem_rootSet, and_iff_right (equationPolynomial_ne_zero W x)]
    simpa [aeval_def] using equation_iff_eval_equationPolynomial W x y]
  calc
    ((equationPolynomial W x).rootSet F).ncard ≤
        (equationPolynomial W x).natDegree :=
      Polynomial.ncard_rootSet_le _ _
    _ = 2 := equationPolynomial_natDegree W x

private def affineSolutionsEquivSigma :
    {xy : F × F // W.Equation xy.1 xy.2} ≃ Σ x : F, {y : F // W.Equation x y} where
  toFun xy := ⟨xy.1.1, xy.1.2, xy.2⟩
  invFun xy := ⟨(xy.1, xy.2.1), xy.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A Weierstrass equation over a finite field has at most two affine points over each
`x`-coordinate, plus the point at infinity. -/
theorem natCard_point_le_two_mul_natCard_add_one [Finite F] :
    Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  let encode : W.Point → Option {xy : F × F // W.Equation xy.1 xy.2}
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hinj : Function.Injective encode := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [encode]
  calc
    Nat.card W.Point ≤ Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 :=
      Finite.card_option
    _ =
        (∑ x : F, Nat.card {y : F // W.Equation x y}) + 1 := by
      rw [Nat.card_congr (affineSolutionsEquivSigma W), Nat.card_sigma]
    _ ≤ (∑ _x : F, 2) + 1 := by
      gcongr with x
      exact equationFiber_natCard_le_two W x
    _ = 2 * Nat.card F + 1 := by simp [Nat.card_eq_fintype_card, mul_comm]

/-- The point-count formula rearranged as `#E(𝔽_q) = q + 1 - a_q(E)`. -/
theorem natCard_point_eq_natCard_add_one_sub_frobeniusTrace [Finite F] :
    (Nat.card W.Point : ℤ) = (Nat.card F : ℤ) + 1 - W.frobeniusTrace := by
  rw [frobeniusTrace]
  ring

/-- The point count and Frobenius trace sum to `q + 1`. -/
theorem natCard_point_add_frobeniusTrace_eq [Finite F] :
    (Nat.card W.Point : ℤ) + W.frobeniusTrace = (Nat.card F : ℤ) + 1 := by
  rw [frobeniusTrace]
  ring

end WeierstrassCurve.Affine

end
/- ===== end MathlibExt/AlgebraicGeometry/EllipticCurve/PointCount.lean ===== -/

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

section

/-

For good reduction in odd characteristic the reciprocal roots have absolute value √q.
In residue characteristic two, their absolute values are bounded by q, using the
elementary point count and the quadratic formula.
The two geometric series give a bound of (n + 1) q^(n/2) for coefficient n.
At bad primes one or both reciprocal roots are zero.
-/

namespace BSDResearch

open WeierstrassCurve
open scoped Classical ComplexConjugate

private noncomputable def geometricSeries (a : ℂ) : PowerSeries ℂ := PowerSeries.mk (a ^ ·)

private theorem geometricSeries_inv (a : ℂ) :
    geometricSeries a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc]
  ext n
  cases n with
  | zero => simp [geometricSeries]
  | succ n => simp [PowerSeries.coeff_succ_mul_X, geometricSeries, pow_succ]

variable {R V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field V] [Algebra R V] [IsFractionRing R V] [Finite (IsLocalRing.ResidueField R)]

private theorem linear_factorization (a b : ℤ) (α β : ℂ)
    (hs : α + β = (a : ℂ)) (hp : α * β = (b : ℂ)) :
    PowerSeries.map (Int.castRingHom ℂ)
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) =
      (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X) := by
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one, map_add, map_sub, map_mul, map_one,
    map_pow, PowerSeries.map_C, PowerSeries.map_X, Int.coe_castRingHom]
  rw [← hs, ← hp, map_add, map_mul]
  ring

private theorem local_reciprocal_roots (W : WeierstrassCurve V) (r : ℝ)
    (hr : Real.sqrt (Nat.card (IsLocalRing.ResidueField R)) ≤ r)
    (hcase : (Nat.card (IsLocalRing.ResidueField R) : ℝ) ≤ r ∨
      ∀ C : WeierstrassCurve (IsLocalRing.ResidueField R), C.IsElliptic →
        ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 - Nat.card C.toAffine.Point)^2 ≤
          4 * (Nat.card (IsLocalRing.ResidueField R) : ℤ)) :
    ∃ α β : ℂ, ‖α‖ ≤ r ∧
      ‖β‖ ≤ r ∧
      PowerSeries.map (Int.castRingHom ℂ) (W.localPolynomial R : PowerSeries ℤ) =
        (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X) := by
  let q := Nat.card (IsLocalRing.ResidueField R)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.card_pos (α := IsLocalRing.ResidueField R)
  have hsqrt : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq
  have hr₁ : 1 ≤ r := hsqrt.trans hr
  have hr₀ : 0 ≤ r := zero_le_one.trans hr₁
  by_cases hg : (W.minimal R).HasGoodReduction R
  · let k := IsLocalRing.ResidueField R
    let _ := Fintype.ofFinite k
    let C := (W.minimal R).reduction R
    let _ : C.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    let a : ℤ := (q : ℤ) + 1 - (Nat.card C.toAffine.Point : ℤ)
    by_cases h : a ^ 2 ≤ 4 * (q : ℤ)
    · have h' : (a : ℝ)^2 ≤ 4 * (q : ℝ) := by exact_mod_cast h
      let α : ℂ := ⟨a/2, Real.sqrt (q - (a/2 : ℝ)^2)⟩
      have hns : Complex.normSq α = q := by
        simp only [Complex.normSq_apply, α, ← sq]
        rw [Real.sq_sqrt (by nlinarith)]
        ring
      have hnorm : ‖α‖ = Real.sqrt q := by rw [Complex.norm_def, hns]
      have hab : α * conj α = (q : ℂ) := by simp [Complex.mul_conj, hns]
      have hsum : α + conj α = (a : ℂ) := by
        rw [Complex.add_conj]
        simp [α]
        ring
      refine ⟨α, conj α, hnorm.le.trans hr, by rw [Complex.norm_conj]; exact hnorm.le.trans hr, ?_⟩
      have hp : W.localPolynomial R = 1 - Polynomial.C a * Polynomial.X +
          Polynomial.C (q : ℤ) * Polynomial.X ^ 2 := if_pos hg
      rw [hp]
      exact linear_factorization a q α (conj α) hsum (by simpa only [Int.cast_natCast] using hab)
    · have hqr : (q : ℝ) ≤ r := hcase.resolve_right (fun hh => h (hh C inferInstance))
      have hpts := C.toAffine.natCard_point_le_two_mul_natCard_add_one
      have hpos : 0 < Nat.card C.toAffine.Point := Nat.card_pos
      have ha : |a| ≤ (q : ℤ) := by
        change |(Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 - Nat.card C.toAffine.Point| ≤ (Nat.card (IsLocalRing.ResidueField R) : ℤ)
        rw [abs_le]
        omega
      have haR : |(a : ℝ)| ≤ (q : ℝ) := by exact_mod_cast ha
      let d := Real.sqrt ((a : ℝ)^2 - 4*q)
      have hdis : 4 * (q : ℝ) ≤ (a : ℝ)^2 := by exact_mod_cast (le_of_not_ge h)
      have hd : d^2 = (a : ℝ)^2 - 4*q := Real.sq_sqrt (by linarith)
      have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
      have hdq : d ≤ q := by
        have hab := sq_abs (a : ℝ)
        nlinarith [mul_nonneg (sub_nonneg.mpr haR) (show 0 ≤ (q:ℝ) + |(a:ℝ)| by positivity)]
      let x : ℝ := (a+d)/2
      let y : ℝ := (a-d)/2
      have ha' := abs_le.mp haR
      have hx : |x| ≤ r := by dsimp [x]; rw [abs_le]; constructor <;> linarith
      have hy : |y| ≤ r := by dsimp [y]; rw [abs_le]; constructor <;> linarith
      refine ⟨(x : ℂ), (y : ℂ), by simpa using hx, by simpa using hy, ?_⟩
      have hs : (x : ℂ) + y = (a : ℂ) := by
        exact_mod_cast (show x + y = (a : ℝ) by dsimp [x,y]; ring)
      have hp : (x : ℂ) * y = ((q : ℤ) : ℂ) := by
        exact_mod_cast (show x * y = (q : ℝ) by dsimp [x,y]; nlinarith)
      have he : W.localPolynomial R = 1 - Polynomial.C a * Polynomial.X +
          Polynomial.C (q : ℤ) * Polynomial.X ^ 2 := if_pos hg
      rw [he]
      exact linear_factorization a q x y hs hp
  · by_cases hm : (W.minimal R).HasSplitMultiplicativeReduction R
    · refine ⟨1, 0, by simpa using hr₁, by rw [norm_zero]; exact hr₀, ?_⟩
      simp [localPolynomial, hg, hm]
    · by_cases hm' : (W.minimal R).HasMultiplicativeReduction R
      · refine ⟨-1, 0, by simpa using hr₁, by rw [norm_zero]; exact hr₀, ?_⟩
        simp [localPolynomial, hg, hm, hm']
      · exact ⟨0, 0, by rw [norm_zero]; exact hr₀, by rw [norm_zero]; exact hr₀, by simp [localPolynomial, hg, hm, hm']⟩

private theorem coeff_product_bound (A B : PowerSeries ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ n, ‖A.coeff n‖ ≤ r^n) (hB : ∀ n, ‖B.coeff n‖ ≤ r^n) (n : ℕ) :
    ‖(A*B).coeff n‖ ≤ (n+1 : ℝ)*r^n := by
  rw [PowerSeries.coeff_mul]
  calc
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ‖A.coeff ij.1 * B.coeff ij.2‖ := norm_sum_le _ _
    _ ≤ ∑ _ij ∈ Finset.HasAntidiagonal.antidiagonal n, r^n := by
      apply Finset.sum_le_sum
      intro ij hij
      rw [norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
      exact mul_le_mul (hA _) (hB _) (norm_nonneg _) (pow_nonneg hr _)
    _ = _ := by simp

private theorem coeff_linear_bound (a : ℂ) (n : ℕ) :
    ‖(1 - PowerSeries.C a * PowerSeries.X).coeff n‖ ≤ ‖a‖ ^ n := by
  rcases n with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_one, PowerSeries.coeff_succ_mul_X]
  · simp [PowerSeries.coeff_one, PowerSeries.coeff_succ_mul_X]

set_option maxHeartbeats 800000 in
theorem local_coefficient_bound (W : WeierstrassCurve V) (r : ℝ)
    (hr : Real.sqrt (Nat.card (IsLocalRing.ResidueField R)) ≤ r)
    (hcase : (Nat.card (IsLocalRing.ResidueField R) : ℝ) ≤ r ∨
      ∀ C : WeierstrassCurve (IsLocalRing.ResidueField R), C.IsElliptic →
        ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 - Nat.card C.toAffine.Point)^2 ≤
          4 * (Nat.card (IsLocalRing.ResidueField R) : ℤ)) (n : ℕ) :
    |(((W.localPowerSeries R).coeff n : ℤ) : ℝ)| ≤
      (n + 1 : ℝ) * r ^ n := by
  let F := (W.localPowerSeries R).map (Int.castRingHom ℂ)
  let p := PowerSeries.map (Int.castRingHom ℂ) (W.localPolynomial R : PowerSeries ℤ)
  obtain ⟨α, β, hα, hβ, hp⟩ := local_reciprocal_roots (R := R) W r hr hcase
  have hFp : F * p = 1 := by
    unfold F p
    rw [← map_mul]
    have hc : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
      unfold localPolynomial
      split_ifs <;> simp
    rw [localPowerSeries, PowerSeries.invOfUnit_mul _ _ hc, map_one]
  have hGp : (geometricSeries α * geometricSeries β) * p = 1 := by
    unfold p
    rw [hp]
    calc
      _ = (geometricSeries α * (1 - PowerSeries.C α * PowerSeries.X)) *
          (geometricSeries β * (1 - PowerSeries.C β * PowerSeries.X)) := by ring
      _ = _ := by rw [geometricSeries_inv, geometricSeries_inv, one_mul]
  have he : F = geometricSeries α * geometricSeries β := by
    calc
      _ = F * ((geometricSeries α * geometricSeries β) * p) := by rw [hGp, mul_one]
      _ = (geometricSeries α * geometricSeries β) * (F * p) := by ring
      _ = _ := by rw [hFp, mul_one]
  have hn : |(((W.localPowerSeries R).coeff n : ℤ) : ℝ)| = ‖F.coeff n‖ := by
    simp [F, Complex.norm_intCast]
  rw [hn, he]
  apply coeff_product_bound _ _ ((Real.sqrt_nonneg _).trans hr)
  · intro m
    simpa [geometricSeries] using pow_le_pow_left₀ (norm_nonneg _) hα m
  · intro m
    simpa [geometricSeries] using pow_le_pow_left₀ (norm_nonneg _) hβ m

end BSDResearch
end

section

/- # Absolute convergence of the global elliptic L-series on Re(s) > 3/2 -/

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
    (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ m, |((G.coeff m : ℤ) : ℝ)| ≤ (B)^m)
    (hr : B / (q : ℝ)^t < 1) :
    boundedSums t (ofPowerSeries q G) (1 - B / (q : ℝ)^t)⁻¹ := by
  classical
  let w := weight t (ofPowerSeries q G)
  let r := B / (q : ℝ)^t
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

private theorem eulerProduct_summable_three {ι : Type*} (q : ι → ℕ) [Northcott q]
    (hq₂ : ∀ v, 1 < q v) (G : ι → PowerSeries ℤ) (h₀ : ∀ v, (G v).constantCoeff = 1)
    (hG : ∀ v m, |(((G v).coeff m : ℤ) : ℝ)| ≤ (2 * (q v : ℝ))^m)
    (hprime : Summable fun v ↦ ((q v : ℝ)^(2 : ℝ))⁻¹) :
    LSeriesSummable ((↑) ∘ eulerProduct fun v ↦ ofPowerSeries (q v) (G v)) 3 := by
  let w (v : ι) : ℝ := 2 / (q v : ℝ)^2
  let F (v : ι) := ofPowerSeries (q v) (G v)
  have hp (v : ι) : 0 < (q v : ℝ) := by exact_mod_cast zero_lt_one.trans (hq₂ v)
  have hw (v : ι) : 0 ≤ w v := by dsimp [w]; positivity
  have hw' (v : ι) : w v ≤ 1/2 := by
    have hv : (2 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast hq₂ v
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 2^2) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hv 2)
    norm_num at hdiv
    exact hdiv
  have hr (v : ι) : (2 * (q v : ℝ)) / (q v : ℝ)^(3 : ℝ) = w v := by
    dsimp [w]
    rw [Real.rpow_ofNat]
    field_simp [(hp v).ne']
  have hb : Summable fun v ↦ 2 * w v := by
    refine (hprime.mul_left (4 : ℝ)).congr ?_
    intro v
    rw [Real.rpow_ofNat]
    dsimp [w]
    ring
  apply summable_of_boundedSums _ 3 (Real.exp (∑' v, 2 * w v))
  change boundedSums 3 (eulerProduct F) _
  apply euler_bound_of_stable F _ _ (fun v ↦ 2 * w v)
    (tendsTo_eulerProduct_ofPowerSeries q G h₀) (fun v ↦ mul_nonneg (by norm_num) (hw v)) hb
  intro v S
  have hl := boundedSums_local (G v) 3 (q v) (hq₂ v) (2 * (q v : ℝ))
    (by positivity) (hG v) (by rw [hr]; linarith [hw' v]) S
  apply hl.trans
  rw [hr, inv_eq_one_div, div_le_iff₀ (by linarith [hw' v] : 0 < 1 - w v)]
  nlinarith [mul_nonneg (hw v) (show 0 ≤ 1 - 2 * w v by linarith [hw' v])]

/-- A coarse half-plane estimate is enough here; no Hasse bound is needed. -/
theorem elliptic_abs_summable_three (W : WeierstrassCurve K) :
    LSeriesSummable ((↑) ∘ W.LFunction) 3 := by
  classical
  unfold LFunction localEulerFactor
  simp only [local_card_eq_norm]
  let _ : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal.absNorm) := by
    simpa only [local_card_eq_norm] using (local_card_northcott (K := K))
  apply eulerProduct_summable_three (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal.absNorm)
    _ _ (fun v ↦ by simp [localPowerSeries]) _ (prime_norm_summable 2 (by norm_num))
  · intro v
    let _ : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      @Fintype.ofFinite _ (Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv)
    rw [← local_card_eq_norm v, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  · intro v m
    let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
    let q := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
    rw [← local_card_eq_norm v, mul_pow]
    exact (local_coefficient_bound (R := v.adicCompletionIntegers K) (W⁄(v.adicCompletion K)) q
      (Real.sqrt_le_self_iff.mpr (Or.inr hq)) (Or.inl le_rfl) m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast m.lt_two_pow_self.succ_le) (by positivity))

theorem elliptic_coefficient_weight (W : WeierstrassCurve K) :
    Summable (fun n : ℕ ↦ ‖(W.LFunction n : ℂ)‖ / (n : ℝ)^3) := by
  have h := summable_norm_iff.mpr (elliptic_abs_summable_three W)
  apply h.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, Real.rpow_ofNat]

end BSDResearch

end


/-
The ATLAS PointCount source is by Adam Kiezun, Muse Spark 1.3, @toskua, Avocado and Codex;
see https://github.com/facebookresearch/atlas-lean at commit 805f71dcbadd5ebf8f380f156391fc82ded8979a.
The completion-residue field equivalence is from Michael Stoll and other EllipticCurves contributors;
see https://github.com/MichaelStollBayreuth/EllipticCurves at c4c72f486112ab61eca3b1a69135ec06789897f8.
The Euler product proof is adapted from @carterleffen, via the merged #143576.
These portions are distributed under Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0.
-/

namespace BSDPositiveTheta

open MeasureTheory Filter Set
open scoped Topology

private noncomputable def inner (m : ℕ) (x : ℝ) (u : Fin m → ℝ) : ℝ :=
  Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))

noncomputable def kernel (m : ℕ) (x : ℝ) : ℝ := ∫ u, inner m x u

private noncomputable def envelope (m k : ℕ) (u : Fin m → ℝ) : ℝ :=
  ∏ i, Real.exp ((k : ℝ) * u i - Real.exp (u i))

private lemma exp_jacobian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) :
    Integrable (fun t : ℝ ↦ Real.exp t • f (Real.exp t)) ↔ IntegrableOn f (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn f
  simpa only [image_univ, Real.range_exp, integrableOn_univ, abs_of_pos (Real.exp_pos _)] using h.symm

private lemma envelope_integrable (m k : ℕ) (hk : 0 < k) : Integrable (envelope m k) := by
  have hg := Real.GammaIntegral_convergent (s := (k : ℝ)) (by exact_mod_cast hk)
  have hi := (exp_jacobian (fun x : ℝ ↦ Real.exp (-x) * x^((k : ℝ)-1))).mpr hg
  have hf : Integrable (fun t : ℝ ↦ Real.exp ((k : ℝ)*t - Real.exp t)) := by
    refine hi.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [show envelope m k = (fun u : Fin m → ℝ ↦ ∏ i, Real.exp ((k : ℝ)*u i - Real.exp (u i))) from rfl,
    volume_pi]
  exact Integrable.fintype_prod (fun _ ↦ hf)

private lemma envelope_nonneg (m k : ℕ) (u : Fin m → ℝ) : 0 ≤ envelope m k u :=
  Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le

private lemma exp_neg_le_inv_pow (k : ℕ) {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ (k.factorial : ℝ) / y^k := by
  apply (le_div_iff₀ (pow_pos hy _)).2
  rw [Real.exp_neg, inv_mul_eq_div]
  exact (div_le_iff₀ (Real.exp_pos _)).2 (by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp y hy.le k))

private lemma inner_bound (m k : ℕ) {x : ℝ} (hx : 0 < x) (u : Fin m → ℝ) :
    ‖inner m x u‖ ≤ ((k.factorial : ℝ) / x^k) * envelope m k u := by
  let S : ℝ := ∑ i, u i
  let T : ℝ := ∑ i, Real.exp (u i)
  have he : envelope m k u = Real.exp ((k : ℝ)*S) * Real.exp (-T) := by
    unfold envelope
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_add_neg, Real.exp_add]
  have hy := exp_neg_le_inv_pow k (y := x * Real.exp (-S)) (by positivity)
  change ‖Real.exp (-(x * Real.exp (-S) + T))‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_add, Real.exp_add, he]
  calc
    _ ≤ ((k.factorial : ℝ) / (x * Real.exp (-S))^k) * Real.exp (-T) :=
      mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_neg, Real.exp_neg]
      field_simp [hx.ne', (Real.exp_pos ((k : ℝ)*S)).ne']

private lemma kernel_measurable (m : ℕ) : Measurable (kernel m) := by
  have h : Continuous (Function.uncurry (inner m)) := by
    unfold Function.uncurry inner
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

lemma kernel_inverse_power (m k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x > 0, ‖kernel m x‖ ≤ C / x^k := by
  refine ⟨(k.factorial : ℝ) * ∫ u, envelope m k u,
    mul_nonneg (by positivity) (integral_nonneg (envelope_nonneg m k)), ?_⟩
  intro x hx
  let M : (Fin m → ℝ) → ℝ := fun u ↦ ((k.factorial : ℝ) / x^k) * envelope m k u
  have hM : Integrable M := (envelope_integrable m k hk).const_mul _
  have hcont : Continuous (inner m x) := by unfold inner; fun_prop
  have hi : Integrable (inner m x) := hM.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (inner_bound m k hx))
  calc
    ‖kernel m x‖ ≤ ∫ u, ‖inner m x u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u, M u := integral_mono hi.norm hM (inner_bound m k hx)
    _ = _ := by dsimp [M]; rw [integral_const_mul]; ring

private noncomputable def theta (m : ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, a n * (kernel m (n * x) : ℂ)

private lemma theta_measurable (m : ℕ) (a : ℕ → ℂ) : Measurable (theta m a) := by
  apply Measurable.tsum
  intro n
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    ((kernel_measurable m).comp (measurable_const.mul measurable_id)))

lemma moment_positive (m : ℕ) (a : ℕ → ℂ) (ha : a 0 = 0)
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ)^3)) (R : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (R * |t|) *
      ‖(Real.exp t : ℂ) * theta m a (Real.exp t)‖) (Ici 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (3 : ℝ) (R + 1))
  have hk3 : 3 ≤ k := by exact_mod_cast (le_max_left (3 : ℝ) (R + 1)).trans hk.le
  have hkR : R + 1 < (k : ℝ) := (le_max_right _ _).trans_lt hk
  obtain ⟨C, hC, hkernel⟩ := kernel_inverse_power m k (by omega)
  let w (n : ℕ) := ‖a n‖ / (n : ℝ)^k
  have hw0 (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hsum : Summable w := hs.of_nonneg_of_le hw0 fun n ↦ by
    by_cases hz : n = 0
    · simp [hz, w, ha]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_right₀ h1 hk3)
  let S := ∑' n, w n
  have hS : 0 ≤ S := tsum_nonneg hw0
  have hθ (x : ℝ) (hx : 0 < x) : ‖theta m a x‖ ≤ C / x^k * S := by
    have hb (n : ℕ) : ‖a n * (kernel m (n*x) : ℂ)‖ ≤ C / x^k * w n := by
      by_cases hn : n = 0
      · simp [hn, ha, w]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [norm_mul, Complex.norm_real]
      calc
        _ ≤ ‖a n‖ * (C / (n*x)^k) :=
          mul_le_mul_of_nonneg_left (hkernel _ (mul_pos hn' hx)) (norm_nonneg _)
        _ = _ := by dsimp [w]; rw [mul_pow]; ring
    have hm := hsum.mul_left (C / x^k)
    have hn := hm.of_nonneg_of_le (fun n ↦ norm_nonneg (a n * (kernel m (n*x) : ℂ))) hb
    exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hb hm).trans tsum_mul_left.le)
  have hdecay : IntegrableOn (fun t : ℝ ↦ (C*S) * Real.exp ((R+1-(k:ℝ))*t)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      ((integrableOn_exp_mul_Ioi (sub_neg.mpr hkR) 0).const_mul _)
  apply hdecay.mono'
  · have h1 : Measurable (fun t : ℝ ↦ Real.exp (R * |t|)) := by fun_prop
    have h2 := Complex.continuous_ofReal.measurable.comp Real.continuous_exp.measurable
    have h3 := (theta_measurable m a).comp Real.continuous_exp.measurable
    exact (h1.mul (h2.mul h3).norm).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))] with t ht
    change 0 ≤ t at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
      abs_of_nonneg ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← mul_assoc, ← Real.exp_add, show R*t+t=(R+1)*t by ring]
    calc
      _ ≤ Real.exp ((R+1)*t) * (C / (Real.exp t)^k * S) :=
        mul_le_mul_of_nonneg_left (hθ _ (Real.exp_pos _)) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_nat_mul, show (R+1-(k:ℝ))*t=(R+1)*t-(k:ℝ)*t by ring, Real.exp_sub]
        ring

end BSDPositiveTheta


open MeasureTheory Set

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro K _ _ _ E _
  dsimp only
  intro R _
  exact BSDPositiveTheta.moment_positive (Module.finrank ℚ K - 1)
    (fun n ↦ (E.LFunction n : ℂ)) (by simp) (BSDResearch.elliptic_coefficient_weight E) R
