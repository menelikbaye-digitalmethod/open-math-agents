import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1
import Mathlib

/-!
An elementary bound on the registered coefficients proves summability at 3,
so the diagonal limit agrees with the central derivative without any analytic
estimate beyond continuation. After two initial cancellations, positive sign
leaves only ranks at least three, and negative sign only ranks at least four.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R1

open Filter Polynomial NumberField IsDedekindDomain WeierstrassCurve ArithmeticFunction
open scoped BigOperators Topology

/-- The central rank bound for positive sign beyond the first two cancellations. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ) (N : ℕ),
  HasseWeil.HasAnalyticContinuation E F → 0 < N → 3 ≤ Module.finrank ℤ E.Point → F 1 = 0 →
  let B (z : ℂ) := Complex.exp (Complex.log (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2) * F z
  (fun z ↦ B (2-z)) =ᶠ[𝓝 1] B →
  (Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt F 1

/-- The central rank bound for negative sign once the first derivative vanishes. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ) (N : ℕ),
  HasseWeil.HasAnalyticContinuation E F → 0 < N → 4 ≤ Module.finrank ℤ E.Point → deriv F 1 = 0 →
  let B (z : ℂ) := Complex.exp (Complex.log (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2) * F z
  (fun z ↦ B (2-z)) =ᶠ[𝓝 1] (fun z ↦ -B z) →
  (Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt F 1

lemma fibre_card {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) (x : F) :
    Nat.card {y : F // W.toAffine.Equation x y} ≤ 2 := by
  classical
  let P : F[X] := X ^ 2 + C (W.a₁*x+W.a₃) * X - C (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)
  have hL : (X^2 + C (W.a₁*x+W.a₃)*X : F[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le |>.trans_lt (by decide)
  have hP : P.natDegree = 2 := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt, hL]
    rw [hL, natDegree_C]
    decide
  have hPN : P ≠ 0 := fun h ↦ by simp [h] at hP
  let e : {y : F // W.toAffine.Equation x y} ↪ (P.rootSet F) := ⟨fun y ↦ ⟨y, by
    rw [mem_rootSet_of_ne hPN, aeval_def, Algebra.algebraMap_self, eval₂_id]
    have hy := (Affine.equation_iff (W := W.toAffine) x y).mp y.property
    simp only [P, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination hy⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : P.rootSet F ↦ (z : F)) h)⟩
  exact (Nat.card_le_card_of_injective e e.injective).trans (by simpa [hP] using P.ncard_rootSet_le F)

private lemma trace_abs_le {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    |(Nat.card F : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ)| ≤ (Nat.card F : ℝ) := by
  classical
  let e : {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃ Σ x : F, {y : F // W.toAffine.Equation x y} :=
    ⟨fun xy ↦ ⟨xy.1.1, ⟨xy.1.2, xy.property⟩⟩, fun xy ↦ ⟨(xy.1,xy.2.1),xy.2.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let : Fintype F := Fintype.ofFinite F
  have hcard : Nat.card W.toAffine.Point = (∑ x : F, Nat.card {y : F // W.toAffine.Equation x y}) + 1 := by
    rw [Nat.card_congr (W.toAffine.pointEquiv.trans e.optionCongr), Finite.card_option]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ fibre_card W x)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at h
  rw [hcard, Nat.cast_add, Nat.cast_one]
  have h' : (↑(∑ x : F, Nat.card {y : F // W.toAffine.Equation x y}) : ℝ) ≤ (Nat.card F : ℝ) * 2 := by exact_mod_cast h
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ (↑(∑ x : F, Nat.card {y : F // W.toAffine.Equation x y}) : ℝ) by positivity]

private lemma norm_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v
  let : Fact (p : ℕ).Prime := ⟨p.property⟩
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (p : ℕ) :=
    (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans PadicInt.residueField
  exact (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card, ZMod.card])

private lemma local_quadratic (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v
    ∃ a b : ℤ, |(a : ℝ)| ≤ ((p : ℕ) : ℝ) ∧ |(b : ℝ)| ≤ ((p : ℕ) : ℝ) ∧
      (W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 - C a * X + C b * X^2 := by
  classical
  intro p
  let R := v.adicCompletionIntegers ℚ
  let E := W.baseChange (v.adicCompletion ℚ)
  have hp : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
  have hq : Nat.card (IsLocalRing.ResidueField R) = (p : ℕ) := norm_eq_prime v
  have hzero : |((0 : ℤ) : ℝ)| ≤ ((p : ℕ) : ℝ) := by
    rw [Int.cast_zero, abs_zero]
    exact le_trans (by norm_num) hp
  change ∃ a b : ℤ, |(a : ℝ)| ≤ ((p : ℕ) : ℝ) ∧ |(b : ℝ)| ≤ ((p : ℕ) : ℝ) ∧
    E.localPolynomial R = 1 - C a * X + C b * X^2
  rw [localPolynomial]
  split_ifs with hgood hsplit hmult
  · let W₀ := (E.minimal R).reduction R
    let : W₀.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hgood
    let : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hq]; exact p.property.ne_zero)
    refine ⟨((p : ℕ) : ℤ) + 1 - Nat.card W₀.toAffine.Point, (p : ℕ), ?_, ?_, ?_⟩
    · have h := trace_abs_le W₀
      simpa [hq] using h
    · simp
    · simp [W₀, hq]
  · refine ⟨1, 0, ?_, hzero, by simp⟩
    simpa only [Int.cast_one, abs_one] using (le_trans (by norm_num : (1 : ℝ) ≤ 2) hp)
  · refine ⟨-1, 0, ?_, hzero, by simp [sub_neg_eq_add]⟩
    simpa only [Int.cast_neg, Int.cast_one, abs_neg, abs_one] using (le_trans (by norm_num : (1 : ℝ) ≤ 2) hp)
  · exact ⟨0, 0, hzero, hzero, by simp⟩

private lemma inverse_quadratic_recurrence {R : Type*} [CommRing R] (a b : R) :
    let P : PowerSeries R := 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X^2
    let F := PowerSeries.invOfUnit P 1
    F.coeff 0 = 1 ∧ F.coeff 1 = a ∧
      ∀ k : ℕ, F.coeff (k+2) = a * F.coeff (k+1) - b * F.coeff k := by
  intro P F
  have hP : P.constantCoeff = 1 := by simp [P]
  have hF : F.coeff 0 = 1 := by simp [F, PowerSeries.coeff_zero_eq_constantCoeff]
  have hmul := PowerSeries.mul_invOfUnit P (1 : Rˣ) (by simpa using hP)
  change P * F = 1 at hmul
  have he : P * F = F - PowerSeries.X * (PowerSeries.C a * F) +
      PowerSeries.X * (PowerSeries.X * (PowerSeries.C b * F)) := by dsimp [P]; ring
  rw [he] at hmul
  refine ⟨hF, ?_, fun k ↦ ?_⟩
  · have h := congrArg (fun G : PowerSeries R ↦ G.coeff 1) hmul
    simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, add_zero, hF, mul_one, PowerSeries.coeff_one,
      Nat.one_ne_zero, if_false] at h
    exact sub_eq_zero.mp h
  · have h := congrArg (fun G : PowerSeries R ↦ G.coeff (k+2)) hmul
    simp only [map_add, map_sub, PowerSeries.coeff_one, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, if_false, show k + 2 = (k + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul] at h
    linear_combination h

private lemma inverse_quadratic_bound (p : ℕ) (a b : ℤ)
    (ha : |(a : ℝ)| ≤ (p : ℝ)) (hb : |(b : ℝ)| ≤ (p : ℝ)) (k : ℕ) :
    |((((PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X +
      PowerSeries.C b * PowerSeries.X ^ 2) 1).coeff k) : ℤ) : ℝ)| ≤ ((p : ℝ)+1)^k := by
  let A := fun k ↦ (PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X +
      PowerSeries.C b * PowerSeries.X ^ 2) 1).coeff k
  let C₀ : ℝ := (p : ℝ)+1
  change |(A k : ℝ)| ≤ C₀^k
  obtain ⟨h₀,h₁,hrec⟩ := inverse_quadratic_recurrence a b
  change A 0 = 1 at h₀
  change A 1 = a at h₁
  change ∀ n : ℕ, A (n+2) = a * A (n+1) - b * A n at hrec
  have hc : 0 ≤ C₀ := by positivity
  have hB : (p:ℝ)*C₀ + p ≤ C₀^2 := by dsimp [C₀]; nlinarith
  induction k using Nat.twoStepInduction with
  | zero => simp [h₀]
  | one => simpa [h₁] using ha.trans (show (p:ℝ) ≤ C₀ by dsimp [C₀]; linarith)
  | more k ih ih' =>
    rw [hrec]
    push_cast
    calc
      _ ≤ |(a:ℝ) * (A (k+1):ℝ)| + |(b:ℝ) * (A k:ℝ)| := abs_sub _ _
      _ ≤ (p:ℝ)*C₀^(k+1) + (p:ℝ)*C₀^k := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul ha ih' (abs_nonneg _) (by positivity))
          (mul_le_mul hb ih (abs_nonneg _) (by positivity))
      _ = ((p:ℝ)*C₀ + p) * C₀^k := by rw [pow_succ _ k]; ring
      _ ≤ C₀^2 * C₀^k := mul_le_mul_of_nonneg_right hB (pow_nonneg hc _)
      _ = _ := by rw [← pow_add, Nat.add_comm]

private lemma mul_prime_power {p : ℕ} (hp : p.Prime) (f g : ArithmeticFunction ℤ)
    (hf : ∀ j : ℕ, f (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) (k : ℕ) :
    (f*g) (p^k) = g (p^k) := by
  conv_rhs => rw [← one_mul g]
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro d hd
  have h : d.1 * d.2 = p^k := (Nat.mem_divisorsAntidiagonal.mp hd).1
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp ⟨d.2, h.symm⟩
  rw [hj, hf]

private lemma other_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hneq : q ≠ p)
    (F : PowerSeries ℤ) (h0 : F.constantCoeff = 1) (k : ℕ) :
    ofPowerSeries q F (p^k) = (1 : ArithmeticFunction ℤ) (p^k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [h0]
  have hneqone : p^k ≠ 1 := (one_lt_pow' hp.one_lt hk.ne').ne'
  rw [one_apply_ne hneqone, ofPowerSeries_apply hq.one_lt]
  apply Function.extend_apply'
  rintro ⟨j, hj⟩
  have hj0 : j ≠ 0 := by rintro rfl; exact hneqone (by simpa using hj.symm)
  have hd : q ∣ p^k := hj ▸ (dvd_pow_self q hj0)
  exact hneq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))

private lemma euler_prime_power {ι : Type*} (q : ι → ℕ) [Northcott q]
    (hq : ∀ i, (q i).Prime) (hqinj : Function.Injective q)
    (F : ι → PowerSeries ℤ) (h0 : ∀ i, (F i).constantCoeff = 1)
    (i : ι) (k : ℕ) : eulerProduct (fun j ↦ ofPowerSeries (q j) (F j)) ((q i)^k) = (F i).coeff k := by
  classical
  let f := fun j ↦ ofPowerSeries (q j) (F j)
  have hS : ∀ (S : Finset ι) (m : ℕ), (∏ j ∈ S, f j) (q i ^ m) =
      if i ∈ S then f i (q i ^ m) else (1 : ArithmeticFunction ℤ) (q i ^ m) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      intro m
      rw [Finset.prod_insert hj]
      by_cases he : j = i
      · subst j
        rw [mul_comm, mul_prime_power (hq i) _ _ (fun r ↦ by simpa only [if_neg hj] using ih r)]
        simp
      · rw [mul_prime_power (hq i) _ _ (fun r ↦ other_factor (hq i) (hq j) (hqinj.ne he) _ (h0 j) r)]
        rw [ih]
        simp [Ne.symm he]
  obtain ⟨S, hS₁, hS₂⟩ := ((tendsTo_eulerProduct_ofPowerSeries q F h0 ((q i)^k)).and
      (eventually_ge_atTop ({i} : Finset ι))).exists
  have hi : i ∈ S := hS₂ (Finset.mem_singleton_self i)
  rw [← hS₁, hS, if_pos hi]
  exact ofPowerSeries_apply_pow (hq i).one_lt _ _

private lemma multiplicative (W : WeierstrassCurve ℚ) : W.LFunction.IsMultiplicative := by
  unfold LFunction
  refine isMultiplicative_eulerProduct _ (fun v ↦ ?_)
  unfold localEulerFactor
  apply isMultiplicative_ofPowerSeries_of_isPrimePow
  · rw [norm_eq_prime v]
    exact ⟨Rat.HeightOneSpectrum.primesEquiv v, 1,
      Nat.prime_iff.mp (Rat.HeightOneSpectrum.primesEquiv v).property, Nat.one_pos, pow_one _⟩
  · simp [localPowerSeries]

private lemma eval_prime_power (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    W.LFunction ((Rat.HeightOneSpectrum.primesEquiv v : ℕ)^k) =
      ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)).coeff k := by
  let q := fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  have hq (v : HeightOneSpectrum (𝓞 ℚ)) : (q v).Prime := by
    change (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime
    rw [norm_eq_prime v]
    exact (Rat.HeightOneSpectrum.primesEquiv v).property
  have hInj : Function.Injective q := by
    intro v w h
    apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    apply Subtype.ext
    exact (norm_eq_prime v).symm.trans (h.trans (norm_eq_prime w))
  let : Northcott q := ⟨fun n ↦ (Set.finite_Iic n).preimage hInj.injOn⟩
  rw [← norm_eq_prime v]
  exact euler_prime_power q hq hInj
    (fun w ↦ (W.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
    (fun w ↦ by simp [localPowerSeries]) v k

private lemma prime_power_bound (W : WeierstrassCurve ℚ) {q : ℕ} (hq : q.Prime) (k : ℕ) :
    |(W.LFunction (q^k) : ℝ)| ≤ ((q : ℝ)+1)^k := by
  obtain ⟨v,hv⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨q,hq⟩
  have hqv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = q := congrArg Subtype.val hv
  rw [← hqv, eval_prime_power]
  obtain ⟨a,b,ha,hb,hP⟩ := local_quadratic W v
  simp only [localPowerSeries, hP, Polynomial.coe_one, Polynomial.coe_sub, Polynomial.coe_add,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  exact inverse_quadratic_bound _ a b ha hb k

private lemma base_bound (x : ℝ) (hx : 2 ≤ x) : x+1 ≤ x^(7/4 : ℝ) := by
  have hx₀ : 0 ≤ x := by linarith
  have hscale : (3/2 : ℝ) ≤ x^(3/4 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 3/2) (Real.rpow_nonneg hx₀ _) (by decide : (4:ℕ) ≠ 0)).mp
    calc
      (3/2 : ℝ)^4 ≤ (2 : ℝ)^3 := by norm_num
      _ ≤ x^3 := pow_le_pow_left₀ (by norm_num) hx _
      _ = (x^(3/4 : ℝ))^4 := by
        rw [← Real.rpow_mul_natCast hx₀]
        have h : (3/4 : ℝ)*(↑(4:ℕ):ℝ) = (↑(3:ℕ):ℝ) := by norm_num
        rw [h, Real.rpow_natCast]
  calc
    x+1 ≤ x*(3/2) := by linarith
    _ ≤ x*x^(3/4:ℝ) := mul_le_mul_of_nonneg_left hscale hx₀
    _ = x^(7/4:ℝ) := by
      calc x*x^(3/4:ℝ) = x^(1:ℝ) * x^(3/4:ℝ) := by rw [Real.rpow_one]
        _ = x^(7/4:ℝ) := by
          rw [← Real.rpow_add (by linarith : 0 < x)]
          norm_num

private lemma global_bound (W : WeierstrassCurve ℚ) (n : ℕ) (hn : n ≠ 0) :
    |(W.LFunction n : ℝ)| ≤ (n : ℝ)^(7/4 : ℝ) := by
  have hpair : ((n.primeFactors : Finset ℕ) : Set ℕ).Pairwise
      (fun i j => (i^n.factorization i).Coprime (j^n.factorization j)) := by
    intro i hi j hj hij
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi) (Nat.prime_of_mem_primeFactors hj)).mpr hij).pow _ _
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hn]
  rw [(multiplicative W).map_prod _ _ hpair, Int.cast_prod, Finset.abs_prod]
  calc
    _ ≤ ∏ q ∈ n.primeFactors, (((q : ℝ)^(n.factorization q))^(7/4 : ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _)
      intro q hq
      have hpr := Nat.prime_of_mem_primeFactors hq
      have hp := prime_power_bound W hpr (n.factorization q)
      have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (q:ℝ)+1)
        (base_bound (q:ℝ) (by exact_mod_cast hpr.two_le)) (n.factorization q)
      rw [← Real.rpow_mul_natCast (by positivity), mul_comm, Real.rpow_natCast_mul (by positivity)] at hh
      exact hp.trans hh
    _ = _ := by
      rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
      have he : (∏ q ∈ n.primeFactors, (q : ℝ)^(n.factorization q)) = (n : ℝ) := by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
      rw [he]

/-- Absolute summability at 3 uses only prime-power recurrences and a vertical-fibre bound. -/
lemma summable_at_three (E : WeierstrassCurve ℚ) :
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3 := by
  apply LSeriesSummable_of_le_const_mul_rpow (x := (11/4 : ℝ)) (by norm_num)
  refine ⟨1, fun n hn ↦ ?_⟩
  simpa only [one_mul, show (11/4 : ℝ)-1 = 7/4 by norm_num, Complex.norm_intCast] using global_bound E n hn

private lemma parity {F u : ℂ → ℂ} {a e : ℕ} (he : e < 2)
    (hF : AnalyticAt ℂ F 1) (hu : AnalyticAt ℂ u 1) (hu0 : u 1 ≠ 0)
    (ho : analyticOrderAt F 1 = a)
    (hreflect : (fun z ↦ (u * F) (2-z)) =ᶠ[𝓝 1] fun z ↦ (-1 : ℂ)^e * (u * F) z) :
    a % 2 = e := by
  have ho' : analyticOrderAt (u * F) 1 = a := by
    rw [analyticOrderAt_mul hu hF, hu.analyticOrderAt_eq_zero.mpr hu0, zero_add, ho]
  have hn := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hu.mul hF)).mp ho').2
  have hh := hreflect.iteratedDeriv_eq a
  rw [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field] at hh
  have hs : (-1 : ℂ)^a = (-1 : ℂ)^e := by
    apply mul_right_cancel₀ hn
    simpa only [smul_eq_mul, show (2:ℂ)-1 = 1 by norm_num] using hh
  have ha : a % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [neg_one_pow_eq_pow_mod_two a] at hs
  interval_cases (a%2) <;> interval_cases e <;> norm_num at hs <;> rfl

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2 (central_derivative_diagonal)
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1 (gammaUnit)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1.H2 := by
  intro hpos hneg E _ F N e hF hN he B hFE a T hstart j hj _
  have hagree : F =ᶠ[𝓝 4] LSeries a := by
    filter_upwards [(Complex.isOpen_re_gt (3/2)).mem_nhds (by norm_num : (3/2 : ℝ) < (4 : ℂ).re)] with z hz
    exact hF.2 z hz
  have hlim (k : ℕ) : Tendsto (T k) atTop (𝓝 (iteratedDeriv k F 1)) :=
    central_derivative_diagonal (fun z ↦ (hF.1 z).differentiableAt) hagree (summable_at_three E) k
  have hlo (k : ℕ) (hk : k < 2) : iteratedDeriv k F 1 = 0 :=
    tendsto_nhds_unique (hlim k) (hstart k hk)
  suffices hz : iteratedDeriv j F 1 = 0 by simpa only [hz] using hlim j
  by_cases ht : analyticOrderAt F 1 = ⊤
  · have hlocal : F =ᶠ[𝓝 (1:ℂ)] (fun _ : ℂ ↦ (0 : ℂ)) := analyticOrderAt_eq_top.mp ht
    simpa using hlocal.iteratedDeriv_eq j
  · let k := analyticOrderNatAt F 1
    have hk : analyticOrderAt F 1 = k := (Nat.cast_analyticOrderNatAt ht).symm
    obtain ⟨hlow, hne⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hF.1 1)).mp hk
    apply hlow j
    have hmin : 2 ≤ k := by by_contra! h; exact hne (hlo k h)
    suffices hr : Module.finrank ℤ E.Point ≤ k from hj.trans_le hr
    by_contra! hr
    have hbound : (Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt F 1 := by
      interval_cases e
      · exact hpos E F N hF hN (by omega) (by simpa using hlo 0 (by decide))
          (by simpa only [pow_zero, one_mul] using hFE)
      · obtain ⟨hu, hu0⟩ := gammaUnit N
        have hpar := parity (by decide : 1 < 2) (hF.1 1) hu hu0 hk hFE
        exact hneg E F N hF hN (by omega) (by simpa only [iteratedDeriv_one] using hlo 1 (by decide))
          (by simpa only [pow_one, neg_one_mul] using hFE)
    rw [hk, ENat.natCast_le_natCast] at hbound
    omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R1
