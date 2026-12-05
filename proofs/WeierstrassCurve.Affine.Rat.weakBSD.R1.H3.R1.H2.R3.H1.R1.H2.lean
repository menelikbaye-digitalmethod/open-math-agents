import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H1.R1
-- Credit: @guiwi
-- The residue-field count, the Northcott instance and the Euler-product evaluation follow
-- the sibling reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R1.

namespace OMA.HeckeRecursion

open IsDedekindDomain NumberField ArithmeticFunction Filter

/-- The residue field of the completion of `ℚ` at `v` has `p` elements. -/
lemma residue_card_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).val := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact p.val.Prime := ⟨p.property⟩
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let f := (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv).trans
    (PadicInt.residueField (p := p.val))
  rw [Nat.card_congr f.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

/-- A rational number whose denominator is prime to `p` is integral at `p`. -/
lemma integral_of_not_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ)
    (hx : ¬ (Rat.HeightOneSpectrum.primesEquiv v).val ∣ x.den) :
    ∃ r : v.adicCompletionIntegers ℚ,
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) r =
        algebraMap ℚ (v.adicCompletion ℚ) x := by
  let : Fact (Rat.HeightOneSpectrum.primesEquiv v).val.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  refine ⟨⟨algebraMap ℚ (v.adicCompletion ℚ) x, ?_⟩, rfl⟩
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  have h := (Rat.HeightOneSpectrum.valuation_equiv_padicValuation v).le_one_iff_le_one (x := x)
  rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h
  exact h.2 (Rat.padicValuation_le_one_iff.2 hx)

/-- If the coefficients and the discriminant of `E` together with its inverse are
integral at `p`, the minimal model over the completion has good reduction. -/
lemma hasGoodReduction (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    (h₁ : ¬ (Rat.HeightOneSpectrum.primesEquiv v).val ∣ E.a₁.den)
    (h₂ : ¬ (Rat.HeightOneSpectrum.primesEquiv v).val ∣ E.a₂.den)
    (h₃ : ¬ (Rat.HeightOneSpectrum.primesEquiv v).val ∣ E.a₃.den)
    (h₄ : ¬ (Rat.HeightOneSpectrum.primesEquiv v).val ∣ E.a₄.den)
    (h₆ : ¬ (Rat.HeightOneSpectrum.primesEquiv v).val ∣ E.a₆.den)
    (hΔ : ¬ (Rat.HeightOneSpectrum.primesEquiv v).val ∣ E.Δ.den)
    (hΔ' : ¬ (Rat.HeightOneSpectrum.primesEquiv v).val ∣ E.Δ⁻¹.den) (hE : E.Δ ≠ 0) :
    ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  classical
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W := E.baseChange K
  have hW : WeierstrassCurve.IsIntegral R W := by
    apply WeierstrassCurve.isIntegral_of_exists_lift
    · exact integral_of_not_dvd v _ h₁
    · exact integral_of_not_dvd v _ h₂
    · exact integral_of_not_dvd v _ h₃
    · exact integral_of_not_dvd v _ h₄
    · exact integral_of_not_dvd v _ h₆
  obtain ⟨r, hr⟩ := integral_of_not_dvd v _ hΔ
  obtain ⟨s, hs⟩ := integral_of_not_dvd v _ hΔ'
  have hrs : r * s = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, hr, hs, ← map_mul, mul_inv_cancel₀ hE, map_one, map_one]
  have hWΔ : W.Δ = algebraMap R K r := by
    change (E.map (algebraMap ℚ K)).Δ = _
    rw [WeierstrassCurve.map_Δ, hr]
  have hval : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1 := by
    rw [hWΔ, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact fun h => (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h ⟨⟨r, s, hrs, by rw [mul_comm]; exact hrs⟩, rfl⟩)
  let C₀ := (W.exists_isMinimal R).choose
  have hmin : WeierstrassCurve.IsMinimal R (W.minimal R) := inferInstance
  have hback : C₀⁻¹ • W.minimal R = W := by
    change C₀⁻¹ • (C₀ • W) = W
    rw [smul_smul, inv_mul_cancel, one_smul]
  have hfW : (WeierstrassCurve.valuation_Δ_aux R W).1 = 1 := by
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral, hval]
  have hfW' : (WeierstrassCurve.valuation_Δ_aux R (W.minimal R)).1 =
      HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ :=
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R _
  have key := hmin.val_Δ_maximal.2 (j := C₀⁻¹) (by beta_reduce; rw [hback]; exact hW) (by
    beta_reduce; rw [hback, ← Subtype.coe_le_coe, hfW]
    exact (WeierstrassCurve.valuation_Δ_aux R _).2)
  beta_reduce at key
  rw [hback, one_smul, ← Subtype.coe_le_coe, hfW, hfW'] at key
  refine (WeierstrassCurve.hasGoodReduction_iff _ _).2 ⟨hmin, le_antisymm ?_ key⟩
  rw [← hfW']
  exact (WeierstrassCurve.valuation_Δ_aux R _).2

/-- Multiplication of arithmetic functions preserves vanishing at multiples of `p`. -/
lemma mul_away {p : ℕ} (hp : p.Prime) (a b : ArithmeticFunction ℤ)
    (ha : ∀ n, p ∣ n → a n = 0) (hb : ∀ n, p ∣ n → b n = 0) :
    ∀ n, p ∣ n → (a * b) n = 0 := by
  intro n hn
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1] at hn
  rcases hp.dvd_mul.mp hn with h | h
  · simp [ha _ h]
  · simp [hb _ h]

/-- The coefficient of the L-function at `p ^ k` is the `k`-th coefficient of the local
power series at `p`. -/
lemma LFunction_prime_pow (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    E.LFunction ((Rat.HeightOneSpectrum.primesEquiv v).val ^ k) =
      PowerSeries.coeff k
        ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
  classical
  let P := fun w : HeightOneSpectrum (𝓞 ℚ) => (Rat.HeightOneSpectrum.primesEquiv w).val
  let A := fun w : HeightOneSpectrum (𝓞 ℚ) =>
    (E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ)
  have hP : Function.Injective P :=
    Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
  let : Northcott P := ⟨fun m => (Set.finite_Iic m).preimage hP.injOn⟩
  have hprime (w) : (P w).Prime := (Rat.HeightOneSpectrum.primesEquiv w).property
  have hc (w) : (A w).constantCoeff = 1 := by simp [A, WeierstrassCurve.localPowerSeries]
  have he : E.LFunction = eulerProduct (fun w => ofPowerSeries (P w) (A w)) := by
    unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
    simp only [residue_card_eq, P, A]
  obtain ⟨s, hs, hvs⟩ := ((tendsTo_eulerProduct_ofPowerSeries P A hc (P v ^ k)).and
    (eventually_ge_atTop {v})).exists
  change E.LFunction (P v ^ k) = _
  rw [he, ← hs, ← Finset.mul_prod_erase s _ (hvs (Finset.mem_singleton_self v))]
  have hloc (w) (hw : w ≠ v) (m) (hm : P v ∣ m) : ofPowerSeries (P w) (A w) m = 0 := by
    rw [ofPowerSeries_apply (hprime w).one_lt]
    by_cases hh : m ∈ Set.range (fun j : ℕ => P w ^ j)
    · obtain ⟨j, rfl⟩ := hh
      exact absurd (hP (Nat.prime_eq_prime_of_dvd_pow (hprime v) (hprime w) hm).symm) hw
    · rw [Function.extend_apply' _ _ _ hh, Pi.zero_apply]
  have hG : ∀ t : Finset (HeightOneSpectrum (𝓞 ℚ)), v ∉ t → ∀ m, P v ∣ m →
      (∏ w ∈ t, ofPowerSeries (P w) (A w)) m = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ m hm => one_apply_ne (fun h => (hprime v).not_dvd_one (h ▸ hm))
    | @insert w t hw ih =>
      intro hv
      rw [Finset.prod_insert hw]
      exact mul_away (hprime v) _ _ (hloc w (fun h => hv (h ▸ Finset.mem_insert_self w t)))
        (ih (fun h => hv (Finset.mem_insert_of_mem h)))
  have hG1 : (∏ w ∈ s.erase v, ofPowerSeries (P w) (A w)) 1 = 1 :=
    (isMultiplicative_finsetProd _ _ fun w _ =>
      isMultiplicative_ofPowerSeries_of_isPrimePow _ (hprime w).isPrimePow _ (hc w)).map_one
  rw [mul_apply, Finset.sum_eq_single (P v ^ k, 1)]
  · rw [hG1, mul_one, ofPowerSeries_apply_pow (hprime v).one_lt]
  · intro x hx hne
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have hd : x.2 ∣ P v ^ k := Dvd.intro_left _ hx'.1
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (hprime v)).mp hd
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact absurd (Prod.ext (by simpa [hj] using hx'.1) (by simpa using hj)) hne
    · rw [hG _ (Finset.notMem_erase v s) x.2 (hj ▸ dvd_pow_self _ hj0.ne'), mul_zero]
  · intro h
    exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero _ (hprime v).ne_zero⟩) h

/-- Coefficients of the inverse of `1 - a X + q X ^ 2` satisfy the two-term recursion. -/
lemma coeff_recursion (a q : ℤ) (A : PowerSeries ℤ)
    (h : (((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ)
      : PowerSeries ℤ)) * A = 1) (k : ℕ) :
    PowerSeries.coeff (k + 2) A =
      PowerSeries.coeff 1 A * PowerSeries.coeff (k + 1) A - q * PowerSeries.coeff k A := by
  have hc (n : ℕ) := congrArg (PowerSeries.coeff n) h
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, add_mul, sub_mul, one_mul,
    mul_assoc, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one] at hc
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc (k + 2)
  simp [PowerSeries.coeff_succ_X_mul] at h0 h1 h2
  rw [h0, mul_one] at h1
  linear_combination h2 - PowerSeries.coeff (k + 1) A * h1

end OMA.HeckeRecursion

open IsDedekindDomain NumberField in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1.H2 := by
  intro E _
  let B := E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den * E.Δ.den * E.Δ⁻¹.den
  refine ⟨B, by positivity, fun p hp hcop k => ?_⟩
  have hnd : ∀ d, d ∣ B → ¬ p ∣ d := fun d hd h =>
    (Nat.Prime.coprime_iff_not_dvd hp).1 hcop (h.trans hd)
  obtain ⟨v, rfl⟩ : ∃ v : HeightOneSpectrum (𝓞 ℚ),
      (Rat.HeightOneSpectrum.primesEquiv v).val = p :=
    ⟨Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes),
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩
  have hE : E.Δ ≠ 0 := (WeierstrassCurve.IsElliptic.isUnit (W := E)).ne_zero
  have hgood := OMA.HeckeRecursion.hasGoodReduction E v
    (hnd _ ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _))
    (hnd _ ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _))
    (hnd _ (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
    (hnd _ ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
    (hnd _ (((dvd_mul_left _ _).mul_right _).mul_right _))
    (hnd _ ((dvd_mul_left _ _).mul_right _))
    (hnd _ (dvd_mul_left _ _)) hE
  have h1 := OMA.HeckeRecursion.LFunction_prime_pow E v 1
  rw [pow_one] at h1
  rw [h1, OMA.HeckeRecursion.LFunction_prime_pow, OMA.HeckeRecursion.LFunction_prime_pow,
    OMA.HeckeRecursion.LFunction_prime_pow, ← OMA.HeckeRecursion.residue_card_eq v]
  have hpoly := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1.localPolynomial_coeff_zero
    (R := v.adicCompletionIntegers ℚ) (E.baseChange (v.adicCompletion ℚ))
  have hmul := PowerSeries.mul_invOfUnit
    (((E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) :
      Polynomial ℤ) : PowerSeries ℤ) 1 (by rw [Polynomial.constantCoeff_coe, hpoly]; rfl)
  change _ * (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ) = 1
    at hmul
  unfold WeierstrassCurve.localPolynomial at hmul
  rw [if_pos hgood] at hmul
  exact OMA.HeckeRecursion.coeff_recursion _ _ _ hmul k
