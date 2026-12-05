import OMAStatements.S_mo_369684

/- Crux. Put E = exp(X) and F = exp(X²) in ℚ[[X]].
For every finite set S of pairs of natural numbers and every family
p : ℕ × ℕ → ℚ[X], if ∑ i ∈ S, p(i) E^(i.1) F^(i.2) = 0 in ℚ[[X]],
then for every i ∈ S we have p(i) = 0.

The MathOverflow answer uses discrete formal smoothness under an additional
essentially finite type hypothesis. For the unrestricted statement take
the valuation ring A of ℚ(X,E+F) inside ℚ[[X]], set t = 1-(1+X)^4,
take R = A[[U,V]][S]/(S^4-t+U), and use I=(U,V).
The quotient B is A[S]/(S^4-t). The crux makes the derivative of E+F
transcendental over Frac(A), so every ℚ-derivation B → B is zero.
The common constants for derivations of B[[U,V]] are B.
The ring R is already I-adically complete by its finite free basis.
The common constants in R are A, as follows by differentiating in V
and in S with U=t-S^4, then using coefficient recurrences. Fermat's theorem at exponent four
separates A from B because Frac(A) is purely transcendental over ℚ. -/

namespace OMA.Mo369684

open scoped Polynomial
open Polynomial Module

private noncomputable def e : PowerSeries ℚ := PowerSeries.exp ℚ

private noncomputable def f : PowerSeries ℚ :=
  PowerSeries.expand 2 (by decide) e

private theorem deriv_e : PowerSeries.derivative ℚ e = e :=
  PowerSeries.derivative_exp ℚ

private theorem deriv_f :
    PowerSeries.derivative ℚ f = 2 * PowerSeries.X * f := by
  have hs : PowerSeries.HasSubst (PowerSeries.X (R := ℚ) ^ 2) :=
    PowerSeries.HasSubst.X_pow (by decide)
  rw [f, PowerSeries.expand_apply, PowerSeries.derivative_subst hs,
    deriv_e, PowerSeries.derivative_pow, PowerSeries.derivative_X]
  ring

private noncomputable def eigenvalue (i : ℕ × ℕ) : ℚ[X] :=
  C (i.1 : ℚ) + C (2 * (i.2 : ℚ)) * X

private theorem eigenvalue_injective : Function.Injective eigenvalue := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have h₀ := congrArg (fun p : ℚ[X] => p.coeff 0) h
  have h₁ := congrArg (fun p : ℚ[X] => p.coeff 1) h
  simp [eigenvalue] at h₀ h₁
  exact Prod.ext (by exact_mod_cast h₀) (by exact_mod_cast h₁)

private noncomputable def eigenvector (i : ℕ × ℕ) : PowerSeries ℚ :=
  e ^ i.1 * f ^ i.2

private theorem eigenvector_ne_zero (i : ℕ × ℕ) : eigenvector i ≠ 0 := by
  have he : e ≠ 0 := (PowerSeries.isUnit_exp ℚ).ne_zero
  have hf : f ≠ 0 := by
    intro h
    have h' := congrArg PowerSeries.constantCoeff h
    simp [f, e] at h'
  exact mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hf)

private theorem deriv_eigenvector (i : ℕ × ℕ) :
    PowerSeries.derivative ℚ (eigenvector i) =
      (eigenvalue i : PowerSeries ℚ) * eigenvector i := by
  have power_identity (g : PowerSeries ℚ) (n : ℕ) :
      n * g ^ (n - 1) * g = n * g ^ n := by
    cases n with
    | zero => simp
    | succ n => simp [pow_succ, mul_assoc]
  have power_deriv (g a : PowerSeries ℚ) (h : PowerSeries.derivative ℚ g = a * g)
      (n : ℕ) : PowerSeries.derivative ℚ (g ^ n) = n * a * g ^ n := by
    rw [PowerSeries.derivative_pow, h]
    calc
      _ = a * (n * g ^ (n - 1) * g) := by ring
      _ = _ := by rw [power_identity]; ring
  have he := power_deriv e 1 (by simpa using deriv_e) i.1
  have hf := power_deriv f (2 * PowerSeries.X) deriv_f i.2
  rw [eigenvector, Derivation.leibniz, smul_eq_mul, smul_eq_mul, he, hf]
  have hC (n : ℕ) : PowerSeries.C (n : ℚ) = (n : PowerSeries ℚ) := map_natCast _ _
  have htwo : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := by simpa using hC 2
  simp only [eigenvalue, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, map_mul, hC, htwo]
  ring

private theorem no_polynomial_log_derivative
    (p q a : ℚ[X]) (hp : p ≠ 0) (hq : q ≠ 0) (ha : a ≠ 0) :
    q * p.derivative - q.derivative * p + a * (p * q) ≠ 0 := by
  intro h
  have heq : q.derivative * p - q * p.derivative = a * (p * q) := by
    linear_combination -h
  have h₁ : (q.derivative * p).degree < (p * q).degree := by
    rw [degree_mul, mul_comm p q, degree_mul]
    exact WithBot.add_lt_add_of_lt_of_le (fun h => hp (degree_eq_bot.mp h))
      (degree_derivative_lt hq) le_rfl
  have h₂ : (q * p.derivative).degree < (p * q).degree := by
    rw [mul_comm q, degree_mul, degree_mul]
    exact WithBot.add_lt_add_of_lt_of_le (fun h => hq (degree_eq_bot.mp h))
      (degree_derivative_lt hp) le_rfl
  have h₃ : (q.derivative * p - q * p.derivative).degree < (p * q).degree :=
    (degree_sub_le _ _).trans_lt (max_lt h₁ h₂)
  have h₄ : (p * q).degree ≤ (a * (p * q)).degree := by
    calc
      _ ≤ a.degree + (p * q).degree := le_add_of_nonneg_left (zero_le_degree_iff.mpr ha)
      _ = _ := degree_mul.symm
  exact (not_lt_of_ge h₄) (heq ▸ h₃)

private theorem crux (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℚ[X])
    (h : ∑ i ∈ s, (p i : PowerSeries ℚ) * eigenvector i = 0) :
    ∀ i ∈ s, p i = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    by_cases hpi : p i = 0
    · rw [Finset.sum_insert hi, hpi, Polynomial.coe_zero, zero_mul, zero_add] at h
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hpi
      · exact ih p h j hj
    · exfalso
      let q (j : ℕ × ℕ) : ℚ[X] :=
        p i * (p j).derivative - (p i).derivative * p j +
          (eigenvalue j - eigenvalue i) * (p j * p i)
      let a : PowerSeries ℚ :=
        ((p i).derivative : PowerSeries ℚ) + (eigenvalue i : PowerSeries ℚ) * p i
      have hterm (j : ℕ × ℕ) :
          (q j : PowerSeries ℚ) * eigenvector j =
            (p i : PowerSeries ℚ) * PowerSeries.derivative ℚ
              ((p j : PowerSeries ℚ) * eigenvector j) -
            a * ((p j : PowerSeries ℚ) * eigenvector j) := by
        simp only [q, a, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_coe,
          deriv_eigenvector, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul]
        ring
      have hD := congrArg (PowerSeries.derivative ℚ) h
      simp only [map_sum, map_zero] at hD
      have hsum : ∑ j ∈ insert i s, (q j : PowerSeries ℚ) * eigenvector j = 0 := by
        simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hD, h, mul_zero, sub_zero]
      have hqi : q i = 0 := by simp [q, mul_comm]
      rw [Finset.sum_insert hi, hqi, Polynomial.coe_zero, zero_mul, zero_add] at hsum
      have hz (j : ℕ × ℕ) (hj : j ∈ s) : p j = 0 := by
        by_contra hpj
        have hij : j ≠ i := fun hji => hi (hji ▸ hj)
        exact no_polynomial_log_derivative (p j) (p i) _
          hpj hpi (sub_ne_zero.mpr (fun hji => hij (eigenvalue_injective hji)))
          (ih q hsum j hj)
      rw [Finset.sum_insert hi, Finset.sum_eq_zero (fun j hj => by simp [hz j hj]),
        add_zero] at h
      exact (mul_ne_zero (fun hp => hpi (Polynomial.coe_injective ℚ (hp.trans
        Polynomial.coe_zero.symm))) (eigenvector_ne_zero i)) h

private noncomputable def expEval : MvPolynomial (Fin 2) ℚ[X] →+* PowerSeries ℚ :=
  MvPolynomial.eval₂Hom Polynomial.coeToPowerSeries.ringHom ![e, f]

private theorem expEval_injective : Function.Injective expEval := by
  classical
  apply (injective_iff_map_eq_zero expEval).mpr
  intro p hp
  let idx : (Fin 2 →₀ ℕ) ↪ ℕ × ℕ :=
    ⟨fun d => (d 0, d 1), fun d d' h => by
      ext j
      fin_cases j
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h⟩
  let coeffs : ℕ × ℕ → ℚ[X] := Function.extend idx (fun d => MvPolynomial.coeff d p) 0
  have hc (d : Fin 2 →₀ ℕ) : coeffs (idx d) = MvPolynomial.coeff d p :=
    idx.injective.extend_apply _ _ d
  have hm (d : Fin 2 →₀ ℕ) (r : ℚ[X]) :
      expEval (MvPolynomial.monomial d r) = (r : PowerSeries ℚ) * eigenvector (idx d) := by
    rw [expEval, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    rfl
  have hs : ∑ i ∈ p.support.map idx, (coeffs i : PowerSeries ℚ) * eigenvector i = 0 := by
    rw [Finset.sum_map]
    simp_rw [hc, ← hm, ← map_sum, ← MvPolynomial.as_sum]
    exact hp
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ p.support
  · rw [← hc]
    exact crux _ _ hs _ (Finset.mem_map.mpr ⟨d, hd, rfl⟩)
  · exact MvPolynomial.notMem_support_iff.mp hd

private abbrev Poly := Polynomial (Polynomial ℚ)

private noncomputable def intoExp : Poly →+* MvPolynomial (Fin 2) ℚ[X] :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1)

private noncomputable def expSumEval : Poly →+* PowerSeries ℚ :=
  expEval.comp intoExp

private noncomputable def setSecondZero : MvPolynomial (Fin 2) ℚ[X] →+* Poly :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]

private theorem setSecondZero_comp_intoExp :
    setSecondZero.comp intoExp = RingHom.id Poly := by
  apply Polynomial.ringHom_ext
  · intro r
    simp [intoExp, setSecondZero]
  · simp [intoExp, setSecondZero]

private theorem setSecondZero_intoExp (p : Poly) : setSecondZero (intoExp p) = p :=
  DFunLike.congr_fun setSecondZero_comp_intoExp p

private theorem expSumEval_injective : Function.Injective expSumEval := by
  intro p q h
  have hh : intoExp p = intoExp q := expEval_injective h
  simpa only [setSecondZero_intoExp] using congrArg setSecondZero hh

private theorem f_not_div (p q : Poly) (hp : p ≠ 0) :
    f * expSumEval p ≠ expSumEval q := by
  intro h
  have hX : expEval (MvPolynomial.X 1) = f := by simp [expEval]
  have hh : MvPolynomial.X 1 * intoExp p = intoExp q :=
    expEval_injective (by simp only [map_mul, hX]; exact h)
  have hz : setSecondZero (MvPolynomial.X 1) = 0 := by simp [setSecondZero]
  have hq : q = 0 := by
    simpa only [map_mul, hz, zero_mul, setSecondZero_intoExp] using
      (congrArg setSecondZero hh).symm
  rw [hq, map_zero, mul_eq_zero] at h
  exact h.elim (fun h' => by
    have hz := congrArg PowerSeries.constantCoeff h'
    simp [f, e] at hz) (fun h' => hp (expSumEval_injective (h'.trans (map_zero _).symm)))

private theorem flt_polynomial {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    (hflt : FermatLastTheoremWith K 4) : FermatLastTheoremWith K[X] 4 := by
  intro a b c ha hb hc h
  obtain ⟨z, hz⟩ : ∃ z : K, ((a * b) * c).eval z ≠ 0 := by
    by_contra hn
    push Not at hn
    exact mul_ne_zero (mul_ne_zero ha hb) hc (Polynomial.zero_of_eval_zero _ hn)
  simp only [eval_mul, mul_ne_zero_iff] at hz
  have hh := congrArg (Polynomial.evalRingHom z) h
  simp only [map_add, map_pow, Polynomial.coe_evalRingHom] at hh
  exact hflt _ _ _ hz.1.1 hz.1.2 hz.2 hh

private theorem flt_fraction {P K : Type*} [CommRing P] [IsDomain P]
    [Field K] [Algebra P K] [IsFractionRing P K]
    (hflt : FermatLastTheoremWith P 4) : FermatLastTheoremWith K 4 := by
  intro a b c ha hb hc h
  obtain ⟨a₀, a₁, h₁, rfl⟩ := IsFractionRing.div_surjective P a
  obtain ⟨b₀, b₁, h₂, rfl⟩ := IsFractionRing.div_surjective P b
  obtain ⟨c₀, c₁, h₃, rfl⟩ := IsFractionRing.div_surjective P c
  replace h₁ := nonZeroDivisors.ne_zero h₁
  replace h₂ := nonZeroDivisors.ne_zero h₂
  replace h₃ := nonZeroDivisors.ne_zero h₃
  let m := algebraMap P K
  have a₀ne : a₀ ≠ 0 := fun h' => ha (by simp [h'])
  have b₀ne : b₀ ≠ 0 := fun h' => hb (by simp [h'])
  have c₀ne : c₀ ≠ 0 := fun h' => hc (by simp [h'])
  have hinj : Function.Injective m := IsFractionRing.injective P K
  have ha₁ : m a₁ ≠ 0 := fun hz => h₁ (hinj (hz.trans (map_zero _).symm))
  have hb₁ : m b₁ ≠ 0 := fun hz => h₂ (hinj (hz.trans (map_zero _).symm))
  have hc₁ : m c₁ ≠ 0 := fun hz => h₃ (hinj (hz.trans (map_zero _).symm))
  apply hflt (a₀ * b₁ * c₁) (b₀ * a₁ * c₁) (c₀ * a₁ * b₁)
    (mul_ne_zero (mul_ne_zero a₀ne h₂) h₃)
    (mul_ne_zero (mul_ne_zero b₀ne h₁) h₃)
    (mul_ne_zero (mul_ne_zero c₀ne h₁) h₂)
  apply hinj
  simp only [map_add, map_pow, map_mul]
  change (m a₀ / m a₁) ^ 4 + (m b₀ / m b₁) ^ 4 = (m c₀ / m c₁) ^ 4 at h
  field_simp at h
  linear_combination h

private abbrev K := FractionRing Poly

private noncomputable def intoL : PowerSeries ℚ →+* LaurentSeries ℚ :=
  HahnSeries.ofPowerSeries ℤ ℚ

private theorem intoL_injective : Function.Injective intoL :=
  HahnSeries.ofPowerSeries_injective

private noncomputable def intoKSeries : K →+* LaurentSeries ℚ :=
  IsFractionRing.lift (g := intoL.comp expSumEval)
    (intoL_injective.comp expSumEval_injective)

private theorem intoKSeries_map (p : Poly) :
    intoKSeries (algebraMap Poly K p) = intoL (expSumEval p) :=
  IsFractionRing.lift_algebraMap (g := intoL.comp expSumEval)
    (intoL_injective.comp expSumEval_injective) p

private noncomputable def coeffSubalg : Subalgebra ℚ (PowerSeries ℚ) :=
  intoKSeries.toRatAlgHom.range.comap intoL.toRatAlgHom

private abbrev A := ↥coeffSubalg

private noncomputable def ofPoly : ℚ[X] →+* A := RingHom.codRestrict
    Polynomial.coeToPowerSeries.ringHom coeffSubalg.toSubring (fun p => by
  refine ⟨algebraMap Poly K (Polynomial.C p), ?_⟩
  change intoKSeries (algebraMap Poly K (Polynomial.C p)) = intoL _
  rw [intoKSeries_map]
  simp [expSumEval, intoExp, expEval])

private noncomputable def z : A := ofPoly Polynomial.X

private theorem coe_z : (z : PowerSeries ℚ) = PowerSeries.X :=
  Polynomial.coe_X

private noncomputable def w : A := ⟨e + f, by
  refine ⟨algebraMap Poly K Polynomial.X, ?_⟩
  change intoKSeries (algebraMap Poly K Polynomial.X) = intoL (e + f)
  rw [intoKSeries_map]
  simp [expSumEval, intoExp, expEval]⟩

private theorem f_not_range : intoL f ∉ intoKSeries.range := by
  rintro ⟨v, hv⟩
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective Poly v
  have hq' := nonZeroDivisors.ne_zero hq
  have hne : intoL (expSumEval q) ≠ 0 :=
    fun h => hq' ((intoL_injective.comp expSumEval_injective) (h.trans (map_zero
      (intoL.comp expSumEval)).symm))
  rw [map_div₀, intoKSeries_map, intoKSeries_map, div_eq_iff hne, ← map_mul] at hv
  exact f_not_div q p hq' (intoL_injective hv.symm)

set_option maxHeartbeats 800000 in
private theorem deriv_w_not_range :
    intoL (PowerSeries.derivative ℚ (w : PowerSeries ℚ)) ∉ intoKSeries.range := by
  rintro ⟨v, hv⟩
  obtain ⟨v₀, hv₀⟩ := w.2
  obtain ⟨v₁, hv₁⟩ := ((2 : A) * z - 1).2
  change intoKSeries v₀ = intoL (e + f) at hv₀
  change intoKSeries v₁ = intoL (((2 : A) * z - 1 : A) : PowerSeries ℚ) at hv₁
  rw [show (((2 : A) * z - 1 : A) : PowerSeries ℚ) = 2 * PowerSeries.X - 1 by
    rw [← coe_z]; rfl] at hv₁
  have hne : intoKSeries v₁ ≠ 0 := by
    rw [hv₁]
    intro h
    have h' := intoL_injective (h.trans (map_zero intoL).symm)
    have hh := congrArg PowerSeries.constantCoeff h'
    simp at hh
  apply f_not_range
  refine ⟨(v - v₀) / v₁, ?_⟩
  rw [map_div₀, div_eq_iff hne, map_sub, hv, hv₀, hv₁, ← map_sub, ← map_mul]
  congr 1
  change PowerSeries.derivative ℚ (e + f) - (e + f) =
    f * (2 * PowerSeries.X - 1)
  rw [map_add, deriv_e, deriv_f]
  ring

private theorem coeff_dvd_descend {a b : A} (hne : b ≠ 0) (g : PowerSeries ℚ)
    (h : (a : PowerSeries ℚ) = (b : PowerSeries ℚ) * g) : g ∈ coeffSubalg := by
  obtain ⟨a', ha⟩ := a.2
  obtain ⟨b', hb⟩ := b.2
  change intoKSeries a' = intoL (a : PowerSeries ℚ) at ha
  change intoKSeries b' = intoL (b : PowerSeries ℚ) at hb
  have hbne : intoKSeries b' ≠ 0 := by
    rw [hb]
    exact fun hz => hne (Subtype.ext (intoL_injective (hz.trans (map_zero intoL).symm)))
  refine ⟨a' / b', ?_⟩
  change intoKSeries (a' / b') = intoL g
  rw [map_div₀, div_eq_iff hbne, ha, hb, ← map_mul, mul_comm, h]

private theorem coeff_isUnit {a : A} (h : IsUnit (a : PowerSeries ℚ)) : IsUnit a := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
  have ha : a ≠ 0 := fun hh => h.ne_zero (congrArg Subtype.val hh)
  have hb' : b ∈ coeffSubalg := coeff_dvd_descend (a := 1) ha b hb.symm
  exact isUnit_iff_exists_inv.mpr ⟨⟨b, hb'⟩, Subtype.ext hb⟩

private theorem z_irreducible : Irreducible z := by
  constructor
  · intro hz
    have hu : IsUnit (z : PowerSeries ℚ) := hz.map coeffSubalg.val
    rw [coe_z] at hu
    exact PowerSeries.X_irreducible.not_isUnit hu
  · intro a b hab
    have hh : (PowerSeries.X : PowerSeries ℚ) = (a : PowerSeries ℚ) * b :=
      coe_z.symm.trans (congrArg Subtype.val hab)
    exact (PowerSeries.X_irreducible.isUnit_or_isUnit hh).imp coeff_isUnit coeff_isUnit

private theorem coeff_factorization :
    IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization A := by
  refine ⟨z, z_irreducible, ?_⟩
  · intro a ha
    have ha' : (a : PowerSeries ℚ) ≠ 0 := fun hh => ha (Subtype.ext hh)
    let n := (a : PowerSeries ℚ).order.toNat
    let u := PowerSeries.Unit_of_divided_by_X_pow_order (a : PowerSeries ℚ)
    have h : (a : PowerSeries ℚ) = (z ^ n : A).val * (u : PowerSeries ℚ) := by
      simpa only [Subalgebra.coe_pow, coe_z, u, n,
        PowerSeries.Unit_of_divided_by_X_pow_order_nonzero ha'] using
        (PowerSeries.X_pow_order_mul_divXPowOrder (f := (a : PowerSeries ℚ))).symm
    have hz : z ≠ 0 := fun hh => PowerSeries.X_ne_zero (coe_z.symm.trans
      (congrArg Subtype.val hh))
    let b : A := ⟨u, coeff_dvd_descend (pow_ne_zero _ hz) u h⟩
    obtain ⟨v, hv⟩ := coeff_isUnit (a := b) u.isUnit
    exact ⟨n, v, by rw [hv]; exact Subtype.ext h.symm⟩

private instance : IsDiscreteValuationRing A :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization coeff_factorization

private theorem flt_A : FermatLastTheoremWith A 4 := by
  intro a b c ha hb hc h
  obtain ⟨a', ha'⟩ := a.2
  obtain ⟨b', hb'⟩ := b.2
  obtain ⟨c', hc'⟩ := c.2
  change intoKSeries a' = intoL (a : PowerSeries ℚ) at ha'
  change intoKSeries b' = intoL (b : PowerSeries ℚ) at hb'
  change intoKSeries c' = intoL (c : PowerSeries ℚ) at hc'
  have hn (u : A) (v : K) (hv : intoKSeries v = intoL (u : PowerSeries ℚ))
      (hu : u ≠ 0) : v ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv
    exact hu (Subtype.ext (intoL_injective (hv.symm.trans (map_zero _).symm)))
  apply flt_fraction (P := Poly) (flt_polynomial (flt_polynomial
    (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremFour))) a' b' c'
    (hn a a' ha' ha) (hn b b' hb' hb) (hn c c' hc' hc)
  apply intoKSeries.injective
  simp only [map_add, map_pow, ha', hb', hc']
  rw [← map_pow, ← map_pow, ← map_pow, ← map_add]
  exact congrArg (intoL.comp coeffSubalg.val.toRingHom) h

private noncomputable def t : A := 1 - (1 + z) ^ 4

private theorem t_uniformizer : IsLocalRing.maximalIdeal A = Ideal.span {t} := by
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer z).mp z_irreducible]
  let u : A := -4 - 6 * z - 4 * z ^ 2 - z ^ 3
  have hu : IsUnit u := by
    apply coeff_isUnit
    rw [PowerSeries.isUnit_iff_constantCoeff]
    apply isUnit_iff_ne_zero.mpr
    change PowerSeries.constantCoeff
      (-4 - 6 * (z : PowerSeries ℚ) - 4 * (z : PowerSeries ℚ) ^ 2 -
        (z : PowerSeries ℚ) ^ 3) ≠ 0
    rw [coe_z]
    norm_num [map_ofNat]
  have ht : t = z * u := by
    dsimp [t, u]
    ring
  rw [ht]
  exact Ideal.span_singleton_eq_span_singleton.mpr (associated_mul_unit_right z u hu)

private theorem t_ne_zero : t ≠ 0 := by
  intro ht
  have hm := t_uniformizer.trans (by simp [ht] : Ideal.span {t} = ⊥)
  exact z_irreducible.ne_zero (by
    have hz := Ideal.subset_span (Set.mem_singleton z :
      z ∈ ({z} : Set A))
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer z).mp z_irreducible,
      hm] at hz
    exact Ideal.mem_bot.mp hz)

private theorem z_dvd_of_series_dvd (a : A) (n : ℕ)
    (h : PowerSeries.X ^ n ∣ (a : PowerSeries ℚ)) : z ^ n ∣ a := by
  obtain ⟨b, hb⟩ := h
  rw [← coe_z, ← Subalgebra.coe_pow] at hb
  have hne := pow_ne_zero n z_irreducible.ne_zero
  exact ⟨⟨b, coeff_dvd_descend hne b hb⟩, Subtype.ext hb⟩

private theorem trunc_approx (a : A) (n : ℕ) :
    z ^ n ∣ a - ofPoly (PowerSeries.trunc n (a : PowerSeries ℚ)) := by
  apply z_dvd_of_series_dvd
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  change PowerSeries.coeff m ((a : PowerSeries ℚ) -
    ((PowerSeries.trunc n (a : PowerSeries ℚ) : ℚ[X]) : PowerSeries ℚ)) = 0
  simp [PowerSeries.coeff_trunc, hm]

private theorem derivation_eq_of_vanish_z (D : Derivation ℚ A (PowerSeries ℚ))
    (hz : D z = 0) (a : A) : D a = 0 := by
  have hp (p : ℚ[X]) : D (ofPoly p) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      have hc : ofPoly (Polynomial.C c) = algebraMap ℚ A c :=
        ofPoly.toRatAlgHom.commutes c
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hc, D.leibniz,
        D.map_algebraMap, D.leibniz_pow, show ofPoly X = z from rfl, hz]
      simp
  apply PowerSeries.ext
  intro n
  let p := PowerSeries.trunc (n + 1) (a : PowerSeries ℚ)
  obtain ⟨b, hb⟩ := trunc_approx a (n + 1)
  change a - ofPoly p = z ^ (n + 1) * b at hb
  have hd := congrArg D hb
  simp only [map_sub, hp, sub_zero, D.leibniz, D.leibniz_pow, hz, smul_zero,
    add_zero] at hd
  change D a = (z : PowerSeries ℚ) ^ (n + 1) * D b at hd
  rw [hd, coe_z, map_zero]
  exact (PowerSeries.X_pow_dvd_iff.mp ⟨D b, rfl⟩) n (Nat.lt_succ_self n)

private theorem derivation_series_formula (D : Derivation ℚ A (PowerSeries ℚ)) (a : A) :
    D a = D z * PowerSeries.derivative ℚ (a : PowerSeries ℚ) := by
  let D₀ := (PowerSeries.derivative ℚ).compAlgebraMap A
  have h (b : A) : D₀ b = PowerSeries.derivative ℚ (b : PowerSeries ℚ) := rfl
  have hzero : (D - D z • D₀) z = 0 := by
    change D z - D z * D₀ z = 0
    rw [h, coe_z, PowerSeries.derivative_X, mul_one, sub_self]
  exact sub_eq_zero.mp (derivation_eq_of_vanish_z _ hzero a)

private theorem all_coeff_derivations_zero (D : Derivation ℚ A A) (a : A) :
    D a = 0 := by
  let D₀ := (Algebra.linearMap A (PowerSeries ℚ)).compDer D
  have h (b : A) : (D b : PowerSeries ℚ) =
      (D z : PowerSeries ℚ) * PowerSeries.derivative ℚ (b : PowerSeries ℚ) :=
    derivation_series_formula D₀ b
  suffices hz : D z = 0 by
    apply Subtype.ext
    simpa [hz] using h a
  by_contra hz
  obtain ⟨a', ha'⟩ := (D z).2
  obtain ⟨b', hb'⟩ := (D w).2
  change intoKSeries a' = intoL (D z : PowerSeries ℚ) at ha'
  change intoKSeries b' = intoL (D w : PowerSeries ℚ) at hb'
  have hne : intoKSeries a' ≠ 0 := fun h' =>
    hz (Subtype.ext (intoL_injective ((ha'.symm.trans h').trans (map_zero _).symm)))
  apply deriv_w_not_range
  refine ⟨b' / a', ?_⟩
  rw [map_div₀, div_eq_iff hne, ha', hb', ← map_mul, mul_comm, h]

section Quartic

variable {C : Type*} [CommRing C] [Nontrivial C]

private noncomputable def quartic (a : C) : Polynomial C := X ^ 4 - Polynomial.C a

private abbrev Quartic (a : C) := AdjoinRoot (quartic a)

private noncomputable def qroot (a : C) : Quartic a := AdjoinRoot.root (quartic a)

omit [Nontrivial C] in
private theorem quartic_monic (a : C) : (quartic a).Monic :=
  Polynomial.monic_X_pow_sub_C _ (by decide)

private theorem quartic_natDegree (a : C) : (quartic a).natDegree = 4 :=
  Polynomial.natDegree_X_pow_sub_C

private noncomputable def qbasis (a : C) : Basis (Fin 4) C (Quartic a) :=
  (AdjoinRoot.powerBasis' (quartic_monic a)).basis.reindex
    (finCongr (quartic_natDegree a))

private theorem qbasis_apply (a : C) (i : Fin 4) :
    qbasis a i = qroot a ^ (i : ℕ) := by
  rw [qbasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

omit [Nontrivial C] in
private theorem qroot_pow (a : C) : qroot a ^ 4 = algebraMap C (Quartic a) a := by
  apply sub_eq_zero.mp
  have h := AdjoinRoot.eval₂_root (quartic a)
  change (X ^ 4 - Polynomial.C a).eval₂ (AdjoinRoot.of (quartic a)) (qroot a) = 0 at h
  simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, AdjoinRoot.algebraMap_eq] using h

omit [Nontrivial C] in
private theorem qmap_injective' [IsDomain C] (a : C) :
    Function.Injective (algebraMap C (Quartic a)) := by
  apply AdjoinRoot.of.injective_of_degree_ne_zero
  rw [degree_eq_natDegree (quartic_monic a).ne_zero, quartic_natDegree]
  decide

omit [Nontrivial C] in
private theorem qmap_mul_ne_zero (a r : C) (hr : r ≠ 0) [IsDomain C]
    (b : Quartic a) (hb : b ≠ 0) : algebraMap C (Quartic a) r * b ≠ 0 := by
  intro h
  rw [← Algebra.smul_def] at h
  apply hb
  apply (qbasis a).equivFun.injective
  funext i
  change ((qbasis a).coord i) b = ((qbasis a).coord i) 0
  have hi := congrArg ((qbasis a).coord i) h
  simp only [map_smul, smul_eq_mul, map_zero] at hi
  rw [map_zero]
  exact (mul_eq_zero.mp hi).resolve_left hr

end Quartic

private abbrev B := Quartic t

private theorem all_B_derivations_zero (D : Derivation ℚ B B) (b : B) :
    D b = 0 := by
  have hbase (a : A) : D (algebraMap A B a) = 0 := by
    apply (qbasis t).equivFun.injective
    funext i
    change (qbasis t).coord i (D (algebraMap A B a)) = (qbasis t).coord i 0
    rw [map_zero]
    exact all_coeff_derivations_zero ((qbasis t).coord i |>.compDer (D.compAlgebraMap A)) a
  have hr : D (qroot t) = 0 := by
    have h₁ : D (qroot t ^ 4) = 0 := by rw [qroot_pow, hbase]
    rw [D.leibniz_pow] at h₁
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, Nat.cast_ofNat, ← mul_assoc] at h₁
    have hu : IsUnit (4 : B) := by
      rw [← map_ofNat (algebraMap ℚ B)]
      exact (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℚ) ≠ 0)).map (algebraMap ℚ B)
    have h₂ : qroot t ^ 3 * D (qroot t) = 0 := by
      apply hu.mul_left_cancel
      rw [← mul_assoc, h₁, mul_zero]
    by_contra hn
    apply qmap_mul_ne_zero t t t_ne_zero _ hn
    rw [← qroot_pow]
    calc
      qroot t ^ 4 * D (qroot t) = qroot t * (qroot t ^ 3 * D (qroot t)) := by ring
      _ = 0 := by rw [h₂, mul_zero]
  calc
    D b = D (∑ i, (qbasis t).equivFun b i • qbasis t i) :=
      congrArg D ((qbasis t).sum_equivFun b).symm
    _ = 0 := by
      simp only [map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [Algebra.smul_def, qbasis_apply, D.leibniz, hbase, D.leibniz_pow, hr]
      simp

private theorem B_fermat_counterexample :
    ∃ a b c : B, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ^ 4 + b ^ 4 = c ^ 4 := by
  let m := algebraMap A B
  refine ⟨qroot t, m (1 + z), m 1, ?_, ?_, ?_, ?_⟩
  · intro h
    apply t_ne_zero
    apply qmap_injective' t
    rw [map_zero, ← qroot_pow, h]
    norm_num
  · intro h
    have hz : 1 + z = 0 := qmap_injective' t (h.trans (map_zero m).symm)
    have hh := congrArg (PowerSeries.constantCoeff.comp coeffSubalg.val.toRingHom) hz
    simp [RingHom.comp_apply, coe_z] at hh
  · exact fun h => one_ne_zero (qmap_injective' t (h.trans (map_zero m).symm))
  · rw [qroot_pow]
    change m t + m (1 + z) ^ 4 = m 1 ^ 4
    rw [← map_pow, ← map_pow, ← map_add]
    congr 1
    dsimp [t]
    ring

private abbrev D := PowerSeries (PowerSeries A)

private noncomputable def U : D := PowerSeries.X

private noncomputable def V : D := PowerSeries.C PowerSeries.X

private noncomputable def cD : A →+* D := PowerSeries.C.comp PowerSeries.C

private noncomputable def eD : D →+* A :=
  PowerSeries.constantCoeff.comp PowerSeries.constantCoeff

private theorem eD_cD (a : A) : eD (cD a) = a := by
  simp [eD, cD]

private theorem eD_U : eD U = 0 := by simp [eD, U]

private theorem eD_V : eD V = 0 := by simp [eD, V]

private noncomputable def J : Ideal D := Ideal.span {U, V}

private theorem D_decompose (g : D) :
    ∃ u v : D, g = cD (eD g) + U * u + V * v := by
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ g - PowerSeries.C (PowerSeries.constantCoeff g) :=
    PowerSeries.X_dvd_iff.mpr (by simp)
  obtain ⟨v, hv⟩ : PowerSeries.X ∣
      PowerSeries.constantCoeff g - PowerSeries.C (eD g) :=
    PowerSeries.X_dvd_iff.mpr (by simp [eD])
  refine ⟨u, PowerSeries.C v, ?_⟩
  have hh := congrArg (PowerSeries.C (R := PowerSeries A)) hv
  simp only [map_sub, map_mul] at hh
  change PowerSeries.C (PowerSeries.constantCoeff g) - cD (eD g) =
    V * PowerSeries.C v at hh
  change g - PowerSeries.C (PowerSeries.constantCoeff g) = U * u at hu
  linear_combination hu + hh

private theorem J_ker : J = RingHom.ker eD := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact eD_U
    · exact eD_V
  · intro a ha
    obtain ⟨u, v, h⟩ := D_decompose a
    change eD a = 0 at ha
    rw [ha, map_zero, zero_add] at h
    rw [h]
    exact J.add_mem (J.mul_mem_right u (Ideal.subset_span (by simp)))
      (J.mul_mem_right v (Ideal.subset_span (by simp)))

private noncomputable def psEquiv {S T : Type*} [CommRing S] [CommRing T]
    (e : S ≃+* T) : PowerSeries S ≃+* PowerSeries T where
  __ := PowerSeries.map e.toRingHom
  invFun := PowerSeries.map e.symm.toRingHom
  left_inv := by intro g; ext n; simp [PowerSeries.coeff_map]
  right_inv := by intro g; ext n; simp [PowerSeries.coeff_map]

private noncomputable def innerEquiv (C : Type*) [CommRing C] :
    MvPowerSeries (Fin 1) C ≃+* PowerSeries C :=
  (MvPowerSeries.renameEquiv C (Equiv.ofUnique (Fin 1) Unit)).toRingEquiv

private noncomputable def psTwoEquiv (C : Type*) [CommRing C] :
    MvPowerSeries (Fin 2) C ≃+* PowerSeries (PowerSeries C) :=
  (MvPowerSeries.finSuccEquiv C 1).toRingEquiv.trans (psEquiv (innerEquiv C))

private theorem psTwoEquiv_X (C : Type*) [CommRing C] (i : Fin 2) :
    psTwoEquiv C (MvPowerSeries.X i) =
      ![(PowerSeries.X : PowerSeries (PowerSeries C)), PowerSeries.C PowerSeries.X] i := by
  fin_cases i
  · change PowerSeries.map (innerEquiv C).toRingHom (MvPowerSeries.finSuccEquiv C 1
      (MvPowerSeries.X 0)) = PowerSeries.X
    rw [MvPowerSeries.finSuccEquiv_X_zero, PowerSeries.map_X]
  · change PowerSeries.map (innerEquiv C).toRingHom (MvPowerSeries.finSuccEquiv C 1
      (MvPowerSeries.X (Fin.succ 0))) = PowerSeries.C PowerSeries.X
    rw [MvPowerSeries.finSuccEquiv_X_succ, PowerSeries.map_C]
    change PowerSeries.C (MvPowerSeries.rename (Equiv.ofUnique (Fin 1) Unit)
      (MvPowerSeries.X 0)) = PowerSeries.C PowerSeries.X
    rw [MvPowerSeries.rename_X]
    rfl

private instance : IsAdicComplete J D := by
  let L : Ideal (MvPowerSeries (Fin 2) A) := Ideal.span (Set.range MvPowerSeries.X)
  have hm : L.map (psTwoEquiv A) = J := by
    dsimp only [L]
    rw [Ideal.map_span, ← Set.range_comp]
    simp only [Function.comp_def, psTwoEquiv_X, Fin.range_fin_succ, Set.range_unique]
    rfl
  rw [← hm, IsAdicComplete.congr_ringEquiv]
  exact inferInstanceAs (IsAdicComplete L _)

private noncomputable def aR : D := cD t - U

private abbrev R := Quartic aR

private noncomputable def s : R := qroot aR

private noncomputable def x : R := algebraMap D R U

private noncomputable def y : R := algebraMap D R V

private noncomputable def I : Ideal R := Ideal.span {x, y}

private theorem I_eq_map : I = J.map (algebraMap D R) := by
  simp [I, J, x, y, Ideal.map_span, Set.image_insert_eq]

private instance : Module.Finite D R := (quartic_monic aR).finite_adjoinRoot

private instance : IsNoetherianRing R := IsNoetherianRing.of_finite D R

private noncomputable def modJ : (D ⧸ J) ≃+* A :=
  (Ideal.quotEquivOfEq J_ker).trans
    (RingHom.quotientKerEquivOfSurjective (fun a => ⟨cD a, eD_cD a⟩))

private theorem modJ_mk (g : D) : modJ (Ideal.Quotient.mk J g) = eD g := by
  rw [modJ, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact RingHom.quotientKerEquivOfSurjective_apply_mk (f := eD)
    (fun a => ⟨cD a, eD_cD a⟩) g

private instance : IsAdicComplete I R := by
  rw [I_eq_map, IsAdicComplete.map_algebraMap_iff, ← AdicCompletion.of_bijective_iff]
  let e := (qbasis aR).equivFun
  let f := (AdicCompletion.congr J e).trans (AdicCompletion.piEquivFin J 4)
  have hh (r : R) : f (AdicCompletion.of J R r) =
      fun i => AdicCompletion.of J D (e r i) := by
    funext i
    change AdicCompletion.piEquivOfFintype J (fun _ : Fin 4 => D)
      (AdicCompletion.congr J e (AdicCompletion.of J R r)) i = _
    rw [AdicCompletion.congr_apply, AdicCompletion.map_of,
      AdicCompletion.piEquivOfFintype_apply]
    rfl
  have hb := AdicCompletion.of_bijective J D
  refine ⟨?_, ?_⟩
  · intro p q hpq
    apply e.injective
    funext i
    apply hb.1
    rw [← congrFun (hh p) i, ← congrFun (hh q) i, hpq]
  · intro p
    choose v hv using (fun i => hb.2 (f p i))
    refine ⟨e.symm v, f.injective ?_⟩
    rw [hh, e.apply_symm_apply]
    exact funext hv

private theorem quartic_map {C E : Type*} [CommRing C] [CommRing E]
    (f : C →+* E) (a : C) : (quartic a).map f = quartic (f a) := by
  simp [quartic, Polynomial.map_sub, Polynomial.map_pow]

private noncomputable def quarticQuotEquiv {C E : Type*} [CommRing C] [CommRing E]
    (a : C) (L : Ideal C) (e : (C ⧸ L) ≃+* E) (b : E)
    (h : e (Ideal.Quotient.mk L a) = b) :
    (Quartic a ⧸ L.map (algebraMap C (Quartic a))) ≃+* Quartic b :=
  (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot L (quartic a)).trans
    (AdjoinRoot.mapRingEquiv e ((quartic a).map (Ideal.Quotient.mk L)) (quartic b)
      (by rw [quartic_map, quartic_map]; change Associated (quartic (e (Ideal.Quotient.mk L a))) _; rw [h]))

private theorem eD_aR : eD aR = t := by
  rw [aR, map_sub, eD_cD, eD_U, sub_zero]

private noncomputable def modI : (R ⧸ I) ≃+* B :=
  (Ideal.quotEquivOfEq I_eq_map).trans
    (quarticQuotEquiv aR J modJ t ((modJ_mk aR).trans eD_aR))

private theorem t_mem_maximal : t ∈ IsLocalRing.maximalIdeal A := by
  rw [t_uniformizer]
  exact Ideal.subset_span (by simp)

private noncomputable def cR : A →+* R := (algebraMap D R).comp cD

private theorem cR_t : cR t = s ^ 4 + x := by
  change algebraMap D R (cD t) = _
  rw [s, qroot_pow, x]
  change algebraMap D R (cD t) = algebraMap D R aR + algebraMap D R U
  rw [← map_add]
  exact congrArg (algebraMap D R) (sub_add_cancel (cD t) U).symm

private theorem cR_injective : Function.Injective cR :=
  (qmap_injective' aR).comp (Function.LeftInverse.injective eD_cD)

private noncomputable def rD : D →+* IsLocalRing.ResidueField A :=
  (IsLocalRing.residue A).comp eD

private theorem mem_maximal_D (g : D) :
    g ∈ IsLocalRing.maximalIdeal D ↔ rD g = 0 := by
  rw [rD, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal]
  change (¬ IsUnit g) ↔ ¬ IsUnit (eD g)
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
  rfl

private theorem eval_quartic {C E : Type*} [CommRing C] [CommRing E]
    (f : C →+* E) (a : C) (b : E) (h : b ^ 4 = f a) :
    (quartic a).eval₂ f b = 0 := by
  simp only [quartic, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, h, sub_self]

private noncomputable def rR : R →+* IsLocalRing.ResidueField A :=
  AdjoinRoot.lift rD 0 (eval_quartic rD aR 0 (by
    rw [zero_pow (by decide : 4 ≠ 0), eq_comm, rD, RingHom.comp_apply, eD_aR,
      IsLocalRing.residue_eq_zero_iff]
    exact t_mem_maximal))

private theorem rR_map (g : D) : rR (algebraMap D R g) = rD g :=
  AdjoinRoot.lift_of _

private theorem rR_s : rR s = 0 := AdjoinRoot.lift_root _

private theorem rR_surj : Function.Surjective rR := by
  intro a
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := A) a
  exact ⟨cR b, by rw [cR, RingHom.comp_apply, rR_map, rD, RingHom.comp_apply, eD_cD]⟩

private theorem span_max_generators : Ideal.span {x, y, s} = RingHom.ker rR := by
  let M : Ideal R := Ideal.span {x, y, s}
  have hx : x ∈ M := Ideal.subset_span (by simp)
  have hy : y ∈ M := Ideal.subset_span (by simp)
  have hs : s ∈ M := Ideal.subset_span (by simp)
  have ht : cR t ∈ M := by
    rw [cR_t]
    exact M.add_mem (M.pow_mem_of_mem hs 4 (by decide)) hx
  have hbase (g : D) (hg : rD g = 0) : algebraMap D R g ∈ M := by
    have hc : t ∣ eD g := by
      rw [← Ideal.mem_span_singleton, ← t_uniformizer, ← IsLocalRing.residue_eq_zero_iff]
      exact hg
    obtain ⟨b, hb⟩ := hc
    obtain ⟨u, v, hh⟩ := D_decompose g
    rw [hh, hb, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
    exact M.add_mem (M.add_mem (M.mul_mem_right _ ht) (M.mul_mem_right _ hx))
      (M.mul_mem_right _ hy)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · change rR (algebraMap D R U) = 0
      rw [rR_map, rD, RingHom.comp_apply, eD_U, map_zero]
    · change rR (algebraMap D R V) = 0
      rw [rR_map, rD, RingHom.comp_apply, eD_V, map_zero]
    · exact rR_s
  · intro a ha
    let g := (qbasis aR).equivFun a
    have hsum : a = ∑ i, algebraMap D R (g i) * s ^ (i : ℕ) := by
      simpa only [Algebra.smul_def, qbasis_apply, s, g] using ((qbasis aR).sum_equivFun a).symm
    have hg : rD (g 0) = 0 := by
      change rR a = 0 at ha
      rw [hsum, map_sum, Fin.sum_univ_succ] at ha
      simpa [← AdjoinRoot.algebraMap_eq, rR_map, rR_s, Fin.val_succ, pow_succ] using ha
    rw [hsum]
    apply M.sum_mem
    intro i _
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simpa using hbase (g 0) hg
    · exact M.mul_mem_left _ (M.pow_mem_of_mem hs _ (Nat.succ_pos _))

private theorem ker_rR_maximal : (RingHom.ker rR).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective rR rR_surj

private instance : IsLocalRing R := by
  refine IsLocalRing.of_unique_max_ideal ⟨_, ker_rR_maximal, ?_⟩
  intro M hM
  have hcomap : M.comap (algebraMap D R) = IsLocalRing.maximalIdeal D :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
  have hu : x ∈ M := by
    change U ∈ M.comap (algebraMap D R)
    rw [hcomap, mem_maximal_D, rD, RingHom.comp_apply, eD_U, map_zero]
  have hv : y ∈ M := by
    change V ∈ M.comap (algebraMap D R)
    rw [hcomap, mem_maximal_D, rD, RingHom.comp_apply, eD_V, map_zero]
  have ha : aR ∈ M.comap (algebraMap D R) := by
    rw [hcomap, mem_maximal_D, rD, RingHom.comp_apply, eD_aR,
      IsLocalRing.residue_eq_zero_iff]
    exact t_mem_maximal
  have hs : s ∈ M := hM.isPrime.mem_of_pow_mem 4 (by
    change algebraMap D R aR ∈ M at ha
    rw [s, qroot_pow]
    exact ha)
  apply (ker_rR_maximal.eq_of_le hM.ne_top ?_).symm
  rw [← span_max_generators]
  apply Ideal.span_le.mpr
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl <;> assumption

private theorem maximal_R : IsLocalRing.maximalIdeal R = Ideal.span {x, y, s} :=
  (IsLocalRing.eq_maximalIdeal ker_rR_maximal).symm.trans span_max_generators.symm

private theorem dim_le_of_integral_inj {C E : Type*} [CommRing C] [CommRing E]
    [Algebra C E] [Algebra.IsIntegral C E]
    (h : Function.Injective (algebraMap C E)) : ringKrullDim C ≤ ringKrullDim E := by
  unfold ringKrullDim
  apply iSup_le
  intro l
  let : FaithfulSMul C E := (faithfulSMul_iff_algebraMap_injective C E).2 h
  obtain ⟨p, hp⟩ := Algebra.IsIntegral.comap_surjective C E l.head
  let : p.asIdeal.LiesOver l.head.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hp).symm⟩
  obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l p.asIdeal
  rw [← hL]
  exact le_iSup (fun M : LTSeries (PrimeSpectrum E) => (M.length : WithBot ℕ∞)) L

private theorem dim_R_lower : 3 ≤ ringKrullDim R := by
  have ha : ringKrullDim A = 1 := IsPrincipalIdealRing.ringKrullDim_eq_one A
    (IsDiscreteValuationRing.not_isField A)
  have hA := ringKrullDim_succ_le_ringKrullDim_powerseries (R := A)
  have hD := ringKrullDim_succ_le_ringKrullDim_powerseries (R := PowerSeries A)
  have hb : 2 ≤ ringKrullDim (PowerSeries A) := by
    rwa [ha, show (1 : WithBot ℕ∞) + 1 = 2 by norm_cast] at hA
  have hc : 3 ≤ ringKrullDim D := calc
    3 = (2 : WithBot ℕ∞) + 1 := by norm_cast
    _ ≤ ringKrullDim (PowerSeries A) + 1 := by gcongr
    _ ≤ ringKrullDim D := hD
  exact hc.trans (dim_le_of_integral_inj (qmap_injective' aR))

private theorem spanFinrank_R_upper : (IsLocalRing.maximalIdeal R).spanFinrank ≤ 3 := by
  rw [maximal_R]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (by simp : ({x, y, s} : Set R).Finite)).trans ?_
  exact (Set.ncard_insert_le x {y, s}).trans (by
    have h := Nat.add_le_add_right (Set.ncard_insert_le y {s}) 1
    simpa using h)

private instance : IsRegularLocalRing R :=
  IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R
    ((show ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ 3 by
      exact_mod_cast spanFinrank_R_upper).trans dim_R_lower)

private theorem dim_R : ringKrullDim R = 3 :=
  le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal R).trans (by
    exact_mod_cast spanFinrank_R_upper)) dim_R_lower

private theorem part_R : OMA.S_mo_369684.IsPartOfRegularSystem 3 x y := by
  refine ⟨![x, y, s], ?_, 0, 1, by decide, rfl, rfl⟩
  rw [maximal_R]
  congr 1
  simp [Fin.range_fin_succ, Set.range_unique]

section QuarticDerivation

variable {C : Type*} [CommRing C] [Algebra ℚ C]

private noncomputable def qPolyDeriv (d : Derivation ℚ C C) (c : C) :
    Derivation ℚ C[X] C[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs +
    (Polynomial.C c * X) • (Polynomial.derivative' (R := C)).restrictScalars ℚ

private theorem qPolyDeriv_C (d : Derivation ℚ C C) (c b : C) :
    qPolyDeriv d c (Polynomial.C b) = Polynomial.C (d b) := by
  simp [qPolyDeriv, Derivation.add_apply, Derivation.smul_apply]

private theorem qPolyDeriv_X (d : Derivation ℚ C C) (c : C) :
    qPolyDeriv d c X = Polynomial.C c * X := by
  simp [qPolyDeriv, Derivation.add_apply, Derivation.smul_apply]

private theorem qPolyDeriv_pow_X (d : Derivation ℚ C C) (c : C) (n : ℕ) :
    qPolyDeriv d c (X ^ n) = Polynomial.C ((n : C) * c) * X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, (qPolyDeriv d c).leibniz, qPolyDeriv_X, ih]
    simp only [smul_eq_mul, map_mul, map_natCast, Nat.cast_succ, map_add, map_one]
    ring

private theorem qPolyDeriv_quartic (a : C) (d : Derivation ℚ C C) (c : C)
    (h : d a = 4 * c * a) : qPolyDeriv d c (quartic a) =
      Polynomial.C (4 * c) * quartic a := by
  rw [quartic, map_sub, qPolyDeriv_pow_X, qPolyDeriv_C, h, mul_sub, ← map_mul]
  rfl

private theorem qPolyDeriv_descends (a : C) (d : Derivation ℚ C C) (c : C)
    (h : d a = 4 * c * a) (p : C[X]) (hp : AdjoinRoot.mk (quartic a) p = 0) :
    AdjoinRoot.mk (quartic a) (qPolyDeriv d c p) = 0 := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_eq_zero.mp hp
  rw [(qPolyDeriv d c).leibniz, qPolyDeriv_quartic a d c h]
  simp

private noncomputable def qDeriv (a : C) (d : Derivation ℚ C C) (c : C)
    (h : d a = 4 * c * a) : Derivation ℚ (Quartic a) (Quartic a) :=
  (qPolyDeriv d c).liftOfSurjective (f := (AdjoinRoot.mk (quartic a)).toRatAlgHom)
    AdjoinRoot.mk_surjective (qPolyDeriv_descends a d c h)

private theorem qDeriv_mk (a : C) (d : Derivation ℚ C C) (c : C)
    (h : d a = 4 * c * a) (p : C[X]) :
    qDeriv a d c h (AdjoinRoot.mk (quartic a) p) =
      AdjoinRoot.mk (quartic a) (qPolyDeriv d c p) :=
  Derivation.liftOfSurjective_apply (f := (AdjoinRoot.mk (quartic a)).toRatAlgHom)
    AdjoinRoot.mk_surjective (qPolyDeriv_descends a d c h) p

private theorem qDeriv_coords [Nontrivial C] (a : C) (d : Derivation ℚ C C) (c : C)
    (h : d a = 4 * c * a) (r : Quartic a) (i : Fin 4) :
    (qbasis a).equivFun (qDeriv a d c h r) i =
      d ((qbasis a).equivFun r i) + ((i : ℕ) : C) * c * ((qbasis a).equivFun r i) := by
  let b := qbasis a
  let g := b.equivFun r
  let w (j : Fin 4) : C := d (g j) + ((j : ℕ) : C) * c * g j
  have hh : qDeriv a d c h r = b.equivFun.symm w := by
    rw [Basis.equivFun_symm_apply]
    calc
      qDeriv a d c h r = ∑ j, qDeriv a d c h (g j • b j) := by
        rw [← map_sum, b.sum_equivFun]
      _ = ∑ j, w j • b j := by
        apply Finset.sum_congr rfl
        intro j _
        change qDeriv a d c h (g j • qbasis a j) = w j • qbasis a j
        rw [qbasis_apply]
        have he (v : C) : v • qroot a ^ (j : ℕ) =
            AdjoinRoot.mk (quartic a) (Polynomial.C v * X ^ (j : ℕ)) := by
          rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
          change v • AdjoinRoot.root (quartic a) ^ (j : ℕ) = _
          rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
        rw [he, he, qDeriv_mk, (qPolyDeriv d c).leibniz, qPolyDeriv_C, qPolyDeriv_pow_X]
        congr 1
        simp only [smul_eq_mul, w, map_add, map_mul, map_natCast]
        ring
  change (b.equivFun (qDeriv a d c h r)) i = w i
  rw [hh, b.equivFun.apply_symm_apply]

end QuarticDerivation

private noncomputable def coeffwiseDeriv {C : Type*} [CommRing C] [Algebra ℚ C]
    (d : Derivation ℚ C C) : Derivation ℚ (PowerSeries C) (PowerSeries C) where
  toFun g := PowerSeries.mk (fun n => d (PowerSeries.coeff n g))
  map_add' g h := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, map_add]
  map_smul' r g := by
    apply PowerSeries.ext
    intro n
    simp only [Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, d.leibniz, d.map_algebraMap, mul_zero, add_zero]
    rfl
  map_one_eq_zero' := by
    apply PowerSeries.ext
    intro n
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
  leibniz' g h := by
    apply PowerSeries.ext
    intro n
    let F (a : PowerSeries C) := PowerSeries.mk fun j => d (PowerSeries.coeff j a)
    change PowerSeries.coeff n (F (g * h)) = PowerSeries.coeff n (g * F h + h * F g)
    rw [mul_comm h (F g)]
    simp only [F, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum,
      d.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    exact mul_comm _ _

private theorem coeff_coeffwiseDeriv {C : Type*} [CommRing C] [Algebra ℚ C]
    (d : Derivation ℚ C C) (g : PowerSeries C) (n : ℕ) :
    PowerSeries.coeff n (coeffwiseDeriv d g) = d (PowerSeries.coeff n g) := by
  change PowerSeries.coeff n (PowerSeries.mk fun j => d (PowerSeries.coeff j g)) = _
  exact PowerSeries.coeff_mk _ _

private theorem coeffwiseDeriv_C {C : Type*} [CommRing C] [Algebra ℚ C]
    (d : Derivation ℚ C C) (a : C) : coeffwiseDeriv d (PowerSeries.C a) =
      PowerSeries.C (d a) := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [coeff_coeffwiseDeriv, PowerSeries.coeff_C, hn]

private theorem coeffwiseDeriv_X {C : Type*} [CommRing C] [Algebra ℚ C]
    (d : Derivation ℚ C C) : coeffwiseDeriv d PowerSeries.X = 0 := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 1 <;> simp [coeff_coeffwiseDeriv, PowerSeries.coeff_X, hn]

private noncomputable def ratPSDeriv (C : Type*) [CommRing C] [Algebra ℚ C] :
    Derivation ℚ (PowerSeries C) (PowerSeries C) where
  toFun := PowerSeries.derivative C
  map_add' := map_add (PowerSeries.derivative C)
  map_smul' r g := by
    change PowerSeries.derivative C (r • g) = r • PowerSeries.derivative C g
    rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_apply,
      (PowerSeries.derivative C).leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_zero, add_zero]
  map_one_eq_zero' := (PowerSeries.derivative C).map_one_eq_zero
  leibniz' g h := (PowerSeries.derivative C).leibniz g h

private theorem ratPSDeriv_apply (C : Type*) [CommRing C] [Algebra ℚ C] (g : PowerSeries C) :
    ratPSDeriv C g = PowerSeries.derivative C g := rfl

private noncomputable def dU : Derivation ℚ D D :=
  (-4 * aR) • ratPSDeriv (PowerSeries A)

private noncomputable def dV : Derivation ℚ D D :=
  coeffwiseDeriv (ratPSDeriv A)

private theorem dU_apply (g : D) :
    dU g = (-4 * aR) * PowerSeries.derivative (PowerSeries A) g := by
  rw [dU, Derivation.smul_apply, smul_eq_mul, ratPSDeriv_apply]

private theorem dU_aR : dU aR = 4 * aR := by
  rw [dU_apply]
  have h : PowerSeries.derivative (PowerSeries A) aR = -1 := by
    change PowerSeries.derivative (PowerSeries A)
      (PowerSeries.C (PowerSeries.C t) - PowerSeries.X) = _
    simp
  rw [h]
  ring

private theorem dV_aR : dV aR = 0 := by
  change coeffwiseDeriv (ratPSDeriv A) (PowerSeries.C (PowerSeries.C t) - PowerSeries.X) = 0
  rw [map_sub, coeffwiseDeriv_C, coeffwiseDeriv_X]
  simp [ratPSDeriv_apply]

private noncomputable def deltaU : Derivation ℚ R R :=
  qDeriv aR dU 1 (by simpa using dU_aR)

private noncomputable def deltaV : Derivation ℚ R R :=
  qDeriv aR dV 0 (by simpa using dV_aR)

private theorem natCast_isUnit {C : Type*} [CommRing C] [Algebra ℚ C] {m : ℕ}
    (hm : 0 < m) : IsUnit (m : C) := by
  rw [← map_natCast (algebraMap ℚ C)]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')).map _

private theorem eq_zero_of_forall_pow_dvd {C : Type*} [CommRing C] [IsLocalRing C]
    [IsNoetherianRing C] {a b : C} (ha : ¬ IsUnit a) (h : ∀ n : ℕ, a ^ n ∣ b) : b = 0 := by
  have hproper : (Ideal.span {a} : Ideal C) ≠ ⊤ := by
    rwa [ne_eq, Ideal.span_singleton_eq_top]
  have hb : b ∈ ⨅ n : ℕ, (Ideal.span {a} : Ideal C) ^ n := by
    apply Ideal.mem_iInf.mpr
    intro n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact h n
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hproper] at hb
  exact Ideal.mem_bot.mp hb

private theorem dU_recurrence (g : D) (i : ℕ)
    (h : dU g + (i : D) * g = 0) (n : ℕ) :
    ((4 * n + i : ℕ) : PowerSeries A) * PowerSeries.coeff n g =
      PowerSeries.C t * (4 * (n + 1) * PowerSeries.coeff (n + 1) g) := by
  let dg := PowerSeries.derivative (PowerSeries A) g
  rw [dU_apply] at h
  change (-4 * (PowerSeries.C (PowerSeries.C t) - PowerSeries.X)) * dg +
    (i : D) * g = 0 at h
  have hcast (m : ℕ) : (m : D) = PowerSeries.C (m : PowerSeries A) :=
    (map_natCast PowerSeries.C m).symm
  have h4 : (4 : D) = PowerSeries.C (4 : PowerSeries A) := hcast 4
  have hEq : PowerSeries.C (4 * PowerSeries.C t) * dg =
      PowerSeries.C 4 * (PowerSeries.X * dg) + PowerSeries.C (i : PowerSeries A) * g := by
    rw [map_mul, ← h4, ← hcast]
    linear_combination -h
  have hshift : PowerSeries.coeff n (PowerSeries.X * dg) =
      (n : PowerSeries A) * PowerSeries.coeff n g := by
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]
  have hh := congrArg (PowerSeries.coeff n) hEq
  simp only [PowerSeries.coeff_C_mul, map_add, hshift] at hh
  change 4 * PowerSeries.C t * PowerSeries.coeff n (PowerSeries.derivative (PowerSeries A) g) =
    4 * ((n : PowerSeries A) * _) + (i : PowerSeries A) * _ at hh
  rw [PowerSeries.coeff_derivative] at hh
  push_cast
  linear_combination -hh

private theorem dU_coeff_zero (g : D) (i : ℕ)
    (h : dU g + (i : D) * g = 0) (n : ℕ) (hn : 0 < 4 * n + i) :
    PowerSeries.coeff n g = 0 := by
  apply eq_zero_of_forall_pow_dvd (a := PowerSeries.C t)
  · rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]
    exact t_mem_maximal
  have hdiv (m : ℕ) : ∀ n : ℕ, 0 < 4 * n + i →
      PowerSeries.C t ^ m ∣ PowerSeries.coeff n g := by
    induction m with
    | zero => exact fun _ _ => by simp
    | succ m ih =>
      intro n hn
      apply (natCast_isUnit (C := PowerSeries A) hn).dvd_mul_left.mp
      rw [dU_recurrence g i h n, pow_succ']
      exact mul_dvd_mul_left _ ((ih (n + 1) (by omega)).mul_left _)
  exact fun m => hdiv m n hn

private theorem powerSeries_eq_C_of_derivative_zero {C : Type*} [CommRing C] [Algebra ℚ C]
    (g : PowerSeries C) (h : PowerSeries.derivative C g = 0) :
    g = PowerSeries.C (PowerSeries.constantCoeff g) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_C]
  | succ n =>
    rw [PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
    have eq := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_derivative, map_zero] at eq
    have hu := natCast_isUnit (C := C) (Nat.succ_pos n)
    apply hu.mul_right_cancel
    simpa [Nat.cast_succ] using eq

private theorem common_constants_R (r : R) (hu : deltaU r = 0) (hv : deltaV r = 0) :
    ∃ a : A, cR a = r := by
  let g := (qbasis aR).equivFun r
  have hU (i : Fin 4) : dU (g i) + ((i : ℕ) : D) * g i = 0 := by
    have h := qDeriv_coords aR dU 1 (by simpa using dU_aR) r i
    change (qbasis aR).equivFun (deltaU r) i =
      dU (g i) + ((i : ℕ) : D) * 1 * g i at h
    simpa [hu] using h.symm
  have hV : dV (g 0) = 0 := by
    have h := qDeriv_coords aR dV 0 (by simpa using dV_aR) r 0
    change (qbasis aR).equivFun (deltaV r) 0 =
      dV (g 0) + ((0 : ℕ) : D) * 0 * g 0 at h
    simpa [hv] using h.symm
  have hi (i : Fin 4) (hn : i ≠ 0) : g i = 0 := by
    apply PowerSeries.ext
    intro n
    rw [map_zero]
    exact dU_coeff_zero _ _ (hU i) n (by
      have hh : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun hh => hn (Fin.ext hh))
      omega)
  have hg : g 0 = PowerSeries.C (PowerSeries.constantCoeff (g 0)) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_C]
    | succ n =>
      rw [PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
      exact dU_coeff_zero _ _ (hU 0) _ (by simp)
  let b := PowerSeries.constantCoeff (g 0)
  have hb : PowerSeries.derivative A b = 0 := by
    rw [hg] at hV
    change coeffwiseDeriv (ratPSDeriv A) (PowerSeries.C b) = 0 at hV
    rw [coeffwiseDeriv_C, ratPSDeriv_apply] at hV
    exact PowerSeries.C_injective (hV.trans (map_zero PowerSeries.C).symm)
  refine ⟨PowerSeries.constantCoeff b, ?_⟩
  have hsum : r = ∑ i, g i • qbasis aR i := ((qbasis aR).sum_equivFun r).symm
  rw [Finset.sum_eq_single (0 : Fin 4) (fun i _ hn => by rw [hi i hn, zero_smul])
    (fun h => False.elim (h (Finset.mem_univ _))), qbasis_apply] at hsum
  rw [hsum, Algebra.smul_def]
  change algebraMap D R (cD (PowerSeries.constantCoeff b)) =
    algebraMap D R (g 0) * qroot aR ^ (0 : ℕ)
  rw [pow_zero, mul_one, hg]
  exact congrArg (fun a : PowerSeries A => algebraMap D R (PowerSeries.C a))
    (powerSeries_eq_C_of_derivative_zero b hb).symm

private theorem derivation_on_B_series (Q : Derivation ℚ (MvPowerSeries (Fin 2) B)
    (MvPowerSeries (Fin 2) B)) (b : B) : Q (MvPowerSeries.C b) = 0 := by
  apply MvPowerSeries.ext
  intro n
  rw [map_zero]
  exact all_B_derivations_zero
    ((MvPowerSeries.coeff (R := B) n).compDer (Q.compAlgebraMap B)) b

private theorem equiv_B_series_false (e : R ≃+* MvPowerSeries (Fin 2) B) : False := by
  let E := e.toRatAlgEquiv
  have hconst (q : Derivation ℚ R R) (b : B) : q (e.symm (MvPowerSeries.C b)) = 0 := by
    let Q := q.liftOfRightInverse (f := E) E.right_inv (fun r hr => by
      have hz : r = 0 := E.injective (hr.trans E.map_zero.symm)
      simp [hz])
    have h := derivation_on_B_series Q b
    apply e.injective
    change Q (MvPowerSeries.C b) = e 0
    rw [h, map_zero]
  let F : B →+* R := e.symm.toRingHom.comp MvPowerSeries.C
  have hF : Function.Injective F := e.symm.injective.comp MvPowerSeries.C_injective
  have ha (b : B) : ∃ a : A, cR a = F b :=
    common_constants_R _ (hconst deltaU b) (hconst deltaV b)
  obtain ⟨a, b, c, hna, hnb, hnc, heq⟩ := B_fermat_counterexample
  obtain ⟨a', ha'⟩ := ha a
  obtain ⟨b', hb'⟩ := ha b
  obtain ⟨c', hc'⟩ := ha c
  have hn (u : B) (v : A) (hv : cR v = F u) (hu : u ≠ 0) : v ≠ 0 := by
    rintro rfl
    exact hu (hF (hv.symm.trans (by simp)))
  apply flt_A a' b' c' (hn a a' ha' hna) (hn b b' hb' hnb) (hn c c' hc' hnc)
  apply cR_injective
  simpa only [map_add, map_pow, ha', hb', hc'] using congrArg F heq

end OMA.Mo369684

open OMA.Mo369684 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369684.main) := by
  intro h
  let k := ULift ℚ
  let S := ULift R
  letI : Field k := ULift.field
  let ek : k ≃+* ℚ := ULift.ringEquiv
  let : CharZero k := ⟨fun m n hmn => Nat.cast_injective (by
    simpa only [map_natCast] using congrArg ek hmn)⟩
  letI : CommRing S := ULift.commRing
  let es : R ≃+* S := ULift.ringEquiv.symm
  letI : Algebra k S := (es.toRingHom.comp ((algebraMap ℚ R).comp ek.toRingHom)).toAlgebra
  let : IsRegularLocalRing S := IsRegularLocalRing.of_ringEquiv es
  have hd : ringKrullDim S = (3 : ℕ) := by
    rw [← es.ringKrullDim]
    simpa using dim_R
  have hp : OMA.S_mo_369684.IsPartOfRegularSystem 3 (es x) (es y) := by
    obtain ⟨p, hp, i, j, hij, hi, hj⟩ := part_R
    refine ⟨es ∘ p, ?_, i, j, hij, congrArg es hi, congrArg es hj⟩
    rw [Set.range_comp, ← Ideal.map_span, hp, IsLocalRing.map_ringEquiv_maximalIdeal]
  let L : Ideal S := I.map es.toRingHom
  have hL : Ideal.span {es x, es y} = L := by
    simp [L, I, Ideal.map_span, Set.image_insert_eq]
  let : IsAdicComplete L S := (IsAdicComplete.congr_ringEquiv I es).2 inferInstance
  obtain ⟨e⟩ := h (k := k) (R := S) 3 (by decide) hd (es x) (es y) hp
  change AdicCompletion (Ideal.span {es x, es y}) S ≃+*
    MvPowerSeries (Fin 2) (S ⧸ Ideal.span {es x, es y}) at e
  rw [hL] at e
  let q := (Ideal.quotientEquiv I L es rfl).symm.trans modI
  let f := (psTwoEquiv (S ⧸ L)).trans ((psEquiv (psEquiv q)).trans (psTwoEquiv B).symm)
  exact equiv_B_series_false (es.trans (((AdicCompletion.ofAlgEquiv L).toRingEquiv.trans e).trans f))
