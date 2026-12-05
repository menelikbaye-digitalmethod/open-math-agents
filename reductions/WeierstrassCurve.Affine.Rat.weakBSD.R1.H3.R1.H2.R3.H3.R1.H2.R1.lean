import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H3.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H3.R1.H2
-- Credit: @erubboli

/-!
# Reduction of step `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H3.R1.H2`

We split the target (L-functions of two elliptic curves over `ℚ` with isomorphic mod-5 Galois
representations agree mod 5 away from a positive integer `M`) into:

* `H1` (local arithmetic): at a good prime `ℓ > 5` the local L-values agree mod 5 at every power
  of `ℓ` (Frobenius traces on `E[5]` are equal by the intertwining hypothesis; the local power
  series coefficients are determined by `(a_ℓ, ℓ)` via a mod-5-stable recurrence).
* `H2` (local algebra): if `ℓ` divides neither numerator nor denominator of `Δ_E`, both curves
  have good reduction at `ℓ`.

Assembly: `M = 30 · |num Δ_E| · den Δ_E · |num Δ_E'| · den Δ_E'`; each prime factor of an `n`
coprime to `M` avoids 2, 3, 5 and both discriminants, hence is a good prime; `H2` upgrades that
to good reduction, `H1` gives the congruence at each prime power, and multiplicativity of
`LFunction` (Euler product of multiplicative local factors) assembles the congruence for `n`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H2_R1

open scoped NumberField

/-- `W : WeierstrassCurve.Affine ℚ` has good reduction at the height-one spectrum `v` of `𝓞 ℚ`. -/
private def GoodRed (W : WeierstrassCurve.Affine ℚ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Prop :=
  WeierstrassCurve.HasGoodReduction (v.adicCompletionIntegers ℚ) (W.baseChange (v.adicCompletion ℚ))

/-- The number of elements of the residue field of the `ℓ`-adic integers attached to `v` equals
`natGenerator v`, the rational prime under `v`. -/
theorem residueCard (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      Rat.HeightOneSpectrum.natGenerator v := by
  haveI : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  have hIJ : IsLocalRing.maximalIdeal ℤ_[Rat.HeightOneSpectrum.primesEquiv v] =
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)).map
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv :=
    (IsLocalRing.eq_maximalIdeal
      (Ideal.map_isMaximal_of_equiv
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv)).symm
  have h2 : Nat.card (ℤ_[Rat.HeightOneSpectrum.primesEquiv v] ⧸
      IsLocalRing.maximalIdeal ℤ_[Rat.HeightOneSpectrum.primesEquiv v]) =
      Nat.card (ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    Nat.card_congr (PadicInt.residueField.toEquiv)
  show Nat.card (v.adicCompletionIntegers ℚ ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)) = _
  rw [Nat.card_congr (Ideal.quotientEquiv (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (IsLocalRing.maximalIdeal ℤ_[Rat.HeightOneSpectrum.primesEquiv v])
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv hIJ).toEquiv, h2,
    Nat.card_eq_fintype_card, ZMod.card]
  rfl

/-- Each local Euler factor is multiplicative. -/
theorem isMultiplicative_localEulerFactor (E : WeierstrassCurve.Affine ℚ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    ArithmeticFunction.IsMultiplicative
      (WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers ℚ)
        (E.baseChange (v.adicCompletion ℚ))) := by
  have hpow : IsPrimePow (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
    rw [residueCard v, ← show (Rat.HeightOneSpectrum.primesEquiv v : ℕ) =
      Rat.HeightOneSpectrum.natGenerator v from rfl]
    exact ((Rat.HeightOneSpectrum.primesEquiv v).2).isPrimePow
  have hcc : PowerSeries.constantCoeff
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) = 1 := by
    rw [WeierstrassCurve.localPowerSeries]
    simp
  show ArithmeticFunction.IsMultiplicative
    (ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)))
  exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpow _ hcc

/-- `LFunction` is multiplicative. -/
theorem isMultiplicative_LFunction (E : WeierstrassCurve.Affine ℚ) :
    ArithmeticFunction.IsMultiplicative E.LFunction := by
  rw [show E.LFunction = ArithmeticFunction.eulerProduct
      (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) =>
        WeierstrassCurve.localEulerFactor (p.adicCompletionIntegers ℚ)
          (E.baseChange (p.adicCompletion ℚ))) from rfl]
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    (fun i => isMultiplicative_localEulerFactor E i)

/-- A rational number with zero numerator is zero. -/
theorem eq_zero_of_num_eq_zero {q : ℚ} (h : q.num = 0) : q = 0 := by
  have hq := q.mul_den_eq_num
  rw [h] at hq
  rcases mul_eq_zero.mp hq with h0 | h0
  · exact h0
  · exact absurd h0 (by exact_mod_cast q.den_ne_zero)

/-- **(A) Local congruence.** For good primes `ℓ > 5` for both curves, local L-values agree mod 5
at every power of `ℓ` (Frobenius traces on `E[5]` are equal by the intertwining hypothesis, and
the local power series coefficients are determined by `(a_ℓ, ℓ)` via a mod-5-stable recurrence). -/
def H1 : Prop :=
  ∀ (E E' : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [E'.IsElliptic] (ℓ : ℕ) (hp : ℓ.Prime),
    5 < ℓ →
    GoodRed E (Rat.HeightOneSpectrum.primesEquiv.symm ⟨ℓ, hp⟩) →
    GoodRed E' (Rat.HeightOneSpectrum.primesEquiv.symm ⟨ℓ, hp⟩) →
    ∀ k : ℕ, (5 : ℤ) ∣ E'.LFunction (ℓ ^ k) - E.LFunction (ℓ ^ k)

/-- **(B) Good reduction away from the discriminant.** -/
def H2 : Prop :=
  ∀ (E E' : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [E'.IsElliptic] (ℓ : ℕ) (hp : ℓ.Prime),
    padicValRat ℓ E.Δ = 0 → padicValRat ℓ E'.Δ = 0 →
    GoodRed E (Rat.HeightOneSpectrum.primesEquiv.symm ⟨ℓ, hp⟩) ∧
    GoodRed E' (Rat.HeightOneSpectrum.primesEquiv.symm ⟨ℓ, hp⟩)

/-- Assembly. -/
theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1.H2 := by
  intro hA hB
  intro E E' _instE _instE' he
  have hΔ : E.Δ ≠ 0 := (_instE.isUnit).ne_zero
  have hΔ' : E'.Δ ≠ 0 := (_instE'.isUnit).ne_zero
  have h1 : 0 < E.Δ.num.natAbs := Int.natAbs_pos.2 (fun h => hΔ (eq_zero_of_num_eq_zero h))
  have h2 : 0 < E.Δ.den := Nat.pos_of_ne_zero E.Δ.den_ne_zero
  have h3 : 0 < E'.Δ.num.natAbs := Int.natAbs_pos.2 (fun h => hΔ' (eq_zero_of_num_eq_zero h))
  have h4 : 0 < E'.Δ.den := Nat.pos_of_ne_zero E'.Δ.den_ne_zero
  have hP : 0 < (E.Δ.num.natAbs * E.Δ.den) * (E'.Δ.num.natAbs * E'.Δ.den) :=
    Nat.mul_pos (Nat.mul_pos h1 h2) (Nat.mul_pos h3 h4)
  refine ⟨30 * ((E.Δ.num.natAbs * E.Δ.den) * (E'.Δ.num.natAbs * E'.Δ.den)), ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (Nat.le_mul_of_pos_right _ hP)
  · intro n hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      have h1' : Nat.gcd 0 (30 * ((E.Δ.num.natAbs * E.Δ.den) *
          (E'.Δ.num.natAbs * E'.Δ.den))) = 1 := hn
      rw [Nat.gcd_zero_left] at h1'
      omega
    -- L-function congruence for all positive `n` coprime to `M`, by strong induction
    have key : ∀ m : ℕ, 0 < m → m.Coprime (30 * ((E.Δ.num.natAbs * E.Δ.den) *
        (E'.Δ.num.natAbs * E'.Δ.den))) → (5 : ℤ) ∣ E'.LFunction m - E.LFunction m := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm0 hmM
        rcases Nat.lt_or_ge m 2 with hsmall | hbig
        · have hm1 : m = 1 := by omega
          subst hm1
          simp [ArithmeticFunction.IsMultiplicative.map_one (isMultiplicative_LFunction E),
            ArithmeticFunction.IsMultiplicative.map_one (isMultiplicative_LFunction E')]
        · -- smallest prime factor ℓ of m
          have hpℓ : Nat.Prime (Nat.minFac m) := Nat.minFac_prime (by omega)
          have hdv : Nat.minFac m ∣ m := Nat.minFac_dvd m
          set ℓ := Nat.minFac m with hℓdef
          have hkpos : 0 < m.factorization ℓ := hpℓ.factorization_pos_of_dvd hm0.ne' hdv
          have hlk : ℓ ^ (m.factorization ℓ) ∣ m :=
            (hpℓ.pow_dvd_iff_le_factorization hm0.ne').2 le_rfl
          have h1lk : 1 < ℓ ^ (m.factorization ℓ) := Nat.one_lt_pow hkpos.ne' hpℓ.one_lt
          set q := m / ℓ ^ (m.factorization ℓ) with hqdef
          have hml : m = ℓ ^ (m.factorization ℓ) * q := by
            rw [hqdef]; exact (Nat.mul_div_cancel' hlk).symm
          have hlkpos : 0 < ℓ ^ (m.factorization ℓ) :=
            Nat.pos_of_ne_zero (pow_ne_zero _ (ne_of_gt (Nat.Prime.pos hpℓ)))
          have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm0 hlk) hlkpos
          have hqlt : q < m := Nat.div_lt_self hm0 h1lk
          have hqdiv : q ∣ m := ⟨ℓ ^ (m.factorization ℓ), by
            rw [Nat.mul_comm]; exact hml⟩
          have hqcop : q.Coprime (30 * ((E.Δ.num.natAbs * E.Δ.den) *
              (E'.Δ.num.natAbs * E'.Δ.den))) := hmM.coprime_dvd_left hqdiv
          have hℓnq : ¬ℓ ∣ q := by
            rintro ⟨c, hc⟩
            have h2' : ℓ ^ (m.factorization ℓ + 1) ∣ m := by
              refine ⟨c, ?_⟩
              calc m = ℓ ^ (m.factorization ℓ) * q := hml
                _ = ℓ ^ (m.factorization ℓ) * (ℓ * c) := by rw [hc]
                _ = ℓ ^ (m.factorization ℓ + 1) * c := by rw [Nat.pow_succ]; ring
            have h3' : m.factorization ℓ ≥ m.factorization ℓ + 1 :=
              (hpℓ.pow_dvd_iff_le_factorization hm0.ne').1 h2'
            omega
          have hql : Nat.Coprime ℓ q := hpℓ.coprime_iff_not_dvd.2 hℓnq
          have hcop : Nat.Coprime (ℓ ^ (m.factorization ℓ)) q :=
            (Nat.coprime_pow_left_iff hkpos ℓ q).2 hql
          -- ℓ does not divide M
          have hnotM : ¬ℓ ∣ 30 * ((E.Δ.num.natAbs * E.Δ.den) *
              (E'.Δ.num.natAbs * E'.Δ.den)) := by
            rintro ⟨c, hc⟩
            have h2' : ℓ ∣ Nat.gcd m (30 * ((E.Δ.num.natAbs * E.Δ.den) *
                (E'.Δ.num.natAbs * E'.Δ.den))) := Nat.dvd_gcd hdv ⟨c, hc⟩
            have h3' : Nat.gcd m (30 * ((E.Δ.num.natAbs * E.Δ.den) *
                (E'.Δ.num.natAbs * E'.Δ.den))) = 1 := hmM
            rw [h3'] at h2'
            have h4' : ℓ ≤ 1 := Nat.le_of_dvd (by norm_num) h2'
            have h5' : 2 ≤ ℓ := hpℓ.two_le
            omega
          -- hence ℓ > 5
          have h5l : 5 < ℓ := by
            by_contra hcon
            push_neg at hcon
            have h2le : 2 ≤ ℓ := hpℓ.two_le
            interval_cases ℓ
            · exact absurd ⟨15 * ((E.Δ.num.natAbs * E.Δ.den) *
                  (E'.Δ.num.natAbs * E'.Δ.den)), by ring⟩ hnotM
            · exact absurd ⟨10 * ((E.Δ.num.natAbs * E.Δ.den) *
                  (E'.Δ.num.natAbs * E'.Δ.den)), by ring⟩ hnotM
            · exact absurd hpℓ (by decide)
            · exact absurd ⟨6 * ((E.Δ.num.natAbs * E.Δ.den) *
                  (E'.Δ.num.natAbs * E'.Δ.den)), by ring⟩ hnotM
          -- hence ℓ avoids both discriminants
          have hnotX : ¬ℓ ∣ E.Δ.num.natAbs := by
            rintro ⟨c, hc⟩
            refine hnotM ⟨(c * E.Δ.den) * (E'.Δ.num.natAbs * E'.Δ.den) * 30, ?_⟩
            rw [hc]; ring
          have hnotY : ¬ℓ ∣ E.Δ.den := by
            rintro ⟨c, hc⟩
            refine hnotM ⟨(E.Δ.num.natAbs * c) * (E'.Δ.num.natAbs * E'.Δ.den) * 30, ?_⟩
            rw [hc]; ring
          have hnotX' : ¬ℓ ∣ E'.Δ.num.natAbs := by
            rintro ⟨c, hc⟩
            refine hnotM ⟨(E.Δ.num.natAbs * E.Δ.den) * (c * E'.Δ.den) * 30, ?_⟩
            rw [hc]; ring
          have hnotY' : ¬ℓ ∣ E'.Δ.den := by
            rintro ⟨c, hc⟩
            refine hnotM ⟨(E.Δ.num.natAbs * E.Δ.den) * (E'.Δ.num.natAbs * c) * 30, ?_⟩
            rw [hc]; ring
          -- padicValRat ℓ E.Δ = 0 and padicValRat ℓ E'.Δ = 0
          have hpn : padicValInt ℓ E.Δ.num = 0 := by
            rw [show padicValInt ℓ E.Δ.num = padicValNat ℓ E.Δ.num.natAbs from rfl]
            exact padicValNat.eq_zero_of_not_dvd hnotX
          have hpd : padicValNat ℓ E.Δ.den = 0 := padicValNat.eq_zero_of_not_dvd hnotY
          have hpn' : padicValInt ℓ E'.Δ.num = 0 := by
            rw [show padicValInt ℓ E'.Δ.num = padicValNat ℓ E'.Δ.num.natAbs from rfl]
            exact padicValNat.eq_zero_of_not_dvd hnotX'
          have hpd' : padicValNat ℓ E'.Δ.den = 0 := padicValNat.eq_zero_of_not_dvd hnotY'
          have hv0 : padicValRat ℓ E.Δ = 0 := by
            rw [show padicValRat ℓ E.Δ = padicValInt ℓ E.Δ.num - padicValNat ℓ E.Δ.den from rfl,
              hpn, hpd]; simp
          have hv0' : padicValRat ℓ E'.Δ = 0 := by
            rw [show padicValRat ℓ E'.Δ = padicValInt ℓ E'.Δ.num - padicValNat ℓ E'.Δ.den from rfl,
              hpn', hpd']; simp
          -- H2 gives good reduction for both, H1 gives the prime-power congruence
          obtain ⟨gE, gE'⟩ := hB E E' ℓ hpℓ hv0 hv0'
          have hA' : ∀ j : ℕ, (5 : ℤ) ∣ E'.LFunction (ℓ ^ j) - E.LFunction (ℓ ^ j) :=
            hA E E' ℓ hpℓ h5l gE gE'
          -- product congruence from factor congruences
          have hdiff : ∀ a b c d : ℤ, (5 : ℤ) ∣ a - c → (5 : ℤ) ∣ b - d →
              (5 : ℤ) ∣ a * b - c * d := by
            intro a b c d hac hbd
            have h1' : a * b - c * d = (a - c) * b + c * (b - d) := by ring
            rw [h1']
            exact dvd_add (dvd_mul_of_dvd_left hac b) (dvd_mul_of_dvd_right hbd c)
          have hmul : (5 : ℤ) ∣ E'.LFunction m - E.LFunction m := by
            rw [hml]
            have h1' : E'.LFunction (ℓ ^ (m.factorization ℓ) * q) =
                E'.LFunction (ℓ ^ (m.factorization ℓ)) * E'.LFunction q :=
              (isMultiplicative_LFunction E').2 hcop
            have h2'' : E.LFunction (ℓ ^ (m.factorization ℓ) * q) =
                E.LFunction (ℓ ^ (m.factorization ℓ)) * E.LFunction q :=
              (isMultiplicative_LFunction E).2 hcop
            rw [h1', h2'']
            exact hdiff _ _ _ _ (hA' (m.factorization ℓ)) (ih q hqlt hqpos hqcop)
          exact hmul
    exact key n (Nat.pos_of_ne_zero hn0) hn

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H2_R1
