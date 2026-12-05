import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3

/-!
# Residual modularity at good primes

A normalized weight-two eigenform satisfies a two-term recursion on powers
of a good prime. Its trace modulo a prime above three therefore determines
all its good prime-power coefficients. Coprime multiplicativity then
determines every coefficient outside the exceptional primes.

H1 asks for a cusp form with the normalized Hecke relations and residual
trace matching at good primes. H2 concerns only the local Euler factors
of the elliptic curve. The two exceptional sets may differ.

The residual modularity input is discussed by Wiles in Chapter 5 of
*Modular elliptic curves and Fermat's Last Theorem* (1995), pp. 541–542.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    ∃ N : ℕ, 0 < N ∧
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ (3 : integralClosure ℤ ℂ) ∈ P ∧
    ∃ M : ℕ, 0 < M ∧ ∃ a : ℕ → integralClosure ℤ ℂ,
      (∀ n : ℕ, 0 < n → n.Coprime M →
        (a n : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
      a 1 = 1 ∧
      (∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v → u.Coprime M → v.Coprime M →
        a (u * v) = a u * a v) ∧
      (∀ p : ℕ, p.Prime → p.Coprime M → ∀ k : ℕ,
        a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k)) ∧
      ∀ p : ℕ, p.Prime → p.Coprime M → a p - (E.LFunction p : integralClosure ℤ ℂ) ∈ P

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ B : ℕ, 0 < B ∧
    ∀ p : ℕ, p.Prime → p.Coprime B → ∀ k : ℕ,
      E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - p * E.LFunction (p ^ k)

-- The multiplicativity proof is due to @paulogeyer in the sibling reduction
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.
lemma localPolynomial_coeff_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma localPowerSeries_constantCoeff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : ((W.localPolynomial R : PowerSeries ℤ)).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul : (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

lemma isMultiplicative_localEulerFactor {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have h1 : (W.localPowerSeries R).constantCoeff = 1 := localPowerSeries_constantCoeff W
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hcard : Nat.card (IsLocalRing.ResidueField R) = Fintype.card (IsLocalRing.ResidueField R) :=
      Nat.card_eq_fintype_card
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [hcard]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ h1
  · have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := by
      have : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
      exact Nat.card_eq_zero_of_infinite
    rw [hzero]
    have hfun : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h1]
    rw [hfun]
    exact ArithmeticFunction.isMultiplicative_one

lemma isMultiplicative_LFunction (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
    isMultiplicative_localEulerFactor _

theorem equal_good_coefficients {R : Type*} [CommRing R]
    (M : ℕ) (a b : ℕ → R)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (ham : ∀ u v, 0 < u → 0 < v → u.Coprime v → u.Coprime M → v.Coprime M →
      a (u * v) = a u * a v)
    (hbm : ∀ u v, 0 < u → 0 < v → u.Coprime v → u.Coprime M → v.Coprime M →
      b (u * v) = b u * b v)
    (hp : ∀ p, p.Prime → p.Coprime M → a p = b p)
    (ha : ∀ p, p.Prime → p.Coprime M → ∀ k : ℕ,
      a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - (p : R) * a (p ^ k))
    (hb : ∀ p, p.Prime → p.Coprime M → ∀ k : ℕ,
      b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - (p : R) * b (p ^ k)) :
    ∀ n : ℕ, 0 < n → n.Coprime M → a n = b n := by
  have powers (p : ℕ) (hprime : p.Prime) (hg : p.Coprime M) :
      ∀ k : ℕ, a (p ^ k) = b (p ^ k) := by
    apply Nat.twoStepInduction
    · simpa using ha1.trans hb1.symm
    · simpa using hp p hprime hg
    · intro k hk hk1
      rw [ha p hprime hg, hb p hprime hg, hp p hprime hg, hk, hk1]
  apply Nat.recOnPosPrimePosCoprime
  · intro p k hprime hk _ hg
    exact powers p hprime (Nat.Coprime.of_dvd_left (dvd_pow_self p hk.ne') hg) k
  · omega
  · exact fun _ _ => ha1.trans hb1.symm
  · intro u v hu hv huv ihu ihv _ hg
    obtain ⟨hug, hvg⟩ := Nat.coprime_mul_iff_left.mp hg
    have hu' : 0 < u := by omega
    have hv' : 0 < v := by omega
    rw [ham u v hu' hv' huv hug hvg, hbm u v hu' hv' huv hug hvg,
      ihu hu' hug, ihv hv' hvg]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3.H1 := by
  intro modular localFactors E _ hirr
  obtain ⟨N, hN, f, P, hP, h3, M, hM, a, hcoeff, ha1, ham, har, hprime⟩ := modular E hirr
  obtain ⟨B, hB, hrec⟩ := localFactors E
  refine ⟨N, hN, f, P, hP, h3, M * B, Nat.mul_pos hM hB, ?_⟩
  let R := (integralClosure ℤ ℂ) ⧸ P
  let q : integralClosure ℤ ℂ →+* R := Ideal.Quotient.mk P
  let z : ℤ →+* R := q.comp (Int.castRingHom _)
  have hmul := isMultiplicative_LFunction E
  have agree := equal_good_coefficients (M * B) (fun n => q (a n)) (fun n => z (E.LFunction n))
    (by rw [ha1, map_one]) (by rw [hmul.map_one, map_one])
    (fun u v hu hv huv hug hvg => by
      rw [ham u v hu hv huv (Nat.coprime_mul_iff_right.mp hug).1
        (Nat.coprime_mul_iff_right.mp hvg).1, map_mul])
    (fun u v _ _ huv _ _ => by rw [hmul.map_mul_of_coprime huv, map_mul])
    (fun p hp hg => Ideal.Quotient.eq.2 (hprime p hp (Nat.coprime_mul_iff_right.mp hg).1))
    (fun p hp hg k => by
      rw [har p hp (Nat.coprime_mul_iff_right.mp hg).1 k, map_sub, map_mul, map_mul, map_natCast])
    (fun p hp hg k => by
      rw [hrec p hp (Nat.coprime_mul_iff_right.mp hg).2 k, map_sub, map_mul, map_mul, map_natCast])
  intro n hn hg
  exact ⟨a n, hcoeff n hn (Nat.coprime_mul_iff_right.mp hg).1,
    Ideal.Quotient.eq.1 (agree n hn hg)⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1
