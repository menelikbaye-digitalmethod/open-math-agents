import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Read the prime-power coefficients off the local power series. -/

open WeierstrassCurve IsDedekindDomain NumberField

namespace OMA.SolH1

lemma coeff_rec_two (a q : ℤ) (g : PowerSeries ℤ)
    (h : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g = 1) :
    PowerSeries.coeff 0 g = 1 ∧ PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  have e : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g =
      g - PowerSeries.C a * (PowerSeries.X * g) +
        PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * g)) := by ring
  rw [e] at h
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one] at h0 h1
  have hc0 : PowerSeries.coeff 0 g = 1 := by simpa using h0
  refine ⟨hc0, ?_, fun k => ?_⟩
  · rw [hc0] at h1
    simp at h1
    linarith
  · have h2 := congrArg (PowerSeries.coeff (k + 2)) h
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one] at h2
    simp at h2
    linarith

lemma coeff_rec_one (c : ℤ) (g : PowerSeries ℤ)
    (h : (1 - PowerSeries.C c * PowerSeries.X) * g = 1) :
    PowerSeries.coeff 0 g = 1 ∧
      ∀ k : ℕ, PowerSeries.coeff (k + 1) g = c * PowerSeries.coeff k g := by
  have e : (1 - PowerSeries.C c * PowerSeries.X) * g =
      g - PowerSeries.C c * (PowerSeries.X * g) := by ring
  rw [e] at h
  have h0 := congrArg (PowerSeries.coeff 0) h
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
    PowerSeries.coeff_one] at h0
  refine ⟨by simpa using h0, fun k => ?_⟩
  have h2 := congrArg (PowerSeries.coeff (k + 1)) h
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_one] at h2
  simp at h2
  linarith

lemma localPolynomial_coeff_zero' {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma localPowerSeries_constantCoeff' {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : PowerSeries.constantCoeff ((W.localPolynomial R : PowerSeries ℤ)) = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero']
  have hmul : (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

lemma local_cases {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    ((W.minimal R).HasGoodReduction R ∧
      PowerSeries.coeff 1 (W.localPowerSeries R) =
        (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
          (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ) ∧
      ∀ k : ℕ, PowerSeries.coeff (k + 2) (W.localPowerSeries R) =
        PowerSeries.coeff 1 (W.localPowerSeries R) *
            PowerSeries.coeff (k + 1) (W.localPowerSeries R) -
          (Nat.card (IsLocalRing.ResidueField R) : ℤ) *
            PowerSeries.coeff k (W.localPowerSeries R)) ∨
    ((∀ k : ℕ, PowerSeries.coeff (k + 1) (W.localPowerSeries R) =
        PowerSeries.coeff 1 (W.localPowerSeries R) * PowerSeries.coeff k (W.localPowerSeries R)) ∧
      |PowerSeries.coeff 1 (W.localPowerSeries R)| ≤ 1) := by
  have h0 : PowerSeries.constantCoeff ((W.localPolynomial R : PowerSeries ℤ)) = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero']
  have hmul : (W.localPolynomial R : PowerSeries ℤ) * W.localPowerSeries R = 1 :=
    PowerSeries.mul_invOfUnit _ 1 h0
  have bad : ∀ c : ℤ, |c| ≤ 1 →
      (1 - PowerSeries.C c * PowerSeries.X) * W.localPowerSeries R = 1 →
      ((∀ k : ℕ, PowerSeries.coeff (k + 1) (W.localPowerSeries R) =
        PowerSeries.coeff 1 (W.localPowerSeries R) * PowerSeries.coeff k (W.localPowerSeries R)) ∧
      |PowerSeries.coeff 1 (W.localPowerSeries R)| ≤ 1) := by
    intro c hc h
    obtain ⟨hc0, hrec⟩ := coeff_rec_one c _ h
    have hc1 : PowerSeries.coeff 1 (W.localPowerSeries R) = c := by
      have := hrec 0
      simpa [hc0] using this
    refine ⟨fun k => ?_, by rw [hc1]; exact hc⟩
    rw [hrec k, hc1]
  simp only [WeierstrassCurve.localPolynomial] at hmul
  split_ifs at hmul with hg hs hm
  · left
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] at hmul
    obtain ⟨-, h1, hk⟩ := coeff_rec_two _ _ _ hmul
    refine ⟨hg, h1, fun k => ?_⟩
    rw [hk k, h1]
  · right
    refine bad 1 (by norm_num) ?_
    simpa using hmul
  · right
    refine bad (-1) (by norm_num) ?_
    simpa using hmul
  · right
    refine bad 0 (by norm_num) ?_
    simpa using hmul

end OMA.SolH1

namespace OMA.SolH1

open WeierstrassCurve IsDedekindDomain NumberField

lemma mul_apply_pow_congr {p : ℕ} (hp : p.Prime) {A A' B B' : ArithmeticFunction ℤ}
    (hA : ∀ j, A (p ^ j) = A' (p ^ j)) (hB : ∀ j, B (p ^ j) = B' (p ^ j)) (k : ℕ) :
    (A * B) (p ^ k) = (A' * B') (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ hx'.1)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ hx'.1)
  rw [hi, hj, hA, hB]

lemma prod_apply_pow_eq_one {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℤ)
    {p : ℕ} (hp : p.Prime)
    (hF : ∀ i ∈ s, ∀ j, F i (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) :
    ∀ j, (∏ i ∈ s, F i) (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
  refine Finset.prod_induction F
    (fun G => ∀ j, G (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) ?_ (fun j => rfl) hF
  intro A B hA hB j
  rw [mul_apply_pow_congr hp hA hB j, one_mul]

lemma eulerProduct_apply_pow {ι : Type*} (q : ι → ℕ) (hq : Northcott q)
    (f : ι → PowerSeries ℤ) (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1)
    {p : ℕ} (hp : p.Prime) (v : ι) (hqv : q v = p)
    (hother : ∀ i, i ≠ v → ∀ j, ArithmeticFunction.ofPowerSeries (q i) (f i) (p ^ j) =
      (1 : ArithmeticFunction ℤ) (p ^ j)) (k : ℕ) :
    ArithmeticFunction.eulerProduct (fun i => ArithmeticFunction.ofPowerSeries (q i) (f i))
      (p ^ k) = PowerSeries.coeff k (f v) := by
  classical
  have := hq
  obtain ⟨s, hs, hvs⟩ := ((ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q f hf
    (p ^ k)).and (Filter.eventually_ge_atTop {v})).exists
  rw [← hs]
  have hv : v ∈ s := Finset.singleton_subset_iff.mp hvs
  rw [← Finset.mul_prod_erase s _ hv,
    mul_apply_pow_congr hp (fun j => rfl) (prod_apply_pow_eq_one (s.erase v) _ hp
      (fun i hi => hother i (Finset.ne_of_mem_erase hi))) k, mul_one]
  have h1 : 1 < q v := by rw [hqv]; exact hp.one_lt
  rw [← hqv, ArithmeticFunction.ofPowerSeries_apply_pow h1]

lemma other_factor (f : PowerSeries ℤ) (hf : PowerSeries.constantCoeff f = 1) {l p : ℕ}
    (hl : l.Prime) (hp : p.Prime) (hne : l ≠ p) (j : ℕ) :
    ArithmeticFunction.ofPowerSeries l f (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
  rcases j with _ | j
  · simp [hf]
  · have hpj : 1 < p ^ (j + 1) := Nat.one_lt_pow (Nat.succ_ne_zero j) hp.one_lt
    have hn : ¬∃ m, (fun x => l ^ x) m = p ^ (j + 1) := by
      rintro ⟨m, hm⟩
      have hm' : l ^ m = p ^ (j + 1) := hm
      rcases m with _ | m
      · rw [pow_zero] at hm'
        omega
      · have hd : l ∣ p ^ (j + 1) := hm' ▸ dvd_pow_self l (Nat.succ_ne_zero m)
        exact hne ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd))
    rw [ArithmeticFunction.ofPowerSeries_apply hl.one_lt, Function.extend_apply' _ _ _ hn,
      Pi.zero_apply, ArithmeticFunction.one_apply_ne hpj.ne']

lemma card_residue (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).toEquiv,
    Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

lemma northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) =>
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  refine ⟨fun b => ?_⟩
  simp only [card_residue]
  have hinj : Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
  exact (Set.finite_Iic b).preimage hinj.injOn

lemma LFunction_apply_pow (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ}
    (hp : p.Prime) (hv : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p) (k : ℕ) :
    E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
  have hother : ∀ w : HeightOneSpectrum (𝓞 ℚ), w ≠ v → ∀ j,
      ArithmeticFunction.ofPowerSeries
        (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)))
        ((E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
        (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
    intro w hw j
    rw [card_residue]
    refine other_factor _ (localPowerSeries_constantCoeff' _)
      (Rat.HeightOneSpectrum.primesEquiv w).2 hp ?_ j
    intro h
    apply hw
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact Subtype.ext (h.trans hv.symm)
  exact eulerProduct_apply_pow
    (fun w : HeightOneSpectrum (𝓞 ℚ) =>
      Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))) northcott_card
    (fun w => (E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
    (fun w => localPowerSeries_constantCoeff' _) hp v (by rw [card_residue, hv]) hother k

end OMA.SolH1

open WeierstrassCurve

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1
  intro E _ p hp
  obtain ⟨v, hv⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, hp⟩
  have hv' : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p := by rw [hv]
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    rw [OMA.SolH1.card_residue, hv']
  have hL := OMA.SolH1.LFunction_apply_pow E v hp hv'
  have hp1 : E.LFunction p = PowerSeries.coeff 1
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
    rw [← hL 1, pow_one]
  rcases OMA.SolH1.local_cases (R := v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)) with ⟨hg, h1, hrec⟩ | ⟨hrec, hab⟩
  · left
    refine ⟨IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ), inferInstance,
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero), _,
      (hasGoodReduction_iff_isElliptic_reduction _).mp hg, hcard, ?_, ?_⟩
    · rw [hp1, h1, hcard]
    · intro k
      rw [hL (k + 2), hL (k + 1), hL k, hp1, hrec k, hcard]
  · right
    refine ⟨fun k => ?_, by rw [hp1]; exact hab⟩
    rw [hL (k + 1), hL k, hp1]
    exact hrec k
