import OMAStatements.S_mo_501528

open scoped nonZeroDivisors

namespace OMA.S_mo_501528_Proof

private abbrev R := MvPolynomial (Fin 2) ℚ

private noncomputable def m₀ : Ideal R :=
  RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 2) (R := ℚ))

private lemma m₀_isMaximal : m₀.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun q =>
    ⟨MvPolynomial.C q, by simp⟩

private instance m₀_isPrime : m₀.IsPrime := m₀_isMaximal.isPrime

private abbrev A := Localization.AtPrime m₀

private noncomputable abbrev mA : Ideal A := IsLocalRing.maximalIdeal A

private abbrev Ahat := AdicCompletion mA A

private abbrev PS2 := MvPowerSeries (Fin 2) ℚ

private lemma map_m₀_eq_mA : Ideal.map (algebraMap R A) m₀ = mA :=
  Localization.AtPrime.map_eq_maximalIdeal

private lemma X_mem_m₀ (i : Fin 2) : MvPolynomial.X i ∈ m₀ := by
  change MvPolynomial.constantCoeff (MvPolynomial.X i) = 0
  simp

private lemma mem_m₀_pow_of_coeff_eq_zero {p : R} {n : ℕ}
    (hp : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n → MvPolynomial.coeff d p = 0) :
    p ∈ m₀ ^ n := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hdn : n ≤ d 0 + d 1 := by
    by_contra hlt
    exact (MvPolynomial.mem_support_iff.mp hd) (hp d (not_le.mp hlt))
  have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
      MvPolynomial.C (MvPolynomial.coeff d p) *
        ((MvPolynomial.X (0 : Fin 2)) ^ (d 0) * (MvPolynomial.X (1 : Fin 2)) ^ (d 1)) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
  rw [hmon]
  refine Ideal.mul_mem_left _ _ ?_
  have h01 : (MvPolynomial.X (0 : Fin 2)) ^ (d 0) * (MvPolynomial.X (1 : Fin 2)) ^ (d 1) ∈
      m₀ ^ (d 0 + d 1) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (X_mem_m₀ 0) _) (Ideal.pow_mem_pow (X_mem_m₀ 1) _)
  exact Ideal.pow_le_pow_right hdn h01

private noncomputable def J : Ideal PS2 :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℚ))

private def degIdeal (n : ℕ) : Ideal PS2 where
  carrier := { f | ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n → MvPowerSeries.coeff d f = 0 }
  zero_mem' _ _ := by simp
  add_mem' hf hg d hd := by simp [hf d hd, hg d hd]
  smul_mem' g f hf d hd := by
    change MvPowerSeries.coeff d (g * f) = 0
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have hv : uv.2 0 + uv.2 1 < n := by
      have h0 : uv.2 0 ≤ d 0 := by rw [← huv, Finsupp.add_apply]; omega
      have h1 : uv.2 1 ≤ d 1 := by rw [← huv, Finsupp.add_apply]; omega
      omega
    simp [hf uv.2 hv]

private lemma J_pow_le_degIdeal (n : ℕ) : J ^ n ≤ degIdeal n := by
  induction n with
  | zero =>
    intro _ _ _ hd
    omega
  | succ n ih =>
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun f hf g hg d hd => ?_
    have hf' : f ∈ degIdeal n := ih hf
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    by_cases hv : uv.2 = 0
    · rw [hv, MvPowerSeries.coeff_zero_eq_constantCoeff]
      change MvPowerSeries.coeff uv.1 f * MvPowerSeries.constantCoeff g = 0
      rw [show MvPowerSeries.constantCoeff g = 0 from hg, mul_zero]
    · have hvpos : 0 < uv.2 0 + uv.2 1 := by
        by_contra h0
        apply hv
        ext i
        fin_cases i <;> simp <;> omega
      have hu : uv.1 0 + uv.1 1 < n := by
        have h0 : uv.1 0 + uv.2 0 = d 0 := by rw [← huv, Finsupp.add_apply]
        have h1 : uv.1 1 + uv.2 1 = d 1 := by rw [← huv, Finsupp.add_apply]
        omega
      rw [hf' uv.1 hu, zero_mul]

private lemma constantCoeff_coe_eq (p : R) :
    MvPowerSeries.constantCoeff (p : PS2) = MvPolynomial.constantCoeff p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq]

private noncomputable def ψ : A →+* PS2 :=
  IsLocalization.lift (M := m₀.primeCompl) (g := MvPolynomial.coeToMvPowerSeries.ringHom) fun s => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hs : MvPolynomial.constantCoeff (s : R) ≠ 0 := s.2
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, constantCoeff_coe_eq]
    exact isUnit_iff_ne_zero.mpr hs

private lemma ψ_algebraMap (p : R) : ψ (algebraMap R A p) = (p : PS2) :=
  IsLocalization.lift_eq _ p

private lemma ψ_mem_degIdeal {n : ℕ} {a : A} (ha : a ∈ mA ^ n) : ψ a ∈ degIdeal n := by
  have hle : Ideal.map ψ (mA ^ n) ≤ degIdeal n := by
    rw [Ideal.map_pow, ← map_m₀_eq_mA, Ideal.map_map]
    refine le_trans (Ideal.pow_right_mono ?_ n) (J_pow_le_degIdeal n)
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change MvPowerSeries.constantCoeff (ψ (algebraMap R A p)) = 0
    rw [ψ_algebraMap, constantCoeff_coe_eq]
    exact hp
  exact hle (Ideal.mem_map_of_mem ψ ha)

private noncomputable def coeffMod (d : Fin 2 →₀ ℕ) : A ⧸ mA ^ (d 0 + d 1 + 1) → ℚ :=
  fun x => Quotient.liftOn' x (fun a => MvPowerSeries.coeff d (ψ a)) fun a b hab => by
    have hsub : b - a ∈ mA ^ (d 0 + d 1 + 1) := by
      have hmk : Ideal.Quotient.mk (mA ^ (d 0 + d 1 + 1)) a =
          Ideal.Quotient.mk (mA ^ (d 0 + d 1 + 1)) b := Quotient.sound' hab
      rw [eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hmk
      exact hmk
    have h0 : MvPowerSeries.coeff d (ψ (b - a)) = 0 := ψ_mem_degIdeal hsub d (Nat.lt_succ_self _)
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h0.symm

private noncomputable def ιFun (w : Ahat) : PS2 :=
  fun d => coeffMod d (AdicCompletion.evalₐ mA (d 0 + d 1 + 1) w)

private lemma coeff_ιFun_eq {w : Ahat} {n : ℕ} {a : A}
    (ha : AdicCompletion.evalₐ mA n w = Ideal.Quotient.mk (mA ^ n) a)
    {d : Fin 2 →₀ ℕ} (hd : d 0 + d 1 < n) :
    MvPowerSeries.coeff d (ιFun w) = MvPowerSeries.coeff d (ψ a) := by
  induction w using AdicCompletion.induction_on mA A with
  | _ c =>
    rw [AdicCompletion.evalₐ_mk] at ha
    have hsub1 : c.val n - a ∈ mA ^ n :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp ha
    have hle : d 0 + d 1 + 1 ≤ n := hd
    have hmk : Ideal.Quotient.mk (mA ^ (d 0 + d 1 + 1)) (c.val (d 0 + d 1 + 1)) =
        Ideal.Quotient.mk (mA ^ (d 0 + d 1 + 1)) a := by
      rw [← AdicCompletion.Ideal.mk_eq_mk mA hle c, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      exact Ideal.pow_le_pow_right hle hsub1
    change coeffMod d (AdicCompletion.evalₐ mA (d 0 + d 1 + 1) (AdicCompletion.mk mA A c)) = _
    rw [AdicCompletion.evalₐ_mk, hmk]
    rfl

private noncomputable def ι : Ahat →+* PS2 where
  toFun := ιFun
  map_one' := by
    ext d
    have h1 : AdicCompletion.evalₐ mA (d 0 + d 1 + 1) 1 =
        Ideal.Quotient.mk (mA ^ (d 0 + d 1 + 1)) 1 := by simp
    rw [coeff_ιFun_eq h1 (Nat.lt_succ_self _), map_one]
  map_zero' := by
    ext d
    have h0 : AdicCompletion.evalₐ mA (d 0 + d 1 + 1) 0 =
        Ideal.Quotient.mk (mA ^ (d 0 + d 1 + 1)) 0 := by simp
    rw [coeff_ιFun_eq h0 (Nat.lt_succ_self _), map_zero, map_zero]
  map_add' w₁ w₂ := by
    ext d
    let n := d 0 + d 1 + 1
    obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ mA n w₁)
    obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ mA n w₂)
    have h12 : AdicCompletion.evalₐ mA n (w₁ + w₂) = Ideal.Quotient.mk (mA ^ n) (a₁ + a₂) := by
      rw [map_add, ← ha₁, ← ha₂, map_add]
    rw [coeff_ιFun_eq h12 (Nat.lt_succ_self _), map_add, map_add, map_add,
      coeff_ιFun_eq ha₁.symm (Nat.lt_succ_self _),
      coeff_ιFun_eq ha₂.symm (Nat.lt_succ_self _)]
  map_mul' w₁ w₂ := by
    ext d
    let n := d 0 + d 1 + 1
    obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ mA n w₁)
    obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ mA n w₂)
    have h12 : AdicCompletion.evalₐ mA n (w₁ * w₂) = Ideal.Quotient.mk (mA ^ n) (a₁ * a₂) := by
      rw [map_mul, ← ha₁, ← ha₂, map_mul]
    rw [coeff_ιFun_eq h12 (Nat.lt_succ_self _), map_mul,
      MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have hu : uv.1 0 + uv.1 1 < n := by
      have h0 : uv.1 0 ≤ d 0 := by rw [← huv, Finsupp.add_apply]; omega
      have h1 : uv.1 1 ≤ d 1 := by rw [← huv, Finsupp.add_apply]; omega
      omega
    have hv : uv.2 0 + uv.2 1 < n := by
      have h0 : uv.2 0 ≤ d 0 := by rw [← huv, Finsupp.add_apply]; omega
      have h1 : uv.2 1 ≤ d 1 := by rw [← huv, Finsupp.add_apply]; omega
      omega
    rw [coeff_ιFun_eq ha₁.symm hu, coeff_ιFun_eq ha₂.symm hv]

private lemma ι_algebraMap (a : A) : ι (algebraMap A Ahat a) = ψ a := by
  ext d
  have h : AdicCompletion.evalₐ mA (d 0 + d 1 + 1) (algebraMap A Ahat a) =
      Ideal.Quotient.mk (mA ^ (d 0 + d 1 + 1)) a := by
    simp [AdicCompletion.algebraMap_apply]
  exact coeff_ιFun_eq h (Nat.lt_succ_self _)

private lemma ι_injective : Function.Injective ι := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [map_zero]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ mA n w)
  rw [← ha, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj m₀.primeCompl a
  have hψa : ψ a ∈ degIdeal n := by
    intro d hd
    rw [← coeff_ιFun_eq ha.symm hd]
    change MvPowerSeries.coeff d (ι w) = 0
    rw [hw, map_zero]
  have hψp : (p : PS2) ∈ degIdeal n := by
    rw [← ψ_algebraMap, ← hps, map_mul]
    exact (degIdeal n).mul_mem_right _ hψa
  have hp_mem : p ∈ m₀ ^ n := by
    refine mem_m₀_pow_of_coeff_eq_zero fun d hd => ?_
    have := hψp d hd
    simpa [MvPolynomial.coeff_coe] using this
  have hap_mem : algebraMap R A p ∈ mA ^ n := by
    rw [← map_m₀_eq_mA, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hp_mem
  have hs_unit : IsUnit (algebraMap R A (s : R)) := IsLocalization.map_units A s
  obtain ⟨u, hu⟩ := hs_unit
  have ha_eq : a = (u⁻¹ : Aˣ) * algebraMap R A p := by
    rw [← hps, ← hu, mul_comm a (u : A), ← mul_assoc, Units.inv_mul, one_mul]
  rw [ha_eq]
  exact Ideal.mul_mem_left _ _ hap_mem

private noncomputable def evalX : R →ₐ[ℚ] Polynomial (PowerSeries ℚ) :=
  MvPolynomial.aeval ![Polynomial.C PowerSeries.X, Polynomial.X]

private lemma eval_evalX (α : PowerSeries ℚ) (P : R) :
    Polynomial.eval α (evalX P) = MvPolynomial.aeval ![PowerSeries.X, α] P := by
  have h : (Polynomial.evalRingHom α).comp evalX.toRingHom =
      (MvPolynomial.aeval ![PowerSeries.X, α]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        evalX, MvPolynomial.aeval_C, Polynomial.coe_evalRingHom]
      rw [IsScalarTower.algebraMap_apply ℚ (PowerSeries ℚ) (Polynomial (PowerSeries ℚ)),
        Polynomial.algebraMap_eq, Polynomial.eval_C]
    · intro i
      fin_cases i <;> simp [evalX]
  exact RingHom.congr_fun h P

private lemma coeff_evalX (P : R) (d : Fin 2 →₀ ℕ) :
    PowerSeries.coeff (d 0) (Polynomial.coeff (evalX P) (d 1)) = MvPolynomial.coeff d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    have hmon : evalX (MvPolynomial.monomial e c) =
        Polynomial.C (PowerSeries.C c * PowerSeries.X ^ (e 0)) * Polynomial.X ^ (e 1) := by
      simp only [evalX, MvPolynomial.aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Algebra.algebraMap_eq_smul_one, map_mul, map_pow]
      rw [← mul_assoc]
      congr 1
      simp [Algebra.smul_def]
    rw [hmon, Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : d 1 = e 1
    · rw [if_pos h1, PowerSeries.coeff_C_mul_X_pow]
      by_cases h0 : d 0 = e 0
      · have hde : d = e := by ext i; fin_cases i <;> assumption
        rw [if_pos h0, hde, MvPolynomial.coeff_monomial, if_pos rfl]
      · have hde : e ≠ d := fun h => h0 (congrArg (fun f => f 0) h).symm
        rw [if_neg h0, MvPolynomial.coeff_monomial, if_neg hde]
    · have hde : e ≠ d := fun h => h1 (congrArg (fun f => f 1) h).symm
      rw [if_neg h1, map_zero, MvPolynomial.coeff_monomial, if_neg hde]
  | add p q hp hq =>
    simp [hp, hq]

private lemma evalX_injective : Function.Injective evalX := by
  intro p q hpq
  ext d
  rw [← coeff_evalX p d, ← coeff_evalX q d, hpq]

private lemma exists_transcendental :
    ∃ α : PowerSeries ℚ, PowerSeries.constantCoeff α = 0 ∧
      ∀ P : R, P ≠ 0 → MvPolynomial.aeval ![PowerSeries.X, α] P ≠ 0 := by
  classical
  let S : Set (PowerSeries ℚ) := { α | PowerSeries.constantCoeff α = 0 }
  let Z : Set (PowerSeries ℚ) :=
    ⋃ (P : R) (_ : P ≠ 0), { α | MvPolynomial.aeval ![PowerSeries.X, α] P = 0 }
  have hS_uncount : ¬ S.Countable := by
    intro hSc
    let emb : (ℕ → Bool) → S := fun b =>
      ⟨PowerSeries.mk fun n => match n with | 0 => 0 | k + 1 => if b k then 1 else 0, by
        simp [S]⟩
    have hemb : Function.Injective emb := by
      intro b₁ b₂ h
      funext k
      have hk := congrArg (fun x : S => PowerSeries.coeff (k + 1) x.1) h
      simp only [emb, PowerSeries.coeff_mk] at hk
      cases hb1 : b₁ k <;> cases hb2 : b₂ k <;> simp [hb1, hb2] at hk ⊢
    have : Countable S := hSc.to_subtype
    have : Countable (ℕ → Bool) := hemb.countable
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨k, hk⟩ := hg fun n => !(g n n)
    have hkk := congrFun hk k
    cases h : g k k <;> simp [h] at hkk
  have hR_count : Countable R :=
    Function.Injective.countable
      (f := fun p : R =>
        Finsupp.mk p.support (fun d => MvPolynomial.coeff d p) fun _ => MvPolynomial.mem_support_iff)
      fun p q hpq => MvPolynomial.ext _ _ fun d => congrArg (fun f => f d) hpq
  have hZ_count : Z.Countable := by
    refine Set.countable_iUnion fun P => Set.countable_iUnion fun hP => ?_
    have hq : evalX P ≠ 0 := fun h0 => hP (evalX_injective (by rwa [map_zero]))
    refine ((evalX P).roots.toFinset.finite_toSet.subset fun α hα => ?_).countable
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq]
    rw [Polynomial.IsRoot.def, eval_evalX]
    exact hα
  have hne : (S \ Z).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact hS_uncount (hZ_count.mono h)
  obtain ⟨α, hαS, hαZ⟩ := hne
  refine ⟨α, hαS, fun P hP h0 => hαZ ?_⟩
  exact Set.mem_iUnion₂.mpr ⟨P, hP, h0⟩

private lemma coeff_subst_X0 (α : PowerSeries ℚ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
      (MvPowerSeries.subst (fun _ : Unit => MvPowerSeries.X (0 : Fin 2) (R := ℚ)) α) =
      if d 1 = 0 then PowerSeries.coeff (d 0) α else 0 := by
  have hb : MvPowerSeries.HasSubst (fun _ : Unit => MvPowerSeries.X (0 : Fin 2) (R := ℚ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp
  rw [MvPowerSeries.coeff_subst hb α d]
  have hterm : ∀ e : Unit →₀ ℕ,
      (MvPowerSeries.coeff e α) •
        MvPowerSeries.coeff d (e.prod fun (_ : Unit) n => (MvPowerSeries.X (0 : Fin 2) (R := ℚ)) ^ n) =
      if e = Finsupp.single () (d 0) ∧ d 1 = 0 then PowerSeries.coeff (d 0) α else 0 := by
    intro e
    have hprod : (e.prod fun (_ : Unit) n => (MvPowerSeries.X (0 : Fin 2) (R := ℚ)) ^ n) =
        MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) (e ())) (1 : ℚ) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_unique,
        MvPowerSeries.X_pow_eq]
    rw [hprod, MvPowerSeries.coeff_monomial]
    by_cases h1 : d 1 = 0
    · by_cases he : e = Finsupp.single () (d 0)
      · have hde : d = Finsupp.single (0 : Fin 2) (e ()) := by
          ext i; fin_cases i <;> simp [he, h1]
        rw [if_pos hde, if_pos ⟨he, h1⟩, smul_eq_mul, mul_one, he]
        rfl
      · have hde : d ≠ Finsupp.single (0 : Fin 2) (e ()) := by
          intro h
          apply he
          ext
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
          simpa using this.symm
        rw [if_neg hde, if_neg (fun hc => he hc.1), smul_zero]
    · have hde : d ≠ Finsupp.single (0 : Fin 2) (e ()) := by
        intro h
        apply h1
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        simpa using this
      rw [if_neg hde, if_neg (fun hc => h1 hc.2), smul_zero]
  simp_rw [hterm]
  by_cases h1 : d 1 = 0
  · simp only [h1, and_true, ↓reduceIte]
    rw [finsum_eq_single _ (Finsupp.single () (d 0))]
    · simp
    · intro e he
      simp [he]
  · simp [h1]

private lemma flat_of_injective_to_field {B K : Type*} [CommRing B] [IsDomain B]
    [Field K] [Algebra B K] (hinj : Function.Injective (algebraMap B K)) :
    Module.Flat B K := by
  let φK : FractionRing B →+* K := IsFractionRing.lift hinj
  let _ : Algebra (FractionRing B) K := φK.toAlgebra
  have : IsScalarTower B (FractionRing B) K := ⟨fun r x y => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra, map_mul, IsFractionRing.lift_algebraMap, mul_assoc]⟩
  exact Module.Flat.trans B (FractionRing B) K

private noncomputable def zPoly (α : PowerSeries ℚ) (n : ℕ) : R :=
  MvPolynomial.X 1 -
    ∑ k ∈ Finset.range n, MvPolynomial.C (PowerSeries.coeff k α) * (MvPolynomial.X 0) ^ k

private lemma zPoly_cauchy (α : PowerSeries ℚ) {m n : ℕ} (hmn : m ≤ n) :
    algebraMap R A (zPoly α m) ≡ algebraMap R A (zPoly α n)
      [SMOD (mA ^ m • ⊤ : Submodule A A)] := by
  have hdiff_mem : zPoly α m - zPoly α n ∈ m₀ ^ m := by
    have hdiff : zPoly α m - zPoly α n =
        ∑ k ∈ Finset.Ico m n,
          MvPolynomial.C (PowerSeries.coeff k α) * (MvPolynomial.X 0) ^ k := by
      simp only [zPoly]
      rw [sub_sub_sub_cancel_left, ← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    rw [hdiff]
    refine Ideal.sum_mem _ fun k hk => ?_
    refine Ideal.mul_mem_left _ _ ?_
    exact Ideal.pow_le_pow_right (Finset.mem_Ico.mp hk).1 (Ideal.pow_mem_pow (X_mem_m₀ 0) k)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub, ← map_m₀_eq_mA, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem (algebraMap R A) hdiff_mem

private noncomputable def zElem (α : PowerSeries ℚ) : Ahat :=
  AdicCompletion.mk mA A ⟨fun n => algebraMap R A (zPoly α n), zPoly_cauchy α⟩

private lemma ι_zElem (α : PowerSeries ℚ) :
    ι (zElem α) =
      MvPowerSeries.X (1 : Fin 2) -
        MvPowerSeries.subst (fun _ : Unit => MvPowerSeries.X (0 : Fin 2) (R := ℚ)) α := by
  ext d
  let n := d 0 + d 1 + 1
  have hz_eval : AdicCompletion.evalₐ mA n (zElem α) =
      Ideal.Quotient.mk (mA ^ n) (algebraMap R A (zPoly α n)) :=
    AdicCompletion.evalₐ_mk mA n _
  rw [show MvPowerSeries.coeff d (ι (zElem α)) =
      MvPowerSeries.coeff d (ψ (algebraMap R A (zPoly α n))) from
    coeff_ιFun_eq hz_eval (Nat.lt_succ_self _)]
  rw [ψ_algebraMap, MvPolynomial.coeff_coe, map_sub, coeff_subst_X0]
  dsimp only [zPoly]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
  congr 1
  · rw [MvPolynomial.coeff_X, MvPowerSeries.coeff_X]
    by_cases h : d = Finsupp.single 1 1 <;> simp [h, eq_comm]
  · have hsum : ∀ k ∈ Finset.range n,
        MvPolynomial.coeff d
          (MvPolynomial.C (PowerSeries.coeff k α) * (MvPolynomial.X (0 : Fin 2)) ^ k) =
        if d = Finsupp.single 0 k then PowerSeries.coeff k α else 0 := by
      intro k _
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      by_cases h : d = Finsupp.single 0 k <;> simp [h, eq_comm]
    rw [Finset.sum_congr rfl hsum]
    by_cases h1 : d 1 = 0
    · have hd_eq : d = Finsupp.single 0 (d 0) := by ext i; fin_cases i <;> simp [h1]
      rw [if_pos h1, Finset.sum_eq_single (d 0)]
      · rw [if_pos hd_eq]
      · intro k _ hk
        have : d ≠ Finsupp.single 0 k := fun h =>
          hk (by have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simpa using h0.symm)
        simp [this]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : d ≠ Finsupp.single 0 k :=
        fun h => h1 (by simpa using congrArg (fun f => f 1) h)
      simp [this]

private lemma zElem_isRegular (α : PowerSeries ℚ) : IsRegular (zElem α) := by
  have hιz_ne : ι (zElem α) ≠ 0 := by
    intro h0
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1))
      ((ι_zElem α).symm.trans h0)
    rw [map_sub, map_zero, coeff_subst_X0, MvPowerSeries.coeff_X] at hc
    simp at hc
  have hleft : IsLeftRegular (zElem α) := fun u v huv => by
    dsimp only at huv
    apply ι_injective
    have hmul : ι (zElem α) * (ι u - ι v) = 0 := by
      rw [mul_sub, ← map_mul, ← map_mul, huv, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hιz_ne)
  exact ⟨hleft, fun u v huv => hleft (by simpa [mul_comm] using huv)⟩

end OMA.S_mo_501528_Proof

open OMA.S_mo_501528_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_501528.main := by
  obtain ⟨α, hα₀, hα_trans⟩ := exists_transcendental
  let a : Fin 2 → PowerSeries ℚ := ![PowerSeries.X, α]
  have ha : MvPowerSeries.HasSubst a :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      fin_cases i
      · change MvPowerSeries.constantCoeff (MvPowerSeries.X () (R := ℚ)) = 0
        simp
      · exact hα₀
  let φhat : Ahat →+* PowerSeries ℚ := (MvPowerSeries.substAlgHom ha).toRingHom.comp ι
  let F := FractionRing (PowerSeries ℚ)
  let φF : Ahat →+* F := (algebraMap (PowerSeries ℚ) F).comp φhat
  let instAlgAhat : Algebra Ahat F := φF.toAlgebra
  let instAlgA : Algebra A F := (φF.comp (algebraMap A Ahat)).toAlgebra
  have instTower : IsScalarTower A Ahat F := ⟨fun r x y => by
    change φF (r • x) * y = φF (algebraMap A Ahat r) * (φF x * y)
    have hsmul : r • x = algebraMap A Ahat r * x := Algebra.smul_def r x
    rw [hsmul, map_mul, mul_assoc]⟩
  have hφA_inj : Function.Injective (algebraMap A F) := by
    change Function.Injective (φF.comp (algebraMap A Ahat))
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : φhat (algebraMap A Ahat x) = 0 :=
      (IsFractionRing.injective (PowerSeries ℚ) F) (by simpa [φF] using hx)
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj m₀.primeCompl x
    have hp0 : MvPolynomial.aeval a p = 0 := by
      have h1 : φhat (algebraMap A Ahat (algebraMap R A p)) = 0 := by
        rw [← hps, map_mul, map_mul, h0, zero_mul]
      simpa [φhat, ι_algebraMap, ψ_algebraMap, MvPowerSeries.subst_coe] using h1
    have hp : p = 0 := by
      by_contra hne
      exact hα_trans p hne hp0
    have hs_unit : IsUnit (algebraMap R A (s : R)) := IsLocalization.map_units A s
    have hxs : x * algebraMap R A (s : R) = 0 := by rw [hps, hp, map_zero]
    exact (hs_unit.mul_left_eq_zero).mp hxs
  have hflatA : Module.Flat A F := flat_of_injective_to_field hφA_inj
  have hnotFlat : ¬ Module.Flat Ahat F := by
    intro hflat
    have hφz : φhat (zElem α) = 0 := by
      change MvPowerSeries.substAlgHom ha (ι (zElem α)) = 0
      rw [ι_zElem α, map_sub, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_apply]
      have hb : MvPowerSeries.HasSubst (fun _ : Unit => MvPowerSeries.X (0 : Fin 2) (R := ℚ)) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp
      rw [MvPowerSeries.subst_comp_subst_apply hb ha]
      have hcomp :
          (fun _ : Unit => MvPowerSeries.subst a (MvPowerSeries.X (0 : Fin 2) (R := ℚ))) =
            MvPowerSeries.X := by
        funext u
        cases u
        rw [MvPowerSeries.subst_X ha]
        rfl
      rw [hcomp, MvPowerSeries.subst_self]
      simp [a]
    have hsmul : IsSMulRegular F (zElem α) :=
      Module.Flat.isSMulRegular_of_isRegular (zElem_isRegular α)
    have hz1 : zElem α • (1 : F) = zElem α • (0 : F) := by
      rw [smul_zero, Algebra.smul_def, mul_one]
      change φF (zElem α) = 0
      simp [φF, hφz]
    exact one_ne_zero (hsmul hz1)
  exact ⟨A, inferInstance, inferInstance, inferInstance,
    F, inferInstance, inferInstance, inferInstance, instTower, hflatA, hnotFlat⟩
