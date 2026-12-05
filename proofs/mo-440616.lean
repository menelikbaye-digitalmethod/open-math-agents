import OMAStatements.S_mo_440616

namespace OMA.P_mo_440616

private lemma derivationToCotangentHom_apply {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (I : Ideal R) (D : Derivation k R R) (f : R) (hf : f ∈ I) :
    OMA.S_mo_440616.derivationToCotangentHom k R I D (I.toCotangent ⟨f, hf⟩) =
      Ideal.Quotient.mk I (D f) :=
  rfl

private lemma derivation_eq_sum_pderiv {k : Type*} [CommRing k] {n : ℕ}
    (D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
    (f : MvPolynomial (Fin n) k) :
    D f = ∑ i : Fin n, D (MvPolynomial.X i) * MvPolynomial.pderiv i f := by
  have hsum_apply :
      ∀ (S : Finset (Fin n))
        (g : Fin n → Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
        (a : MvPolynomial (Fin n) k),
        (∑ i ∈ S, g i) a = ∑ i ∈ S, g i a := by
    intro S g a
    induction S using Finset.induction with
    | empty => simp
    | insert i S hi ih => simp [Finset.sum_insert hi, ih]
  let D' : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) :=
    ∑ i : Fin n, D (MvPolynomial.X i) • MvPolynomial.pderiv i
  have hDD' : D = D' := by
    apply MvPolynomial.derivation_ext
    intro j
    dsimp only [D']
    rw [hsum_apply]
    simp only [Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [MvPolynomial.pderiv_X_self, mul_one]
    · intro i _ hij
      rw [MvPolynomial.pderiv_X_of_ne hij.symm, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  nth_rw 1 [hDD']
  dsimp only [D']
  rw [hsum_apply]
  simp only [Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma jacobian_criterion {k : Type*} [CommRing k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) :
    Function.Surjective (OMA.S_mo_440616.derivationToCotangentHom k (MvPolynomial (Fin n) k) I) ↔
      ∀ φ : I.Cotangent →ₗ[MvPolynomial (Fin n) k ⧸ I] MvPolynomial (Fin n) k ⧸ I,
        ∃ v : Fin n → MvPolynomial (Fin n) k ⧸ I,
          ∀ (f : MvPolynomial (Fin n) k) (hf : f ∈ I),
            φ (I.toCotangent ⟨f, hf⟩) =
              ∑ i : Fin n, v i * Ideal.Quotient.mk I (MvPolynomial.pderiv i f) := by
  constructor
  · intro hsurj φ
    obtain ⟨D, rfl⟩ := hsurj φ
    refine ⟨fun i => Ideal.Quotient.mk I (D (MvPolynomial.X i)), fun f hf => ?_⟩
    rw [derivationToCotangentHom_apply, derivation_eq_sum_pderiv D f, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
  · intro hfac φ
    obtain ⟨v, hv⟩ := hfac φ
    choose w hw using fun i => Ideal.Quotient.mk_surjective (v i)
    refine ⟨MvPolynomial.mkDerivation k w, ?_⟩
    ext m
    obtain ⟨⟨f, hf⟩, rfl⟩ := I.toCotangent_surjective m
    rw [derivationToCotangentHom_apply, derivation_eq_sum_pderiv _ f, map_sum, hv f hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.mkDerivation_X, map_mul, hw i]

private lemma exists_cotangentHom_span_singleton_eq_one {R : Type*} [CommRing R]
    (f : R) (hnzd : ∀ g : R, g * f = 0 → g = 0) :
    let I : Ideal R := Ideal.span {f}
    ∃ φ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I,
      φ (I.toCotangent ⟨f, Ideal.subset_span rfl⟩) = 1 := by
  classical
  intro I
  have hmem : ∀ x : I, ∃ g : R, x.1 = f * g := fun x =>
    Ideal.mem_span_singleton.mp x.2
  let qFun : I → R := fun x => Classical.choose (hmem x)
  have hqFun : ∀ x : I, f * qFun x = x.1 := fun x => (Classical.choose_spec (hmem x)).symm
  have huniq : ∀ (x : I) (g : R), f * g = x.1 → g = qFun x := fun x g hg => by
    have hdiff : (g - qFun x) * f = 0 := by
      rw [sub_mul, mul_comm g f, mul_comm (qFun x) f, hg, hqFun x, sub_self]
    exact sub_eq_zero.mp (hnzd (g - qFun x) hdiff)
  let ψ : I →ₗ[R] (R ⧸ I) :=
    { toFun := fun x => Ideal.Quotient.mk I (qFun x)
      map_add' := fun x y => by
        have hadd : qFun (x + y) = qFun x + qFun y :=
          (huniq (x + y) (qFun x + qFun y) (by rw [mul_add, hqFun x, hqFun y]; rfl)).symm
        rw [hadd, map_add]
      map_smul' := fun r x => by
        have hsmul : qFun (r • x) = r * qFun x :=
          (huniq (r • x) (r * qFun x) (by
            rw [mul_left_comm, hqFun x]
            rfl)).symm
        rw [RingHom.id_apply, hsmul, map_mul]
        rfl }
  have hvan : ∀ x y : I, ψ (x * y) = 0 := fun x y => by
    change Ideal.Quotient.mk I (qFun (x * y)) = 0
    have hprod : qFun (x * y) = qFun x * y.1 :=
      (huniq (x * y) (qFun x * y.1) (by
        rw [← mul_assoc, hqFun x]
        rfl)).symm
    rw [hprod, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left I (qFun x) y.2
  let base : I.Cotangent →ₗ[R] (R ⧸ I) := Ideal.Cotangent.lift ψ hvan
  let φ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I :=
    { toFun := base
      map_add' := base.map_add'
      map_smul' := fun q m => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change base (r • m) = r • base m
        exact base.map_smul r m }
  refine ⟨φ, ?_⟩
  change Ideal.Quotient.mk I (qFun ⟨f, Ideal.subset_span rfl⟩) = 1
  have hone : qFun ⟨f, Ideal.subset_span rfl⟩ = 1 :=
    (huniq ⟨f, Ideal.subset_span rfl⟩ 1 (mul_one f)).symm
  rw [hone, map_one]

private lemma principal_ideal_criterion {k : Type*} [CommRing k] (n : ℕ)
    (f : MvPolynomial (Fin n) k)
    (hnzd : ∀ g : MvPolynomial (Fin n) k, g * f = 0 → g = 0) :
    let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span {f}
    Function.Surjective (OMA.S_mo_440616.derivationToCotangentHom k (MvPolynomial (Fin n) k) I) ↔
      I ⊔ Ideal.span (Set.range (fun i : Fin n => MvPolynomial.pderiv i f)) = ⊤ := by
  intro I
  let R := MvPolynomial (Fin n) k
  constructor
  · intro hsurj
    obtain ⟨φ, hφ⟩ := exists_cotangentHom_span_singleton_eq_one f hnzd
    obtain ⟨D, hD⟩ := hsurj φ
    have h1 : Ideal.Quotient.mk I (D f) = 1 := by
      rw [← derivationToCotangentHom_apply I D f (Ideal.subset_span rfl), hD, hφ]
    have hsum_mem :
        1 - ∑ i : Fin n, D (MvPolynomial.X i) * MvPolynomial.pderiv i f ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ← derivation_eq_sum_pderiv D f,
        h1, sub_self]
    have hjac_mem :
        ∑ i : Fin n, D (MvPolynomial.X i) * MvPolynomial.pderiv i f ∈
          Ideal.span (Set.range (fun i : Fin n => MvPolynomial.pderiv i f)) := by
      refine Submodule.sum_mem _ fun i _ => ?_
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [Ideal.eq_top_iff_one]
    have hdecomp :
        (1 : R) =
          (1 - ∑ i : Fin n, D (MvPolynomial.X i) * MvPolynomial.pderiv i f) +
            ∑ i : Fin n, D (MvPolynomial.X i) * MvPolynomial.pderiv i f := by
      ring
    rw [hdecomp]
    exact Submodule.add_mem_sup hsum_mem hjac_mem
  · intro htop φ
    have h1 : (1 : R) ∈ I ⊔ Ideal.span (Set.range (fun i : Fin n => MvPolynomial.pderiv i f)) := by
      rw [htop]
      trivial
    rw [Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    have hb' :
        b ∈ Submodule.span R (Set.range (fun i : Fin n => MvPolynomial.pderiv i f)) := hb
    rw [Submodule.mem_span_range_iff_exists_fun] at hb'
    obtain ⟨w, hw⟩ := hb'
    have hmk_sum : Ideal.Quotient.mk I (∑ i : Fin n, w i * MvPolynomial.pderiv i f) = 1 := by
      have hsum_eq : ∑ i : Fin n, w i * MvPolynomial.pderiv i f = b := by
        simpa only [smul_eq_mul] using hw
      rw [hsum_eq, show b = 1 - a by rw [← hab]; ring, map_sub, map_one,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha, sub_zero]
    obtain ⟨c₀, hc₀⟩ :=
      Ideal.Quotient.mk_surjective (φ (I.toCotangent ⟨f, Ideal.subset_span rfl⟩))
    refine ⟨MvPolynomial.mkDerivation k (fun i => c₀ * w i), ?_⟩
    ext m
    obtain ⟨⟨x, hx⟩, rfl⟩ := I.toCotangent_surjective m
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hx
    have hLHS :
        OMA.S_mo_440616.derivationToCotangentHom k R I
            (MvPolynomial.mkDerivation k (fun i => c₀ * w i))
            (I.toCotangent ⟨f * g, hx⟩) =
          Ideal.Quotient.mk I (g * c₀) := by
      rw [derivationToCotangentHom_apply]
      have hDf :
          MvPolynomial.mkDerivation k (fun i => c₀ * w i) f =
            c₀ * ∑ i : Fin n, w i * MvPolynomial.pderiv i f := by
        rw [derivation_eq_sum_pderiv]
        simp only [MvPolynomial.mkDerivation_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hDfg :
          MvPolynomial.mkDerivation k (fun i => c₀ * w i) (f * g) =
            f * MvPolynomial.mkDerivation k (fun i => c₀ * w i) g +
              g * MvPolynomial.mkDerivation k (fun i => c₀ * w i) f := by
        simpa only [smul_eq_mul] using
          (MvPolynomial.mkDerivation k (fun i => c₀ * w i)).leibniz f g
      have hfI : f ∈ I := Ideal.subset_span rfl
      rw [hDfg, map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hfI,
        zero_mul, zero_add, hDf, map_mul, hmk_sum, mul_one, map_mul]
    have hRHS : φ (I.toCotangent ⟨f * g, hx⟩) = Ideal.Quotient.mk I (g * c₀) := by
      have hsmul : (⟨f * g, hx⟩ : I) = g • ⟨f, Ideal.subset_span rfl⟩ := by
        ext
        simp [smul_eq_mul, mul_comm]
      have hmk_smul : (g • I.toCotangent ⟨f, Ideal.subset_span rfl⟩) =
          (Ideal.Quotient.mk I g) • I.toCotangent ⟨f, Ideal.subset_span rfl⟩ := rfl
      rw [hsmul, map_smul, hmk_smul, map_smul, ← hc₀, smul_eq_mul, ← map_mul]
    rw [hLHS, hRHS]

private lemma loc_not_surjective :
    ∃ (R_loc : Type) (_ : CommRing R_loc) (_ : IsRegularLocalRing R_loc) (_ : Algebra ℚ R_loc)
      (a : R_loc),
      RingTheory.Sequence.IsRegular R_loc [a] ∧
        ¬ Function.Surjective
          (OMA.S_mo_440616.derivationToCotangentHom ℤ R_loc (Ideal.span {a})) ∧
        ¬ Function.Surjective
          (OMA.S_mo_440616.derivationToCotangentHom ℚ R_loc (Ideal.span {a})) := by
  let p : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
  have hirr : Irreducible (Polynomial.X : Polynomial ℚ) := Polynomial.irreducible_X
  have hp_max : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  have : p.IsPrime := hp_max.isPrime
  let R_loc := Localization.AtPrime p
  let x : R_loc := algebraMap (Polynomial ℚ) R_loc Polynomial.X
  let a : R_loc := x ^ 2
  have hx_mem : x ∈ IsLocalRing.maximalIdeal R_loc :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R_loc p Polynomial.X).mpr
      (Ideal.subset_span rfl)
  have ha_mem : a ∈ IsLocalRing.maximalIdeal R_loc := by
    rw [show a = x * x from sq x]
    exact Ideal.mul_mem_left (IsLocalRing.maximalIdeal R_loc) x hx_mem
  have hx_ne : x ≠ 0 := by
    have hinj : Function.Injective (algebraMap (Polynomial ℚ) R_loc) :=
      IsLocalization.injective R_loc fun s hs =>
        mem_nonZeroDivisors_of_ne_zero fun h0 =>
          (Ideal.mem_primeCompl_iff.mp hs) (by rw [h0]; exact p.zero_mem)
    intro h0
    apply Polynomial.X_ne_zero (R := ℚ)
    exact hinj (by simpa only [map_zero] using h0)
  have ha_ne : a ≠ 0 := pow_ne_zero 2 hx_ne
  have ha_nzd : ∀ g : R_loc, g * a = 0 → g = 0 := fun g hg =>
    (mul_eq_zero.mp hg).resolve_right ha_ne
  have hreg : RingTheory.Sequence.IsRegular R_loc [a] := by
    rw [RingTheory.Sequence.isRegular_iff]
    refine ⟨?_, ?_⟩
    · rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
      intro i
      fin_cases i
      change IsSMulRegular (R_loc ⧸ (Ideal.ofList ([] : List R_loc) • ⊤ : Submodule R_loc R_loc)) a
      have hbot : (Ideal.ofList ([] : List R_loc) • ⊤ : Submodule R_loc R_loc) = ⊥ := by
        rw [Ideal.ofList_nil, Submodule.bot_smul]
      let e : (R_loc ⧸ (Ideal.ofList ([] : List R_loc) • ⊤ : Submodule R_loc R_loc)) ≃ₗ[R_loc] R_loc :=
        Submodule.quotEquivOfEqBot _ hbot
      rw [e.isSMulRegular_congr a]
      exact fun _ _ h => mul_left_cancel₀ ha_ne h
    · intro htop
      have h1 : (1 : R_loc) ∈ (⊤ : Submodule R_loc R_loc) := trivial
      rw [htop] at h1
      have hle : Ideal.ofList [a] • (⊤ : Submodule R_loc R_loc) ≤ IsLocalRing.maximalIdeal R_loc := by
        rw [Ideal.ofList_singleton]
        refine Submodule.smul_le.2 fun r hr y _ => ?_
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
        exact Ideal.mul_mem_right y _ (Ideal.mul_mem_right q _ ha_mem)
      exact (IsLocalRing.maximalIdeal.isMaximal R_loc).ne_top
        ((Ideal.eq_top_iff_one _).mpr (hle h1))
  have hnot_surj :
      ∀ (k₀ : Type) [CommRing k₀] [Algebra k₀ R_loc],
        ¬ Function.Surjective
          (OMA.S_mo_440616.derivationToCotangentHom k₀ R_loc (Ideal.span {a})) := by
    intro k₀ _ _ hsurj
    obtain ⟨φ, hφ⟩ := exists_cotangentHom_span_singleton_eq_one a ha_nzd
    obtain ⟨D, hD⟩ := hsurj φ
    have h1 : Ideal.Quotient.mk (Ideal.span {a}) (D a) = 1 := by
      rw [← derivationToCotangentHom_apply (Ideal.span {a}) D a (Ideal.subset_span rfl), hD, hφ]
    have hDa : D a = 2 * x * D x := by
      have hsq : a = x * x := sq x
      rw [hsq, D.leibniz, smul_eq_mul]
      ring
    have hsub : 1 - D a ∈ Ideal.span {a} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
    have hle_max : Ideal.span {a} ≤ IsLocalRing.maximalIdeal R_loc :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)
    have hDa_max : D a ∈ IsLocalRing.maximalIdeal R_loc := by
      rw [hDa, mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hx_mem)
    have h1_max : (1 : R_loc) ∈ IsLocalRing.maximalIdeal R_loc := by
      have hsum := (IsLocalRing.maximalIdeal R_loc).add_mem (hle_max hsub) hDa_max
      simpa only [sub_add_cancel] using hsum
    exact (IsLocalRing.maximalIdeal.isMaximal R_loc).ne_top
      ((Ideal.eq_top_iff_one _).mpr h1_max)
  exact ⟨R_loc, inferInstance, inferInstance, inferInstance, a, hreg,
    @hnot_surj ℤ _ (Ring.toIntAlgebra R_loc), hnot_surj ℚ⟩

private lemma coordinate_ideal_surjective {k : Type*} [CommRing k] (n : ℕ) (S : Set (Fin n)) :
    let I : Ideal (MvPolynomial (Fin n) k) :=
      Ideal.span ((fun i : Fin n => MvPolynomial.X i) '' S)
    Function.Surjective (OMA.S_mo_440616.derivationToCotangentHom k (MvPolynomial (Fin n) k) I) := by
  classical
  intro I φ
  let w : Fin n → MvPolynomial (Fin n) k := fun i =>
    if hi : i ∈ S then
      Classical.choose
        (Ideal.Quotient.mk_surjective
          (φ (I.toCotangent ⟨MvPolynomial.X i, Ideal.subset_span ⟨i, hi, rfl⟩⟩)))
    else 0
  have hw : ∀ (i : Fin n) (hi : i ∈ S),
      Ideal.Quotient.mk I (w i) =
        φ (I.toCotangent ⟨MvPolynomial.X i, Ideal.subset_span ⟨i, hi, rfl⟩⟩) := fun i hi => by
    simp only [w, dif_pos hi]
    exact Classical.choose_spec
      (Ideal.Quotient.mk_surjective
        (φ (I.toCotangent ⟨MvPolynomial.X i, Ideal.subset_span ⟨i, hi, rfl⟩⟩)))
  let D := MvPolynomial.mkDerivation k w
  refine ⟨D, ?_⟩
  ext m
  obtain ⟨⟨x, hx⟩, rfl⟩ := I.toCotangent_surjective m
  change Ideal.Quotient.mk I (D x) = φ (I.toCotangent ⟨x, hx⟩)
  have hx' : x ∈ Submodule.span (MvPolynomial (Fin n) k)
      ((fun i : Fin n => MvPolynomial.X i) '' S) := hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [MvPolynomial.mkDerivation_X, hw i hi]
  | zero =>
    have hz : (⟨0, hx⟩ : I) = 0 := rfl
    rw [map_zero, map_zero, hz, map_zero, map_zero]
  | add y z hy hz ihy ihz =>
    have hadd : (⟨y + z, hx⟩ : I) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    rw [map_add, map_add, hadd, map_add, map_add, ihy hy, ihz hz]
  | smul r y hy ihy =>
    have hsmul : (⟨r • y, hx⟩ : I) = r • ⟨y, hy⟩ := rfl
    have hmk_smul : (r • I.toCotangent ⟨y, hy⟩) =
        (Ideal.Quotient.mk I r) • I.toCotangent ⟨y, hy⟩ := rfl
    conv_lhs => rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    rw [map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hy, zero_mul, add_zero,
      ihy hy, hsmul, map_smul, hmk_smul, map_smul, smul_eq_mul]

end OMA.P_mo_440616

theorem OMA.solution : type_of% @OMA.S_mo_440616.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ n I
    exact OMA.P_mo_440616.jacobian_criterion n I
  · intro k _ n f hnzd
    exact OMA.P_mo_440616.principal_ideal_criterion n f hnzd
  · exact OMA.P_mo_440616.loc_not_surjective
  · intro k _ n S
    exact OMA.P_mo_440616.coordinate_ideal_surjective n S
