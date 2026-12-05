import OMAStatements.S_mo_271524

/- Crux: For every number field K and every number field E with an algebra structure
   over K and an IsAbelianGalois K E instance, every intermediate field L of E/K,
   and every height-one prime p of the ring of integers of K, if p is unramified
   in the ring of integers of L, then restricting frobenius E p to L gives
   frobenius L p. -/

open OMA.S_mo_271524 NumberField
open scoped NumberField nonZeroDivisors IsMulCommutative

private theorem frobenius_at {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
    (p : FinitePrime K) (Q : Ideal.primesOver p.asIdeal (𝓞 E)) :
    IsArithFrobAt (𝓞 K) (galRestrict (𝓞 K) K E (𝓞 E) (frobenius E p)) Q.val := by
  let Q₀ : Ideal.primesOver p.asIdeal (𝓞 E) := Classical.choice inferInstance
  let : Q₀.val.IsPrime := Q₀.property.1
  let : Q.val.IsPrime := Q.property.1
  have finiteResidue (P : Ideal.primesOver p.asIdeal (𝓞 E)) :
      Finite ((𝓞 E) ⧸ P.val) := by
    let : P.val.LiesOver p.asIdeal := P.property.2
    exact (Ideal.absNorm_ne_zero_iff P.val).mp
      (fun h => Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P.val
        (Ideal.absNorm_eq_zero_iff.mp h))
  let := finiteResidue Q₀
  let := finiteResidue Q
  let G := (𝓞 E) ≃ₐ[𝓞 K] (𝓞 E)
  let e := galRestrict (𝓞 K) K E (𝓞 E)
  let : Finite G := Finite.of_equiv _ e.toEquiv
  let := Algebra.isInvariant_of_isGalois' (𝓞 K) K E (𝓞 E)
  have same : arithFrobAt (𝓞 K) G Q₀.val = arithFrobAt (𝓞 K) G Q.val := by
    apply e.symm.injective
    apply isConj_iff_eq.mp
    apply e.symm.toMonoidHom.map_isConj
    exact isConj_arithFrobAt (𝓞 K) G Q₀.val Q.val
      (Q₀.property.2.over.symm.trans Q.property.2.over)
  change IsArithFrobAt (𝓞 K) (e (e.symm (arithFrobAt (𝓞 K) G Q₀.val))) Q.val
  rw [e.apply_symm_apply, same]
  exact IsArithFrobAt.arithFrobAt (𝓞 K) G Q.val

private theorem frobenius_restrict {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
    (L : IntermediateField K E) (p : FinitePrime K)
    (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) :
    AlgEquiv.restrictNormalHom L (frobenius E p) = frobenius L p := by
  let Q : Ideal.primesOver p.asIdeal (𝓞 E) := Classical.choice inferInstance
  let : Q.val.IsPrime := Q.property.1
  let P := Q.val.under (𝓞 L)
  let : P.IsPrime := Ideal.IsPrime.under (𝓞 L) Q.val
  have hPQ : P.under (𝓞 K) = Q.val.under (𝓞 K) := Ideal.under_under Q.val
  have hPover : P.LiesOver p.asIdeal := ⟨Q.property.2.over.trans hPQ.symm⟩
  let σ := frobenius E p
  let τ := AlgEquiv.restrictNormalHom L σ
  let σO := galRestrict (𝓞 K) K E (𝓞 E) σ
  let τO := galRestrict (𝓞 K) K L (𝓞 L) τ
  have commute (x : 𝓞 L) :
      algebraMap (𝓞 L) (𝓞 E) (τO x) = σO (algebraMap (𝓞 L) (𝓞 E) x) := by
    apply RingOfIntegers.coe_injective
    have tower (y : 𝓞 L) :
        algebraMap (𝓞 E) E (algebraMap (𝓞 L) (𝓞 E) y) =
          algebraMap L E (algebraMap (𝓞 L) L y) := rfl
    rw [tower]
    unfold τO σO
    rw [algebraMap_galRestrict_apply, algebraMap_galRestrict_apply, tower]
    exact AlgEquiv.restrictNormal_commutes σ L _
  have hτ : IsArithFrobAt (𝓞 K) τO P := by
    intro x
    change algebraMap (𝓞 L) (𝓞 E)
      (τO x - x ^ Nat.card ((𝓞 K) ⧸ P.under (𝓞 K))) ∈ Q.val
    rw [map_sub, map_pow, commute, hPQ]
    exact frobenius_at p Q (algebraMap (𝓞 L) (𝓞 E) x)
  let : Algebra.IsUnramifiedAt (𝓞 K) P := hp P inferInstance hPover
  have hf := frobenius_at p (⟨P, inferInstance, hPover⟩ : Ideal.primesOver p.asIdeal (𝓞 L))
  have heq := hτ.eq_of_isUnramifiedAt hf P.primeCompl_le_nonZeroDivisors
  apply (galRestrict (𝓞 K) K L (𝓞 L)).injective
  apply AlgEquiv.ext
  intro x
  exact DFunLike.congr_fun heq x

private theorem artinMap_single {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
    (m : Modulus K) (p : PrimeTo m) (n : ℤ) :
    artinMap E m (Multiplicative.ofAdd (Finsupp.single p n)) = frobenius E p.val ^ n := by
  change Additive.toMul (Finsupp.liftAddHom (fun q : PrimeTo m =>
    MonoidHom.toAdditiveRight (zpowersHom Gal(E/K) (frobenius E q.val)))
    (Finsupp.single p n)) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_271524.main := by
  intro K _ _ m E _ _ _ _ L _ hL
  have h : (AlgEquiv.restrictNormalHom L).comp (artinMap E m) = artinMap L m := by
    apply Finsupp.mulHom_ext
    intro p n
    rw [MonoidHom.comp_apply, artinMap_single, artinMap_single, map_zpow,
      frobenius_restrict L p.val (hL.1 p.val p.property)]
  intro x hx
  change artinMap E m x = 1 at hx
  change artinMap L m x = 1
  rw [← h, MonoidHom.comp_apply, hx, map_one]
