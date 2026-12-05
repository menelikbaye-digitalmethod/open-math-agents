import OMAStatements.S_mo_120585
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime

open scoped NumberField RestrictedProduct WithZero

namespace OMA.Mo120585

open IsDedekindDomain NumberField

/-! ## Part 1: Splitting for K = ℚ -/

private noncomputable def signRatUnit : ℝˣ →* ℚˣ where
  toFun r := if 0 < (r : ℝ) then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have ha : (a : ℝ) ≠ 0 := a.ne_zero
    have hb : (b : ℝ) ≠ 0 := b.ne_zero
    rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
    · have hab : 0 < (a * b : ℝ) := mul_pos_of_neg_of_neg ha hb
      simp [ha.not_gt, hb.not_gt, hab]
    · have hab : (a * b : ℝ) < 0 := mul_neg_of_neg_of_pos ha hb
      simp [ha.not_gt, hb, hab.not_gt]
    · have hab : (a * b : ℝ) < 0 := mul_neg_of_pos_of_neg ha hb
      simp [ha, hb.not_gt, hab.not_gt]
    · have hab : 0 < (a * b : ℝ) := mul_pos ha hb
      simp [ha, hb, hab]

private noncomputable def infSplitRat : (InfiniteAdeleRing ℚ)ˣ →* ℚˣ :=
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
  let eval : (InfiniteAdeleRing ℚ)ˣ →* ℝˣ :=
    (Units.map e.toMonoidHom).comp
      ((Pi.evalMonoidHom (fun v : InfinitePlace ℚ => v.Completionˣ) Rat.infinitePlace).comp
        MulEquiv.piUnits.toMonoidHom)
  signRatUnit.comp eval

private lemma infSplitRat_algebraMap (q : ℚˣ) :
    infSplitRat (Units.map (algebraMap ℚ (InfiniteAdeleRing ℚ)).toMonoidHom q) =
      if 0 < (q : ℚ) then 1 else -1 := by
  have h1 : (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
      (algebraMap ℚ (InfiniteAdeleRing ℚ) (q : ℚ) Rat.infinitePlace) = (q : ℝ) := by
    have hcomp :
        ((InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).toRingHom.comp
          (algebraMap ℚ Rat.infinitePlace.Completion)) = Rat.castHom ℝ :=
      RingHom.ext_rat _ _
    have := RingHom.congr_fun hcomp (q : ℚ)
    simp only [RingHom.coe_comp, Function.comp_apply, Rat.coe_castHom] at this
    exact this
  change (if 0 < ((InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
      ((algebraMap ℚ (InfiniteAdeleRing ℚ)) (q : ℚ) Rat.infinitePlace)) then (1 : ℚˣ) else -1) =
    if 0 < (q : ℚ) then 1 else -1
  rw [h1]
  simp [Rat.cast_pos]

private noncomputable def finPrimeRat (v : HeightOneSpectrum (𝓞 ℚ)) : ℚˣ :=
  Units.mk0 (Rat.HeightOneSpectrum.natGenerator v : ℚ)
    (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.prime_natGenerator v).ne_zero)

private noncomputable def finPlaceHom (v : HeightOneSpectrum (𝓞 ℚ)) :
    (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ →* ℚˣ where
  toFun u := (finPrimeRat v) ^ (-WithZero.log (Valued.v (u.1 v)))
  map_one' := by
    have h1 : ((1 : FiniteAdeleRing (𝓞 ℚ) ℚ) v) = 1 := rfl
    simp [h1]
  map_mul' a b := by
    have ha0 : a.1 v ≠ 0 := (FiniteAdeleRing.isUnit_iff.mp a.isUnit).1 v
    have hb0 : b.1 v ≠ 0 := (FiniteAdeleRing.isUnit_iff.mp b.isUnit).1 v
    have ha : Valued.v (a.1 v) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
    have hb : Valued.v (b.1 v) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb0
    change (finPrimeRat v) ^ (-WithZero.log (Valued.v (a.1 v * b.1 v))) =
      (finPrimeRat v) ^ (-WithZero.log (Valued.v (a.1 v))) *
        (finPrimeRat v) ^ (-WithZero.log (Valued.v (b.1 v)))
    rw [map_mul, WithZero.log_mul ha hb, neg_add, zpow_add]

private lemma finPlaceHom_finite_support (u : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    (Function.mulSupport (fun v => finPlaceHom v u)).Finite := by
  have hf := FiniteAdeleRing.unitsEquiv_finite_valued_eq_one u
  refine hf.subset ?_
  intro v hv
  simp only [Function.mem_mulSupport, ne_eq, finPlaceHom, MonoidHom.coe_mk, OneHom.coe_mk] at hv
  intro hval
  apply hv
  have hval' : Valued.v (u.1 v) = 1 := hval
  simp [hval']

private noncomputable def finSplitRat : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ →* ℚˣ where
  toFun u := ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ), finPlaceHom v u
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul]
    exact finprod_mul_distrib (finPlaceHom_finite_support a) (finPlaceHom_finite_support b)

open Classical in
private lemma intValuation_natGenerator_eq (v w : HeightOneSpectrum (𝓞 ℚ)) :
    v.intValuation (Rat.HeightOneSpectrum.natGenerator w : 𝓞 ℚ) =
      if v = w then WithZero.exp (-1 : ℤ) else 1 := by
  have hp_w := Rat.HeightOneSpectrum.prime_natGenerator w
  by_cases hvw : v = w
  · subst hvw
    rw [if_pos rfl]
    let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    have hspan : v.asIdeal = Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : 𝓞 ℚ)} := by
      have h1 : v.asIdeal.map e = Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)} :=
        (Rat.HeightOneSpectrum.span_natGenerator v).symm
      have h2 := congrArg (Ideal.map e.symm) h1
      rw [Ideal.map_symm, Ideal.comap_map_of_bijective _ e.bijective, Ideal.map_span] at h2
      simpa using h2
    exact v.intValuation_singleton (Nat.cast_ne_zero.mpr hp_w.ne_zero) hspan
  · rw [if_neg hvw, v.intValuation_eq_one_iff]
    intro hmem
    have hdiv : Rat.HeightOneSpectrum.natGenerator v ∣ Rat.HeightOneSpectrum.natGenerator w := by
      rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff,
        ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
        Ideal.apply_mem_of_equiv_iff]
      exact hmem
    have hp_v := Rat.HeightOneSpectrum.prime_natGenerator v
    have heq_nat : Rat.HeightOneSpectrum.natGenerator v = Rat.HeightOneSpectrum.natGenerator w :=
      (hp_w.eq_one_or_self_of_dvd _ hdiv).resolve_left hp_v.ne_one
    apply hvw
    exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext heq_nat)

open Classical in
private lemma valuation_natCast_eq (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hn : n ≠ 0) :
    -WithZero.log (v.valuation ℚ (n : ℚ)) =
      (n.factorization (Rat.HeightOneSpectrum.natGenerator v) : ℤ) := by
  have hn_prod := Nat.prod_factorization_pow_eq_self hn
  have hcast : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p) := by
    conv_lhs => rw [← hn_prod]
    push_cast
    rfl
  have hv_p : ∀ p ∈ n.primeFactors,
      v.valuation ℚ (p : ℚ) =
        if p = Rat.HeightOneSpectrum.natGenerator v then WithZero.exp (-1 : ℤ) else 1 := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    let w : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hprime⟩
    have hw_gen : Rat.HeightOneSpectrum.natGenerator w = p :=
      congrArg (fun x : Nat.Primes => (x : ℕ))
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hprime⟩)
    have h1 := intValuation_natGenerator_eq v w
    rw [hw_gen] at h1
    have hvw_iff : v = w ↔ p = Rat.HeightOneSpectrum.natGenerator v := by
      constructor
      · intro h; subst h; exact hw_gen.symm
      · intro h
        apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
        exact Subtype.ext (h.symm.trans hw_gen.symm)
    have h2 : (if v = w then WithZero.exp (-1 : ℤ) else 1) =
        if p = Rat.HeightOneSpectrum.natGenerator v then WithZero.exp (-1 : ℤ) else 1 := by
      split_ifs with h_a h_b h_b
      · rfl
      · exact False.elim (h_b (hvw_iff.mp h_a))
      · exact False.elim (h_a (hvw_iff.mpr h_b))
      · rfl
    rw [h2] at h1
    have halg : (p : ℚ) = algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ) := by simp
    rw [halg, v.valuation_of_algebraMap]
    exact h1
  rw [hcast, map_prod]
  have hlog :
      WithZero.log (∏ p ∈ n.primeFactors, v.valuation ℚ ((p : ℚ) ^ (n.factorization p))) =
        ∑ p ∈ n.primeFactors,
          (n.factorization p : ℤ) * WithZero.log (v.valuation ℚ (p : ℚ)) := by
    suffices h : ∀ s : Finset ℕ, (∀ p ∈ s, p ≠ 0) →
        WithZero.log (∏ p ∈ s, v.valuation ℚ ((p : ℚ) ^ (n.factorization p))) =
          ∑ p ∈ s, (n.factorization p : ℤ) * WithZero.log (v.valuation ℚ (p : ℚ)) by
      exact h n.primeFactors fun p hp => (Nat.pos_of_mem_primeFactors hp).ne'
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | @insert p t hp_not ih =>
      rw [Finset.prod_insert hp_not, Finset.sum_insert hp_not]
      have hne1 : v.valuation ℚ ((p : ℚ) ^ (n.factorization p)) ≠ 0 := by
        rw [Valuation.ne_zero_iff]
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hs p (Finset.mem_insert_self p t)))
      have hne2 : ∏ x ∈ t, v.valuation ℚ ((x : ℚ) ^ (n.factorization x)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro x hx
        rw [Valuation.ne_zero_iff]
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hs x (Finset.mem_insert_of_mem hx)))
      rw [WithZero.log_mul hne1 hne2, ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)),
        map_pow, WithZero.log_pow, nsmul_eq_mul]
  rw [hlog, ← Finset.sum_neg_distrib]
  have hterm : ∀ p ∈ n.primeFactors,
      -((n.factorization p : ℤ) * WithZero.log (v.valuation ℚ (p : ℚ))) =
        if p = Rat.HeightOneSpectrum.natGenerator v then (n.factorization p : ℤ) else 0 := by
    intro p hp
    rw [hv_p p hp]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · have hzero : n.factorization (Rat.HeightOneSpectrum.natGenerator v) = 0 := by
      by_contra hnz
      apply hmem
      exact Nat.mem_primeFactors.mpr
        ⟨Rat.HeightOneSpectrum.prime_natGenerator v, Nat.dvd_of_factorization_pos hnz, hn⟩
    simp [hzero]

private noncomputable def primeFinset (n : ℕ) : Finset Nat.Primes :=
  let f : {x : ℕ // x ∈ n.primeFactors} ↪ Nat.Primes :=
    ⟨fun x => ⟨x.1, Nat.prime_of_mem_primeFactors x.2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : Nat.Primes => (z : ℕ)) h)⟩
  n.primeFactors.attach.map f

private lemma mem_primeFinset_iff {n : ℕ} (hn : n ≠ 0) (p : Nat.Primes)
    (hnz : n.factorization p.1 ≠ 0) : p ∈ primeFinset n := by
  dsimp only [primeFinset]
  rw [Finset.mem_map]
  refine ⟨⟨p.1, Nat.mem_primeFactors.mpr ⟨p.2, Nat.dvd_of_factorization_pos hnz, hn⟩⟩,
    Finset.mem_attach _ _, rfl⟩

private lemma finprod_natCast_primes (n : ℕ) (hn : n ≠ 0) :
    ∏ᶠ p : Nat.Primes, (p.1 : ℚ) ^ (n.factorization p.1 : ℤ) = (n : ℚ) := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := primeFinset n)]
  · have hbij : ∏ p ∈ primeFinset n, (p.1 : ℚ) ^ (n.factorization p.1 : ℤ) =
        ∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p : ℤ) := by
      refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        dsimp only [primeFinset] at hp
        rw [Finset.mem_map] at hp
        obtain ⟨x, _, rfl⟩ := hp
        exact x.2
      · intro a _ b _ h
        exact Subtype.ext h
      · intro p hp
        refine ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, ?_, rfl⟩
        exact Finset.mem_map.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
      · intro _ _
        rfl
    rw [hbij]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    push_cast
    rfl
  · intro p hp
    rw [Function.mem_mulSupport] at hp
    have hnz : n.factorization p.1 ≠ 0 := fun hz => hp (by simp [hz])
    exact Finset.mem_coe.mpr (mem_primeFinset_iff hn p hnz)

private lemma finSplitRat_algebraMap (q : ℚˣ) :
    finSplitRat (Units.map (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom q) =
      if 0 < (q : ℚ) then q else -q := by
  have hnum0 : (q : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr q.ne_zero)
  have hden0 : (q : ℚ).den ≠ 0 := (q : ℚ).den_nz
  have hval_v (v : HeightOneSpectrum (𝓞 ℚ)) :
      -WithZero.log (Valued.v ((Units.map (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom q).1 v)) =
        ((q : ℚ).num.natAbs.factorization (Rat.HeightOneSpectrum.natGenerator v) : ℤ) -
          ((q : ℚ).den.factorization (Rat.HeightOneSpectrum.natGenerator v) : ℤ) := by
    have halg : ((Units.map (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom q).1 v) =
        algebraMap ℚ (v.adicCompletion ℚ) (q : ℚ) := by
      change (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (q : ℚ)) v =
        algebraMap ℚ (v.adicCompletion ℚ) (q : ℚ)
      rw [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.algebraMap_adicCompletion]
      rfl
    rw [halg, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hq_eq : (q : ℚ) = (if 0 ≤ (q : ℚ).num then (1 : ℚ) else -1) *
        ((q : ℚ).num.natAbs : ℚ) / ((q : ℚ).den : ℚ) := by
      have hnum_cast : ((q : ℚ).num : ℚ) =
          (if 0 ≤ (q : ℚ).num then (1 : ℚ) else -1) * ((q : ℚ).num.natAbs : ℚ) := by
        split_ifs with h
        · rw [one_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg h]
        · push Not at h
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h.le, Int.cast_neg, neg_one_mul,
            neg_neg]
      conv_lhs => rw [← Rat.num_div_den (q : ℚ), hnum_cast]
    have hq_abs_val : v.valuation ℚ (q : ℚ) =
        v.valuation ℚ ((q : ℚ).num.natAbs : ℚ) / v.valuation ℚ ((q : ℚ).den : ℚ) := by
      conv_lhs => rw [hq_eq]
      rw [map_div₀, map_mul]
      have hsgn : v.valuation ℚ (if 0 ≤ (q : ℚ).num then (1 : ℚ) else -1) = 1 := by
        split_ifs <;> simp
      rw [hsgn, one_mul]
    have hv1 : v.valuation ℚ ((q : ℚ).num.natAbs : ℚ) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hnum0)
    have hv2 : v.valuation ℚ ((q : ℚ).den : ℚ) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hden0)
    rw [hq_abs_val, WithZero.log_div hv1 hv2, neg_sub,
      ← valuation_natCast_eq v _ hnum0, ← valuation_natCast_eq v _ hden0]
    ring
  have hprod_fin :
      finSplitRat (Units.map (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom q) =
      Units.mk0 (((q : ℚ).num.natAbs : ℚ) / ((q : ℚ).den : ℚ))
        (div_ne_zero (Nat.cast_ne_zero.mpr hnum0) (Nat.cast_ne_zero.mpr hden0)) := by
    ext
    change ((Units.coeHom ℚ) (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        finPlaceHom v (Units.map (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom q))) =
      ((q : ℚ).num.natAbs : ℚ) / ((q : ℚ).den : ℚ)
    rw [map_finprod (Units.coeHom ℚ) (finPlaceHom_finite_support _)]
    have hfun : (fun v : HeightOneSpectrum (𝓞 ℚ) =>
        (Units.coeHom ℚ) (finPlaceHom v
          (Units.map (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom q))) =
        fun v => (Rat.HeightOneSpectrum.natGenerator v : ℚ) ^
          (((q : ℚ).num.natAbs.factorization (Rat.HeightOneSpectrum.natGenerator v) : ℤ) -
            ((q : ℚ).den.factorization (Rat.HeightOneSpectrum.natGenerator v) : ℤ)) := by
      ext v
      simp only [Units.coeHom_apply, finPlaceHom, MonoidHom.coe_mk, OneHom.coe_mk, hval_v,
        Units.val_zpow_eq_zpow_val, finPrimeRat, Units.val_mk0]
    rw [hfun]
    let e := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
    rw [← finprod_comp_equiv e.symm]
    have hcomp : (fun p : Nat.Primes =>
        (Rat.HeightOneSpectrum.natGenerator (e.symm p) : ℚ) ^
          (((q : ℚ).num.natAbs.factorization (Rat.HeightOneSpectrum.natGenerator (e.symm p)) : ℤ) -
            ((q : ℚ).den.factorization (Rat.HeightOneSpectrum.natGenerator (e.symm p)) : ℤ))) =
        fun p : Nat.Primes =>
          (p.1 : ℚ) ^ ((q : ℚ).num.natAbs.factorization p.1 : ℤ) *
            ((p.1 : ℚ) ^ ((q : ℚ).den.factorization p.1 : ℤ))⁻¹ := by
      ext p
      have hp : Rat.HeightOneSpectrum.natGenerator (e.symm p) = p.1 :=
        congrArg Subtype.val (e.apply_symm_apply p)
      rw [hp, zpow_sub₀ (Nat.cast_ne_zero.mpr p.2.ne_zero), div_eq_mul_inv]
    rw [hcomp]
    have hs1 : (Function.mulSupport (fun p : Nat.Primes =>
        (p.1 : ℚ) ^ ((q : ℚ).num.natAbs.factorization p.1 : ℤ))).Finite := by
      refine (primeFinset (q : ℚ).num.natAbs).finite_toSet.subset ?_
      intro p hp
      rw [Function.mem_mulSupport] at hp
      have hnz : (q : ℚ).num.natAbs.factorization p.1 ≠ 0 := fun hz => hp (by simp [hz])
      exact Finset.mem_coe.mpr (mem_primeFinset_iff hnum0 p hnz)
    have hs2 : (Function.mulSupport (fun p : Nat.Primes =>
        ((p.1 : ℚ) ^ ((q : ℚ).den.factorization p.1 : ℤ))⁻¹)).Finite := by
      refine (primeFinset (q : ℚ).den).finite_toSet.subset ?_
      intro p hp
      rw [Function.mem_mulSupport] at hp
      have hnz : (q : ℚ).den.factorization p.1 ≠ 0 := fun hz => hp (by simp [hz])
      exact Finset.mem_coe.mpr (mem_primeFinset_iff hden0 p hnz)
    have hinv_prod :
        ∏ᶠ p : Nat.Primes, ((p.1 : ℚ) ^ ((q : ℚ).den.factorization p.1 : ℤ))⁻¹ =
          (∏ᶠ p : Nat.Primes, (p.1 : ℚ) ^ ((q : ℚ).den.factorization p.1 : ℤ))⁻¹ := by
      rw [finprod_eq_prod_of_mulSupport_subset (s := primeFinset (q : ℚ).den)]
      · rw [finprod_eq_prod_of_mulSupport_subset (s := primeFinset (q : ℚ).den)]
        · rw [Finset.prod_inv_distrib]
        · intro p hp
          rw [Function.mem_mulSupport] at hp
          have hnz : (q : ℚ).den.factorization p.1 ≠ 0 := fun hz => hp (by simp [hz])
          exact Finset.mem_coe.mpr (mem_primeFinset_iff hden0 p hnz)
      · intro p hp
        rw [Function.mem_mulSupport] at hp
        have hnz : (q : ℚ).den.factorization p.1 ≠ 0 := fun hz => hp (by simp [hz])
        exact Finset.mem_coe.mpr (mem_primeFinset_iff hden0 p hnz)
    rw [finprod_mul_distrib hs1 hs2, hinv_prod, finprod_natCast_primes _ hnum0,
      finprod_natCast_primes _ hden0, div_eq_mul_inv]
  rw [hprod_fin]
  ext
  simp only [Units.val_mk0]
  split_ifs with hq
  · have hnum_pos : 0 ≤ (q : ℚ).num := by
      by_contra hneg
      push Not at hneg
      have : (q : ℚ) < 0 := by
        rw [← Rat.num_div_den (q : ℚ)]
        exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hneg) (Nat.cast_pos.mpr (q : ℚ).den_pos)
      linarith
    conv_rhs => rw [← Rat.num_div_den (q : ℚ)]
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos]
  · push Not at hq
    have hq_neg : (q : ℚ) < 0 := lt_of_le_of_ne hq q.ne_zero
    have hnum_neg : (q : ℚ).num ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have : 0 < (q : ℚ) := by
        rw [← Rat.num_div_den (q : ℚ)]
        exact div_pos (Int.cast_pos.mpr hpos) (Nat.cast_pos.mpr (q : ℚ).den_pos)
      linarith
    rw [Units.val_neg]
    conv_rhs => rw [← Rat.num_div_den (q : ℚ)]
    rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hnum_neg, Int.cast_neg]
    ring

private lemma adeleSplits_rat : OMA.S_mo_120585.AdeleSplits ℚ := by
  let fstRing : AdeleRing (𝓞 ℚ) ℚ →+* InfiniteAdeleRing ℚ :=
    RingHom.fst (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)
  let sndRing : AdeleRing (𝓞 ℚ) ℚ →+* FiniteAdeleRing (𝓞 ℚ) ℚ :=
    RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)
  let s : (AdeleRing (𝓞 ℚ) ℚ)ˣ →* ℚˣ :=
    (infSplitRat.comp (Units.map fstRing.toMonoidHom)) *
      (finSplitRat.comp (Units.map sndRing.toMonoidHom))
  refine ⟨s, ?_⟩
  ext q
  simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, s,
    MonoidHom.mul_apply]
  have h1 : Units.map fstRing.toMonoidHom (Units.map (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ)).toMonoidHom q) =
      Units.map (algebraMap ℚ (InfiniteAdeleRing ℚ)).toMonoidHom q := by
    ext; rfl
  have h2 : Units.map sndRing.toMonoidHom (Units.map (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ)).toMonoidHom q) =
      Units.map (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom q := by
    ext; rfl
  rw [h1, h2, infSplitRat_algebraMap, finSplitRat_algebraMap]
  split_ifs <;> simp

/-! ## Part 2: Necessary conditions for arbitrary number fields K -/

private lemma torsion_of_forall_pow {K : Type} [Field K] [NumberField K]
    (p : ℕ) (hp : 2 ≤ p) (y : Kˣ) (hy : ∀ k : ℕ, ∃ z : Kˣ, z ^ (p ^ k) = y) :
    ∃ y₀ ∈ NumberField.Units.torsion K,
      Units.map (algebraMap (𝓞 K) K).toMonoidHom y₀ = y := by
  have hv_one : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (y : K) = 1 := by
    intro v
    have hy_ne : v.valuation K (y : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr y.ne_zero
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hy_ne
    have hdvd : ∀ k : ℕ, (p ^ k : ℤ) ∣ Multiplicative.toAdd m := by
      intro k
      obtain ⟨z, hz⟩ := hy k
      have hz_ne : v.valuation K (z : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr z.ne_zero
      obtain ⟨mz, hmz⟩ := WithZero.ne_zero_iff_exists.mp hz_ne
      have hpow : (v.valuation K (z : K)) ^ (p ^ k) = v.valuation K (y : K) := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hz]
      rw [← hmz, ← hm, ← WithZero.coe_pow] at hpow
      have hpow' : (mz ^ (p ^ k) : Multiplicative ℤ) = m := WithZero.coe_inj.mp hpow
      refine ⟨Multiplicative.toAdd mz, ?_⟩
      have := congrArg Multiplicative.toAdd hpow'
      simpa [mul_comm] using this.symm
    have hm0 : Multiplicative.toAdd m = 0 := by
      let k := (Multiplicative.toAdd m).natAbs + 1
      have hk := hdvd k
      have hk_nat : p ^ k ∣ (Multiplicative.toAdd m).natAbs := by
        rw [← Int.natCast_dvd]
        exact hk
      by_contra hnz
      have hpos : 0 < (Multiplicative.toAdd m).natAbs := Int.natAbs_pos.mpr hnz
      have hle := Nat.le_of_dvd hpos hk_nat
      have hlt1 : (Multiplicative.toAdd m).natAbs < 2 ^ k := by
        have := Nat.lt_pow_self (a := 2) (n := k) (by omega)
        omega
      have hlt2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp k
      omega
    have hm1 : m = 1 := by
      apply Multiplicative.toAdd.injective
      simp [hm0]
    rw [← hm, hm1, WithZero.coe_one]
  have hy_mem : (y : K) ∈ (algebraMap (𝓞 K) K).range :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one K (y : K) fun v => (hv_one v).le
  have hy_inv_mem : ((y⁻¹ : Kˣ) : K) ∈ (algebraMap (𝓞 K) K).range :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one K ((y⁻¹ : Kˣ) : K) fun v => by
      have : ((y⁻¹ : Kˣ) : K) = (y : K)⁻¹ := Units.val_inv_eq_inv_val y
      rw [this, map_inv₀, hv_one v, inv_one]
  obtain ⟨a, ha⟩ := hy_mem
  obtain ⟨b, hb⟩ := hy_inv_mem
  let y₀ : (𝓞 K)ˣ :=
    { val := a
      inv := b
      val_inv := RingOfIntegers.coe_injective (by simp [ha, hb])
      inv_val := RingOfIntegers.coe_injective (by simp [ha, hb]) }
  have hy₀_eq : Units.map (algebraMap (𝓞 K) K).toMonoidHom y₀ = y := by
    ext; exact ha
  refine ⟨y₀, ?_, hy₀_eq⟩
  have hzk : ∀ k : ℕ, ∃ z₀ : (𝓞 K)ˣ, z₀ ^ (p ^ k) = y₀ := by
    intro k
    obtain ⟨z, hz⟩ := hy k
    have hvz : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (z : K) = 1 := by
      intro v
      have hz_ne : v.valuation K (z : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr z.ne_zero
      obtain ⟨mz, hmz⟩ := WithZero.ne_zero_iff_exists.mp hz_ne
      have hpow : (v.valuation K (z : K)) ^ (p ^ k) = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hz, hv_one v]
      rw [← hmz, ← WithZero.coe_pow] at hpow
      have hpow' : (mz ^ (p ^ k) : Multiplicative ℤ) = 1 := WithZero.coe_inj.mp hpow
      have hmz0 : (p ^ k : ℤ) * Multiplicative.toAdd mz = 0 := by
        have := congrArg Multiplicative.toAdd hpow'
        simpa using this
      have hpk_ne : (p ^ k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero _ (by omega))
      have hmz_zero := (mul_eq_zero.mp hmz0).resolve_left hpk_ne
      have hmz1 : mz = 1 := Multiplicative.toAdd.injective (by simp [hmz_zero])
      rw [← hmz, hmz1, WithZero.coe_one]
    obtain ⟨az, haz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (z : K) fun v => (hvz v).le
    obtain ⟨bz, hbz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((z⁻¹ : Kˣ) : K) fun v => by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hvz v, inv_one]
    let z₀ : (𝓞 K)ˣ :=
      { val := az
        inv := bz
        val_inv := RingOfIntegers.coe_injective (by simp [haz, hbz])
        inv_val := RingOfIntegers.coe_injective (by simp [haz, hbz]) }
    refine ⟨z₀, Units.map_injective RingOfIntegers.coe_injective ?_⟩
    rw [map_pow, hy₀_eq]
    ext
    change (algebraMap (𝓞 K) K az) ^ (p ^ k) = (y : K)
    rw [haz, ← Units.val_pow_eq_pow_val, hz]
  choose z_seq hz_seq using hzk
  let B : ℝ := 1 + ∑ φ : K →+* ℂ, ‖φ (y₀ : K)‖
  have hB : ∀ k (φ : K →+* ℂ), ‖φ (z_seq k : K)‖ ≤ B := by
    intro k φ
    have hpow_norm : ‖φ (z_seq k : K)‖ ^ (p ^ k) = ‖φ (y₀ : K)‖ := by
      rw [← norm_pow, ← map_pow, ← NumberField.Units.coe_pow, hz_seq k]
    have hnorm_le_B : ‖φ (y₀ : K)‖ ≤ B := by
      have hsum : ‖φ (y₀ : K)‖ ≤ ∑ ψ : K →+* ℂ, ‖ψ (y₀ : K)‖ :=
        Finset.single_le_sum (f := fun ψ : K →+* ℂ => ‖ψ (y₀ : K)‖)
          (fun ψ _ => norm_nonneg _) (Finset.mem_univ φ)
      linarith
    have hB_ge_1 : 1 ≤ B := by
      have : 0 ≤ ∑ ψ : K →+* ℂ, ‖ψ (y₀ : K)‖ := Finset.sum_nonneg fun ψ _ => norm_nonneg _
      linarith
    have hle : ‖φ (z_seq k : K)‖ ^ (p ^ k) ≤ B ^ (p ^ k) :=
      hpow_norm ▸ hnorm_le_B.trans (le_self_pow₀ hB_ge_1 (pow_ne_zero k (by omega)))
    exact le_of_pow_le_pow_left₀ (pow_ne_zero k (by omega)) (by positivity) hle
  have hfin : (Set.range (fun k : ℕ => (z_seq k : K))).Finite := by
    refine (NumberField.Embeddings.finite_of_norm_le K ℂ B).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨(z_seq k).val.isIntegral_coe, hB k⟩
  obtain ⟨k₁, k₂, hlt, heq⟩ :=
    hfin.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (z_seq k : K)) Set.mem_range_self
  have hz_eq : z_seq k₁ = z_seq k₂ := NumberField.Units.coe_injective K heq
  have hpow_eq : z_seq k₂ ^ (p ^ k₂) = z_seq k₂ ^ (p ^ k₁) := by
    rw [hz_seq k₂, ← hz_seq k₁, hz_eq]
  have hdiff_pos : 0 < p ^ k₂ - p ^ k₁ :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) hlt)
  have hfin_ord : z_seq k₂ ^ (p ^ k₂ - p ^ k₁) = 1 := by
    apply mul_right_cancel (b := z_seq k₂ ^ (p ^ k₁))
    rw [← pow_add, Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) hlt.le), one_mul, hpow_eq]
  have hz_tors : z_seq k₂ ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨p ^ k₂ - p ^ k₁, hdiff_pos, hfin_ord⟩
  rw [← hz_seq k₂]
  exact Subgroup.pow_mem _ hz_tors _

private lemma inf_adele_sq_divisible {K : Type} [Field K] [NumberField K]
    (u : (InfiniteAdeleRing K)ˣ) (k : ℕ) :
    ∃ z : (InfiniteAdeleRing K)ˣ, z ^ (2 ^ k) = u ^ 2 := by
  let p := 2 ^ k
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by omega))
  let u_pi := MulEquiv.piUnits u
  have hcomp : ∀ v : InfinitePlace K, ∃ z_v : (v.Completion)ˣ, z_v ^ p = (u_pi v) ^ 2 := by
    intro v
    by_cases hv : InfinitePlace.IsReal v
    · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
      let r : ℝ := e (u_pi v).1
      have hr0 : r ≠ 0 := by
        intro hr
        apply (u_pi v).ne_zero
        exact e.injective (by simp [r, hr])
      have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
      let w : ℝ := Real.rpow (r ^ 2) (1 / (p : ℝ))
      have hw0 : w ≠ 0 := (Real.rpow_pos_of_pos hr2 _).ne'
      have hwp : w ^ p = r ^ 2 := by
        dsimp [w]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr2.le, one_div_mul_cancel hp, Real.rpow_one]
      let z_v : (v.Completion)ˣ := Units.map e.symm.toMonoidHom (Units.mk0 w hw0)
      refine ⟨z_v, Units.ext ?_⟩
      simp only [Units.val_pow_eq_pow_val, z_v, Units.coe_map, MonoidHom.coe_coe,
        RingHom.toMonoidHom_eq_coe, Units.val_mk0, ← map_pow, hwp, r]
      exact e.symm_apply_apply ((u_pi v).1 ^ 2)
    · have hvc : InfinitePlace.IsComplex v := InfinitePlace.not_isReal_iff_isComplex.1 hv
      let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc
      let z : ℂ := e (u_pi v).1 ^ 2
      have hz0 : z ≠ 0 := by
        apply pow_ne_zero
        intro hz
        apply (u_pi v).ne_zero
        exact e.injective (by simp [hz])
      let w : ℂ := Complex.exp (Complex.log z / (p : ℂ))
      have hw0 : w ≠ 0 := Complex.exp_ne_zero _
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by omega))
      have hwp : w ^ p = z := by
        dsimp [w]
        rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hpC, Complex.exp_log hz0]
      let z_v : (v.Completion)ˣ := Units.map e.symm.toMonoidHom (Units.mk0 w hw0)
      refine ⟨z_v, Units.ext ?_⟩
      simp only [Units.val_pow_eq_pow_val, z_v, Units.coe_map, MonoidHom.coe_coe,
        RingHom.toMonoidHom_eq_coe, Units.val_mk0, ← map_pow, hwp, z]
      exact e.symm_apply_apply ((u_pi v).1 ^ 2)
  choose z_v hz_v using hcomp
  let z : (InfiniteAdeleRing K)ˣ :=
    Units.mk (fun v => (z_v v).1) (fun v => (z_v v)⁻¹.1)
      (funext fun v => (z_v v).val_inv) (funext fun v => (z_v v).inv_val)
  refine ⟨z, Units.ext ?_⟩
  funext v
  have h1 : (z ^ (2 ^ k)).1 v = (z_v v).1 ^ (2 ^ k) := rfl
  have h2 : (u ^ 2).1 v = (u_pi v).1 ^ 2 := rfl
  rw [h1, h2]
  exact congrArg Units.val (hz_v v)

private lemma valued_eq_one_of_sub_lt_one {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : v.adicCompletion K} (hx : Valued.v (x - 1) < 1) :
    Valued.v x = 1 := by
  have hx_le : Valued.v x ≤ 1 := by
    have h1 : x = 1 + (x - 1) := by ring
    rw [h1]
    calc Valued.v (1 + (x - 1))
        ≤ max (Valued.v (1 : v.adicCompletion K)) (Valued.v (x - 1)) := Valued.v.map_add _ _
      _ ≤ 1 := max_le (by simp) hx.le
  refine le_antisymm hx_le ?_
  by_contra hlt
  push Not at hlt
  have h1 : (1 : v.adicCompletion K) = x - (x - 1) := by ring
  have hle : (1 : WithZero (Multiplicative ℤ)) ≤ max (Valued.v x) (Valued.v (x - 1)) := by
    conv_lhs => rw [← (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).map_one, h1]
    exact Valued.v.map_sub x (x - 1)
  exact (max_lt hlt hx).not_ge hle

private noncomputable def mkLocalUnit {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (hx : Valued.v x = 1) :
    (v.adicCompletionIntegers K)ˣ where
  val := ⟨x, by rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact hx.le⟩
  inv := ⟨x⁻¹, by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hx, inv_one]⟩
  val_inv := by
    apply Subtype.ext
    have hx0 : x ≠ 0 := fun h => by simp [h] at hx
    exact mul_inv_cancel₀ hx0
  inv_val := by
    apply Subtype.ext
    have hx0 : x ≠ 0 := fun h => by simp [h] at hx
    exact inv_mul_cancel₀ hx0

private lemma exp_neg_lt_one (m : ℕ) (hm : 0 < m) : WithZero.exp (-(m : ℤ)) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

private lemma newton_pow_root {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) (hn : 0 < n)
    (hvn : Valued.v (n : v.adicCompletion K) = 1)
    {t : v.adicCompletion K} (ht : Valued.v (t - 1) < 1) :
    ∃ w : v.adicCompletion K, Valued.v (w - 1) < 1 ∧ w ^ n = t := by
  let step : v.adicCompletion K → v.adicCompletion K :=
    fun x => x - (x ^ n - t) / ((n : v.adicCompletion K) * x ^ (n - 1))
  let w : ℕ → v.adicCompletion K := Nat.rec 1 (fun _ x => step x)
  have ht_le : Valued.v (t - 1) ≤ WithZero.exp (-1 : ℤ) := by
    rcases eq_or_ne (Valued.v (t - 1)) 0 with h0 | hne
    · rw [h0]; exact zero_le
    · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne
      have hm1 : (m : WithZero (Multiplicative ℤ)) <
          ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
        simpa [← hm] using ht
      rw [WithZero.coe_lt_coe] at hm1
      have hm_le : Multiplicative.toAdd m ≤ -1 := by
        have hlt : Multiplicative.toAdd m < 0 := Multiplicative.toAdd_lt.mpr hm1
        omega
      rw [← hm]
      exact WithZero.coe_le_coe.mpr hm_le
  have hval_nat : ∀ m : ℕ, Valued.v (m : v.adicCompletion K) ≤ 1 := by
    intro m
    have halg : (m : v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) (m : 𝓞 K) := by
      simp
    rw [halg, ← HeightOneSpectrum.mem_adicCompletionIntegers]
    exact HeightOneSpectrum.coe_mem_adicCompletionIntegers (R := 𝓞 K) v (m : 𝓞 K)
  have hinv : ∀ k : ℕ,
      Valued.v (w k - 1) ≤ WithZero.exp (-1 : ℤ) ∧
        Valued.v (w k ^ n - t) ≤ WithZero.exp (-(k + 1 : ℤ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · change Valued.v ((1 : v.adicCompletion K) - 1) ≤ WithZero.exp (-1 : ℤ)
        rw [sub_self, map_zero]
        exact zero_le
      · change Valued.v ((1 : v.adicCompletion K) ^ n - t) ≤ WithZero.exp (-(0 + 1 : ℤ))
        rw [one_pow, ← Valuation.map_neg, neg_sub]
        simpa using ht_le
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hwk_lt : Valued.v (w k - 1) < 1 := ih1.trans_lt (exp_neg_lt_one 1 (by decide))
      have hwk_val : Valued.v (w k) = 1 := valued_eq_one_of_sub_lt_one v hwk_lt
      let δ : v.adicCompletion K := -(w k ^ n - t) / ((n : v.adicCompletion K) * w k ^ (n - 1))
      have hdenom_val : Valued.v ((n : v.adicCompletion K) * w k ^ (n - 1)) = 1 := by
        rw [map_mul, hvn, map_pow, hwk_val, one_pow, mul_one]
      have hδ_val : Valued.v δ = Valued.v (w k ^ n - t) := by
        dsimp [δ]
        rw [neg_div, Valuation.map_neg, map_div₀, hdenom_val, div_one]
      have hδ_le : Valued.v δ ≤ WithZero.exp (-(k + 1 : ℤ)) := hδ_val ▸ ih2
      have hδ_le_1 : Valued.v δ ≤ WithZero.exp (-1 : ℤ) :=
        hδ_le.trans (WithZero.exp_le_exp.mpr (by omega))
      have hwk_succ_eq : w (k + 1) = w k + δ := by
        change step (w k) = w k + δ
        simp [step, δ, sub_eq_add_neg, neg_div]
      have h1 : Valued.v (w (k + 1) - 1) ≤ WithZero.exp (-1 : ℤ) := by
        rw [hwk_succ_eq, show w k + δ - 1 = (w k - 1) + δ from by ring]
        exact (Valued.v.map_add _ _).trans (max_le ih1 hδ_le_1)
      have hbinom : (w k + δ) ^ n - t = (w k ^ n - t) + (n : v.adicCompletion K) * w k ^ (n - 1) * δ +
          δ ^ 2 * ∑ j ∈ Finset.Ico 2 (n + 1),
            ((Nat.choose n j : v.adicCompletion K) * w k ^ (n - j) * δ ^ (j - 2)) := by
        rw [add_pow]
        have hsplit : ∑ m ∈ Finset.range (n + 1), w k ^ m * δ ^ (n - m) * (n.choose m : v.adicCompletion K) =
            ∑ j ∈ Finset.range (n + 1), (n.choose j : v.adicCompletion K) * w k ^ (n - j) * δ ^ j := by
          rw [← Finset.sum_range_reflect]
          apply Finset.sum_congr rfl
          intro j hj
          have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub1 : n + 1 - 1 - j = n - j := by omega
          rw [hsub1, Nat.sub_sub_self hjle, Nat.choose_symm hjle]
          ring
        rw [hsplit]
        have h01 : ∑ j ∈ Finset.range (n + 1), (n.choose j : v.adicCompletion K) * w k ^ (n - j) * δ ^ j =
            w k ^ n + (n : v.adicCompletion K) * w k ^ (n - 1) * δ +
              ∑ j ∈ Finset.Ico 2 (n + 1), (n.choose j : v.adicCompletion K) * w k ^ (n - j) * δ ^ j := by
          rcases n with _ | m
          · omega
          · rw [Finset.sum_range_succ', Finset.sum_range_succ']
            simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
              zero_add, Nat.choose_one_right, pow_one]
            have hIco : Finset.Ico 2 (m + 2) = (Finset.range m).image (· + 2) := by
              ext x
              simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨x - 2, by omega, by omega⟩
              · rintro ⟨a, ha, rfl⟩; omega
            rw [hIco, Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
            have hsub_eq : ∀ j : ℕ, m + 1 - (j + 2) = m - 1 - j := fun j => by omega
            have hsum_eq : ∑ j ∈ Finset.range m,
                ((m + 1).choose (j + 2) : v.adicCompletion K) * w k ^ (m + 1 - (j + 2)) * δ ^ (j + 2) =
                ∑ j ∈ Finset.range m,
                  ((m + 1).choose (j + 2) : v.adicCompletion K) * w k ^ (m - 1 - j) * δ ^ (j + 2) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [hsub_eq j]
            rw [hsum_eq]
            have hm1_sub : m + 1 - 1 = m := by omega
            have hm1_sub0 : m + 1 - 0 = m + 1 := by omega
            rw [hm1_sub, hm1_sub0, pow_succ]
            ring
        rw [h01, Finset.mul_sum]
        have hterm_eq : ∀ j ∈ Finset.Ico 2 (n + 1),
            δ ^ 2 * ((n.choose j : v.adicCompletion K) * w k ^ (n - j) * δ ^ (j - 2)) =
              (n.choose j : v.adicCompletion K) * w k ^ (n - j) * δ ^ j := by
          intro j hj
          have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
          calc δ ^ 2 * ((n.choose j : v.adicCompletion K) * w k ^ (n - j) * δ ^ (j - 2))
              = (n.choose j : v.adicCompletion K) * w k ^ (n - j) * (δ ^ 2 * δ ^ (j - 2)) := by ring
            _ = (n.choose j : v.adicCompletion K) * w k ^ (n - j) * δ ^ (2 + (j - 2)) := by rw [pow_add]
            _ = (n.choose j : v.adicCompletion K) * w k ^ (n - j) * δ ^ j := by rw [Nat.add_sub_cancel' hj2]
        rw [Finset.sum_congr rfl hterm_eq]
        ring
      have hcancel : (w k ^ n - t) + (n : v.adicCompletion K) * w k ^ (n - 1) * δ = 0 := by
        have hdn0 : (n : v.adicCompletion K) * w k ^ (n - 1) ≠ 0 :=
          (Valuation.ne_zero_iff _).mp (by rw [hdenom_val]; exact one_ne_zero)
        dsimp [δ]
        rw [neg_div, mul_neg, mul_div_cancel₀ _ hdn0, add_neg_cancel]
      have hsum_le : Valued.v (∑ j ∈ Finset.Ico 2 (n + 1),
          ((Nat.choose n j : v.adicCompletion K) * w k ^ (n - j) * δ ^ (j - 2))) ≤ 1 := by
        refine Valuation.map_sum_le _ fun j _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, hwk_val, one_pow, mul_one]
        have hδ1 : Valued.v δ ≤ 1 := hδ_le_1.trans (exp_neg_lt_one 1 (by decide)).le
        calc Valued.v (Nat.choose n j : v.adicCompletion K) * Valued.v δ ^ (j - 2)
            ≤ 1 * 1 := mul_le_mul' (hval_nat _) (pow_le_one' hδ1 _)
          _ = 1 := mul_one 1
      have h2 : Valued.v (w (k + 1) ^ n - t) ≤ WithZero.exp (-((k + 1 : ℕ) + 1 : ℤ)) := by
        rw [hwk_succ_eq, hbinom, hcancel, zero_add, map_mul, map_pow]
        calc Valued.v δ ^ 2 * Valued.v (∑ j ∈ Finset.Ico 2 (n + 1), _)
            ≤ Valued.v δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum_le zero_le
          _ = Valued.v δ ^ 2 := mul_one _
          _ ≤ (WithZero.exp (-(k + 1 : ℤ))) ^ 2 := pow_le_pow_left' hδ_le 2
          _ = WithZero.exp (-(2 * (k + 1 : ℤ))) := by
              rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg]
              norm_cast
          _ ≤ WithZero.exp (-((k + 1 : ℕ) + 1 : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
      exact ⟨h1, h2⟩
  have hstep_val : ∀ k : ℕ, Valued.v (w (k + 1) - w k) ≤ WithZero.exp (-(k + 1 : ℤ)) := by
    intro k
    have hwk_lt : Valued.v (w k - 1) < 1 := (hinv k).1.trans_lt (exp_neg_lt_one 1 (by decide))
    have hwk_val : Valued.v (w k) = 1 := valued_eq_one_of_sub_lt_one v hwk_lt
    have hdenom_val : Valued.v ((n : v.adicCompletion K) * w k ^ (n - 1)) = 1 := by
      rw [map_mul, hvn, map_pow, hwk_val, one_pow, mul_one]
    have hdiff : w (k + 1) - w k = -(w k ^ n - t) / ((n : v.adicCompletion K) * w k ^ (n - 1)) := by
      change step (w k) - w k = _
      dsimp [step]
      ring
    rw [hdiff, map_div₀, Valuation.map_neg, hdenom_val, div_one]
    exact (hinv k).2
  have hdiff_le : ∀ N i j : ℕ, N ≤ i → i ≤ j →
      Valued.v (w j - w i) ≤ WithZero.exp (-(N + 1 : ℤ)) := by
    intro N i j hNi hij
    induction hij with
    | refl => simp
    | @step j hij ih =>
      have hNj : N ≤ j := le_trans hNi hij
      rw [show w (j + 1) - w i = (w (j + 1) - w j) + (w j - w i) from by ring]
      refine (Valued.v.map_add _ _).trans (max_le ?_ ih)
      exact (hstep_val j).trans (WithZero.exp_le_exp.mpr (by omega))
  have hcauchy : CauchySeq w := by
    rw [(Valued.hasBasis_uniformity (v.adicCompletion K) ℤᵐ⁰).cauchySeq_iff]
    intro γ _
    let γemb : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have hγ0 : γemb ≠ 0 :=
      Units.ne_zero (Units.map MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom γ)
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hγ0
    let N : ℕ := (Multiplicative.toAdd g).natAbs + 1
    refine ⟨N, fun i hi j hj => (Valuation.restrict_lt_iff_lt_embedding _).mpr ?_⟩
    have hle_N : Valued.v (w j - w i) ≤ WithZero.exp (-(N + 1 : ℤ)) := by
      rcases le_total i j with hij | hji
      · exact hdiff_le N i j hi hij
      · rw [← Valuation.map_neg, neg_sub]
        exact hdiff_le N j i hj hji
    refine hle_N.trans_lt ?_
    change WithZero.exp (-(N + 1 : ℤ)) < γemb
    rw [← hg]
    apply WithZero.coe_lt_coe.mpr
    change (-(N + 1 : ℤ)) < Multiplicative.toAdd g
    omega
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨l, ?_, ?_⟩
  · have hnhds : {z : v.adicCompletion K | Valued.v (z - l) < 1} ∈ nhds l := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun y hy => ?_⟩
      change Valued.v.restrict (y - l) < _ at hy
      rw [Units.val_one, Valuation.restrict_lt_iff_lt_embedding, map_one] at hy
      exact hy
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hl hnhds)
    rw [show l - 1 = (w k - 1) - (w k - l) from by ring]
    exact (Valued.v.map_sub _ _).trans_lt
      (max_lt ((hinv k).1.trans_lt (exp_neg_lt_one 1 (by decide))) (hk k le_rfl))
  · by_contra hne
    have hsub_ne : l ^ n - t ≠ 0 := sub_ne_zero.mpr hne
    have hv_ne : Valued.v (l ^ n - t) ≠ 0 := (Valuation.ne_zero_iff _).mpr hsub_ne
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hv_ne
    let N : ℕ := (Multiplicative.toAdd g).natAbs + 1
    have htend : Filter.Tendsto (fun k => w k ^ n - t) Filter.atTop (nhds (l ^ n - t)) :=
      ((continuous_pow n).sub continuous_const).continuousAt.tendsto.comp hl
    have hnhds : {z : v.adicCompletion K | Valued.v (z - (l ^ n - t)) < Valued.v (l ^ n - t)} ∈
        nhds (l ^ n - t) := by
      rw [Valued.mem_nhds]
      have hres_ne : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).restrict (l ^ n - t) ≠ 0 := by
        simpa [Valuation.restrict_def] using hv_ne
      refine ⟨Units.mk0 _ hres_ne, fun y hy => ?_⟩
      rw [Units.val_mk0] at hy
      exact (Valuation.restrict_lt_iff _).mp hy
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (htend hnhds)
    let K₀ := max k N
    have hk0 := hk K₀ (le_max_left k N)
    have hval_lt : Valued.v (w K₀ ^ n - t) < Valued.v (l ^ n - t) := by
      refine (hinv K₀).2.trans_lt ?_
      rw [← hg]
      apply WithZero.coe_lt_coe.mpr
      change (-(K₀ + 1 : ℤ)) < Multiplicative.toAdd g
      have : N ≤ K₀ := le_max_right k N
      omega
    have hcontra : Valued.v (l ^ n - t) < Valued.v (l ^ n - t) := by
      have heq : l ^ n - t = (w K₀ ^ n - t) - ((w K₀ ^ n - t) - (l ^ n - t)) := by ring
      conv_lhs => rw [heq]
      exact (Valued.v.map_sub _ _).trans_lt (max_lt hval_lt hk0)
    exact lt_irrefl _ hcontra

private lemma local_unit_sub_lt_pow {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : (v.adicCompletionIntegers K)ˣ}
    (hx : Valued.v (x.1.1 - 1) < 1) (m : ℤ) :
    Valued.v ((x ^ m).1.1 - 1) < 1 := by
  have hmul : ∀ a b : (v.adicCompletionIntegers K)ˣ,
      Valued.v (a.1.1 - 1) < 1 → Valued.v (b.1.1 - 1) < 1 → Valued.v ((a * b).1.1 - 1) < 1 := by
    intro a b ha hb
    have ha_le : Valued.v a.1.1 ≤ 1 := a.1.2
    have heq : (a * b).1.1 - 1 = a.1.1 * (b.1.1 - 1) + (a.1.1 - 1) := by
      change a.1.1 * b.1.1 - 1 = _
      ring
    rw [heq]
    have h1 : Valued.v (a.1.1 * (b.1.1 - 1)) < 1 := by
      rw [map_mul]
      calc Valued.v a.1.1 * Valued.v (b.1.1 - 1)
          ≤ 1 * Valued.v (b.1.1 - 1) := mul_le_mul_of_nonneg_right ha_le zero_le
        _ < 1 := by simpa using hb
    calc Valued.v (a.1.1 * (b.1.1 - 1) + (a.1.1 - 1))
        ≤ max (Valued.v (a.1.1 * (b.1.1 - 1))) (Valued.v (a.1.1 - 1)) := Valued.v.map_add _ _
      _ < 1 := max_lt h1 ha
  have hinv : ∀ a : (v.adicCompletionIntegers K)ˣ,
      Valued.v (a.1.1 - 1) < 1 → Valued.v (a⁻¹.1.1 - 1) < 1 := by
    intro a ha
    have ha_le : Valued.v a⁻¹.1.1 ≤ 1 := a⁻¹.1.2
    have heq : a⁻¹.1.1 - 1 = -a⁻¹.1.1 * (a.1.1 - 1) := by
      have h1 : a⁻¹.1.1 * a.1.1 = 1 := congrArg Subtype.val a.inv_val
      calc a⁻¹.1.1 - 1 = a⁻¹.1.1 - a⁻¹.1.1 * a.1.1 := by rw [h1]
        _ = -a⁻¹.1.1 * (a.1.1 - 1) := by ring
    rw [heq, map_mul, Valuation.map_neg]
    calc Valued.v a⁻¹.1.1 * Valued.v (a.1.1 - 1)
        ≤ 1 * Valued.v (a.1.1 - 1) := mul_le_mul_of_nonneg_right ha_le zero_le
      _ < 1 := by simpa using ha
  have hnat : ∀ k : ℕ, Valued.v ((x ^ k).1.1 - 1) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact hmul (x ^ k) x ih hx
  rcases m with m | m
  · simpa using hnat m
  · rw [zpow_negSucc]
    exact hinv _ (hnat (m + 1))

private lemma val_algebraMap_field {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

private lemma val_algebraMap_ringOfIntegers {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) = v.intValuation r := by
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K),
    val_algebraMap_field, HeightOneSpectrum.valuation_of_algebraMap]

private lemma local_unit_valued_eq_one {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletionIntegers K)ˣ) :
    Valued.v x.1.1 = 1 := by
  refine le_antisymm x.1.2 ?_
  have h1 : (1 : ℤᵐ⁰) = Valued.v x.1.1 * Valued.v x⁻¹.1.1 := by
    rw [← map_mul, show x.1.1 * x⁻¹.1.1 = 1 from congrArg Subtype.val x.val_inv, map_one]
  have h2 : Valued.v x.1.1 * Valued.v x⁻¹.1.1 ≤ Valued.v x.1.1 * 1 :=
    mul_le_mul_of_nonneg_left x⁻¹.1.2 zero_le
  rw [mul_one, ← h1] at h2
  exact h2

private lemma local_unit_approx_ringOfIntegers {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletionIntegers K)ˣ) :
    ∃ r : 𝓞 K, Valued.v (x.1.1 - algebraMap (𝓞 K) (v.adicCompletion K) r) < 1 := by
  have hx_val : Valued.v x.1.1 = 1 := local_unit_valued_eq_one v x
  have hmem_univ : x.1.1 ∈ closure (Set.range (algebraMap K (v.adicCompletion K))) := by
    rw [(HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K) (K := K) (v := v)).closure_eq]
    exact Set.mem_univ _
  rw [mem_closure_iff_nhds] at hmem_univ
  have hnhds : {z : v.adicCompletion K | Valued.v (z - x.1.1) < 1} ∈ nhds x.1.1 := by
    rw [Valued.mem_nhds]
    refine ⟨1, fun z hz => ?_⟩
    change Valued.v.restrict (z - x.1.1) < _ at hz
    rw [Units.val_one, Valuation.restrict_lt_iff_lt_embedding, map_one] at hz
    exact hz
  obtain ⟨_, hmem_set, k, rfl⟩ := hmem_univ _ hnhds
  have hk_sub : Valued.v (x.1.1 - algebraMap K (v.adicCompletion K) k) < 1 := by
    rw [← Valuation.map_neg (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰), neg_sub]
    exact hmem_set
  have hk_le : v.valuation K k ≤ 1 := by
    have h1 : algebraMap K (v.adicCompletion K) k =
        x.1.1 - (x.1.1 - algebraMap K (v.adicCompletion K) k) := by ring
    rw [← val_algebraMap_field v k, h1]
    calc Valued.v (x.1.1 - (x.1.1 - algebraMap K (v.adicCompletion K) k))
        ≤ max (Valued.v x.1.1) (Valued.v (x.1.1 - algebraMap K (v.adicCompletion K) k)) :=
          Valued.v.map_sub _ _
      _ ≤ 1 := max_le hx_val.le hk_sub.le
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v k hk_le
  have hd_not : (d.1 : 𝓞 K) ∉ v.asIdeal := d.2
  have hcop : Ideal.span {d.1} ⊔ v.asIdeal = ⊤ := by
    by_contra hne_top
    have hle : Ideal.span {d.1} ⊔ v.asIdeal = v.asIdeal :=
      (v.isMaximal.eq_of_le hne_top le_sup_right).symm
    have hd_mem : d.1 ∈ Ideal.span {d.1} ⊔ v.asIdeal :=
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self d.1)
    rw [hle] at hd_mem
    exact hd_not hd_mem
  have hmem_top : (1 : 𝓞 K) ∈ Ideal.span {d.1} ⊔ v.asIdeal := hcop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hmem_top
  obtain ⟨u, hu, m, hm, hum⟩ := hmem_top
  rw [Ideal.mem_span_singleton] at hu
  obtain ⟨d', rfl⟩ := hu
  refine ⟨n * d', ?_⟩
  have hdiff_mul : ((algebraMap (𝓞 K) K (n * d') : K) - k) * (algebraMap (𝓞 K) K d.1 : K) =
      algebraMap (𝓞 K) K (n * (-m)) := by
    calc ((algebraMap (𝓞 K) K (n * d') : K) - k) * algebraMap (𝓞 K) K d.1
        = algebraMap (𝓞 K) K (n * d') * algebraMap (𝓞 K) K d.1 - k * algebraMap (𝓞 K) K d.1 :=
          sub_mul _ _ _
      _ = algebraMap (𝓞 K) K n * (algebraMap (𝓞 K) K (d.1 * d') - algebraMap (𝓞 K) K 1) := by
          rw [hnd, map_mul, map_mul, map_one]; ring
      _ = algebraMap (𝓞 K) K (n * (-m)) := by
          have hm' : d.1 * d' - 1 = -m := by linear_combination hum
          rw [← map_sub, hm', ← map_mul]
  have hv_d : v.valuation K (algebraMap (𝓞 K) K d.1) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_one_iff]
    exact hd_not
  have hnm_mem : n * (-m) ∈ v.asIdeal := Ideal.mul_mem_left _ n (v.asIdeal.neg_mem hm)
  have hv_rk : v.valuation K ((algebraMap (𝓞 K) K (n * d') : K) - k) < 1 := by
    have h1 := congrArg (v.valuation K) hdiff_mul
    rw [map_mul, hv_d, mul_one, HeightOneSpectrum.valuation_of_algebraMap] at h1
    rw [h1]
    exact (v.intValuation_lt_one_iff_mem _).mpr hnm_mem
  have hv_rk' : Valued.v (algebraMap K (v.adicCompletion K) k -
      algebraMap (𝓞 K) (v.adicCompletion K) (n * d')) < 1 := by
    have hsub : algebraMap K (v.adicCompletion K) k -
          algebraMap (𝓞 K) (v.adicCompletion K) (n * d') =
        -(algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (n * d') - k)) := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), map_sub, neg_sub]
    rw [hsub, Valuation.map_neg, val_algebraMap_field]
    exact hv_rk
  have htri : x.1.1 - algebraMap (𝓞 K) (v.adicCompletion K) (n * d') =
      (x.1.1 - algebraMap K (v.adicCompletion K) k) +
        (algebraMap K (v.adicCompletion K) k -
          algebraMap (𝓞 K) (v.adicCompletion K) (n * d')) := by ring
  rw [htri]
  calc Valued.v ((x.1.1 - algebraMap K (v.adicCompletion K) k) +
        (algebraMap K (v.adicCompletion K) k - algebraMap (𝓞 K) (v.adicCompletion K) (n * d')))
      ≤ max (Valued.v (x.1.1 - algebraMap K (v.adicCompletion K) k))
          (Valued.v (algebraMap K (v.adicCompletion K) k -
            algebraMap (𝓞 K) (v.adicCompletion K) (n * d'))) :=
        Valued.v.map_add _ _
    _ < 1 := max_lt hk_sub hv_rk'

private lemma local_unit_pow_card_sub_one {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletionIntegers K)ˣ)
    (q : ℕ) (hq : q = Nat.card (𝓞 K ⧸ v.asIdeal)) :
    Valued.v (x.1.1 ^ (q - 1) - 1) < 1 := by
  have hfin_q : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hmax : Ideal.IsMaximal v.asIdeal := v.isMaximal
  have : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hq_eq : q = Fintype.card (𝓞 K ⧸ v.asIdeal) := hq.trans (Nat.card_eq_fintype_card)
  have hx_val : Valued.v x.1.1 = 1 := local_unit_valued_eq_one v x
  obtain ⟨r, hr⟩ := local_unit_approx_ringOfIntegers v x
  let rC : v.adicCompletion K := algebraMap (𝓞 K) (v.adicCompletion K) r
  have hr_val : Valued.v rC = 1 := by
    have h1 : rC = x.1.1 - (x.1.1 - rC) := by ring
    have hle : Valued.v rC ≤ 1 := by
      rw [h1]
      exact (Valued.v.map_sub _ _).trans (max_le hx_val.le hr.le)
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    have h2 : x.1.1 = rC + (x.1.1 - rC) := by ring
    have hx1 : (1 : ℤᵐ⁰) ≤ max (Valued.v rC) (Valued.v (x.1.1 - rC)) := by
      conv_lhs => rw [← hx_val, h2]
      exact (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).map_add rC (x.1.1 - rC)
    exact (max_lt hlt hr).not_ge hx1
  have hr_not : r ∉ v.asIdeal := by
    rw [← v.intValuation_lt_one_iff_mem]
    have hr_int : v.intValuation r = 1 := by
      rw [← val_algebraMap_ringOfIntegers v r]
      exact hr_val
    rw [hr_int]
    exact lt_irrefl 1
  have hpow_q : (Ideal.Quotient.mk v.asIdeal r) ^ (q - 1) = 1 := by
    rw [hq_eq]
    let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hr_q_ne : (Ideal.Quotient.mk v.asIdeal r) ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hr_not
    exact FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk v.asIdeal r) hr_q_ne
  have hr_q_mem : r ^ (q - 1) - 1 ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hpow_q, sub_self]
  have hr_q_val : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (r ^ (q - 1) - 1)) < 1 := by
    rw [val_algebraMap_ringOfIntegers]
    exact (v.intValuation_lt_one_iff_mem _).mpr hr_q_mem
  have hr_q_val' : Valued.v (rC ^ (q - 1) - 1) < 1 := by
    simpa only [rC, map_sub, map_pow, map_one] using hr_q_val
  have hpow_diff : Valued.v (x.1.1 ^ (q - 1) - rC ^ (q - 1)) < 1 := by
    have hgeom := geom_sum₂_mul x.1.1 rC (q - 1)
    have heq : x.1.1 ^ (q - 1) - rC ^ (q - 1) =
        (x.1.1 - rC) * ∑ i ∈ Finset.range (q - 1), x.1.1 ^ i * rC ^ (q - 1 - 1 - i) := by
      linear_combination -hgeom
    rw [heq, map_mul]
    have hsum_le : Valued.v (∑ i ∈ Finset.range (q - 1),
        x.1.1 ^ i * rC ^ (q - 1 - 1 - i)) ≤ 1 := by
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [map_mul, map_pow, map_pow, hx_val, hr_val, one_pow, one_pow, mul_one]
    calc Valued.v (x.1.1 - rC) * Valued.v _
        ≤ Valued.v (x.1.1 - rC) * 1 := mul_le_mul_of_nonneg_left hsum_le zero_le
      _ < 1 := by simpa only [mul_one] using hr
  have hsplit : x.1.1 ^ (q - 1) - 1 = (x.1.1 ^ (q - 1) - rC ^ (q - 1)) + (rC ^ (q - 1) - 1) := by
    ring
  rw [hsplit]
  exact (Valued.v.map_add _ _).trans_lt (max_lt hpow_diff hr_q_val')

private lemma coprime_unit_pow_root {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (a : (v.adicCompletionIntegers K)ˣ)
    (n p : ℕ) (han : a ^ n = 1) (hcop : Nat.Coprime n p) :
    ∃ b : (v.adicCompletionIntegers K)ˣ, b ^ p = a := by
  have hbez := Nat.gcd_eq_gcd_ab n p
  rw [hcop, Nat.cast_one] at hbez
  refine ⟨a ^ Nat.gcdB n p, ?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdB n p),
    show (p : ℤ) * Nat.gcdB n p = 1 - (n : ℤ) * Nat.gcdA n p by linarith,
    zpow_sub, zpow_one, zpow_mul, zpow_natCast, han, one_zpow, inv_one, mul_one]

private lemma local_unit_decomp_two_mem {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletionIntegers K)ˣ)
    (h2 : (2 : 𝓞 K) ∈ v.asIdeal) :
    ∃ y z : (v.adicCompletionIntegers K)ˣ, x = y * z ∧
      (∀ k : ℕ, ∃ a : (v.adicCompletionIntegers K)ˣ, a ^ (3 ^ k) = y) ∧
      (∀ k : ℕ, ∃ b : (v.adicCompletionIntegers K)ˣ, b ^ (2 ^ k) = z) := by
  have hfin_q : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hmax : Ideal.IsMaximal v.asIdeal := v.isMaximal
  have : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let q : ℕ := Fintype.card (𝓞 K ⧸ v.asIdeal)
  have hq_gt_1 : 1 < q := Fintype.one_lt_card
  have hq_sub : Valued.v (x.1.1 ^ (q - 1) - 1) < 1 :=
    local_unit_pow_card_sub_one v x q (Nat.card_eq_fintype_card.symm)
  have h2_zero : (2 : 𝓞 K ⧸ v.asIdeal) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have hord2 : addOrderOf (1 : 𝓞 K ⧸ v.asIdeal) = 2 :=
    addOrderOf_eq_prime (by simpa using h2_zero) one_ne_zero
  have h2_dvd_q : 2 ∣ q := hord2 ▸ addOrderOf_dvd_card
  have hq_odd : Odd (q - 1) := by
    obtain ⟨t, ht⟩ := h2_dvd_q
    have ht_pos : 0 < t := by omega
    exact ⟨t - 1, by omega⟩
  have hv_nat_of_odd : ∀ m : ℕ, Odd m → Valued.v (m : v.adicCompletion K) = 1 := by
    intro m ⟨t, hm⟩
    have hm_not : (m : 𝓞 K) ∉ v.asIdeal := by
      intro hmem
      have hm0 : (m : 𝓞 K ⧸ v.asIdeal) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      have h1 : (m : 𝓞 K ⧸ v.asIdeal) = 1 := by
        rw [hm]; push_cast; rw [h2_zero]; simp
      exact one_ne_zero (h1.symm.trans hm0)
    have hm_eq : (m : v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) (m : 𝓞 K) := by
      simp only [map_natCast]
    rw [hm_eq, val_algebraMap_ringOfIntegers, v.intValuation_eq_one_iff]
    exact hm_not
  have hv_qm1 : Valued.v ((q - 1 : ℕ) : v.adicCompletion K) = 1 := hv_nat_of_odd (q - 1) hq_odd
  obtain ⟨w, hw_sub, hw_pow⟩ := newton_pow_root v (q - 1) (by omega) hv_qm1 hq_sub
  have hw_val : Valued.v w = 1 := valued_eq_one_of_sub_lt_one v hw_sub
  let wu : (v.adicCompletionIntegers K)ˣ := mkLocalUnit v w hw_val
  refine ⟨wu, x * wu⁻¹, by simp, ?_, ?_⟩
  · intro k
    have hv_3k : Valued.v ((3 ^ k : ℕ) : v.adicCompletion K) = 1 :=
      hv_nat_of_odd (3 ^ k) (Odd.pow (by decide))
    obtain ⟨a, ha_sub, ha_pow⟩ :=
      newton_pow_root v (3 ^ k) (pow_pos (by decide) k) hv_3k hw_sub
    have ha_val : Valued.v a = 1 := valued_eq_one_of_sub_lt_one v ha_sub
    refine ⟨mkLocalUnit v a ha_val, Units.ext (Subtype.ext ?_)⟩
    change a ^ (3 ^ k) = w
    exact ha_pow
  · intro k
    have hz_pow : (x * wu⁻¹) ^ (q - 1) = 1 := by
      rw [mul_pow, inv_pow, mul_eq_one_iff_eq_inv, inv_inv]
      apply Units.ext; apply Subtype.ext
      change x.1.1 ^ (q - 1) = w ^ (q - 1)
      exact hw_pow.symm
    exact coprime_unit_pow_root v (x * wu⁻¹) (q - 1) (2 ^ k) hz_pow
      (Nat.Coprime.pow_right k hq_odd.coprime_two_right)

private lemma local_unit_decomp_two_not_mem {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletionIntegers K)ˣ)
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    ∃ y z : (v.adicCompletionIntegers K)ˣ, x = y * z ∧
      (∀ k : ℕ, ∃ a : (v.adicCompletionIntegers K)ˣ, a ^ (3 ^ k) = y) ∧
      (∀ k : ℕ, ∃ b : (v.adicCompletionIntegers K)ˣ, b ^ (2 ^ k) = z) := by
  have hfin_q : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hmax : Ideal.IsMaximal v.asIdeal := v.isMaximal
  have : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let q : ℕ := Fintype.card (𝓞 K ⧸ v.asIdeal)
  have hq_gt_1 : 1 < q := Fintype.one_lt_card
  have hq_sub : Valued.v (x.1.1 ^ (q - 1) - 1) < 1 :=
    local_unit_pow_card_sub_one v x q (Nat.card_eq_fintype_card.symm)
  have hv_2 : Valued.v (2 : v.adicCompletion K) = 1 := by
    have h2_eq : (2 : v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) (2 : 𝓞 K) := by
      simp only [map_ofNat]
    rw [h2_eq, val_algebraMap_ringOfIntegers, v.intValuation_eq_one_iff]
    exact h2
  have hv_2k : ∀ k : ℕ, Valued.v ((2 ^ k : ℕ) : v.adicCompletion K) = 1 := by
    intro k
    push_cast
    rw [map_pow, hv_2, one_pow]
  let a : ℕ := (q - 1).factorization 2
  let m : ℕ := (q - 1) / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ q - 1 := Nat.ordProj_dvd (q - 1) 2
  have hqm1_eq : 2 ^ a * m = q - 1 := Nat.mul_div_cancel' h2a_dvd
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2m
    have h2a1 : 2 ^ (a + 1) ∣ q - 1 := by
      rw [pow_succ, ← hqm1_eq]
      exact mul_dvd_mul_left (2 ^ a) h2m
    have hle : a + 1 ≤ (q - 1).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2a1
    omega
  have hcop_2a_m : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a hm_odd.coprime_two_left
  have hbez := Nat.gcd_eq_gcd_ab (2 ^ a) m
  rw [hcop_2a_m, Nat.cast_one] at hbez
  let u₀ : ℤ := Nat.gcdA (2 ^ a) m
  let v₀ : ℤ := Nat.gcdB (2 ^ a) m
  have huv : (2 ^ a : ℤ) * u₀ + (m : ℤ) * v₀ = 1 := hbez.symm
  have hx_qm1_sub : Valued.v (((x ^ (q - 1)).1.1 : v.adicCompletion K) - 1) < 1 := by
    change Valued.v (x.1.1 ^ (q - 1) - 1) < 1
    exact hq_sub
  have hqm1_z : (2 ^ a : ℤ) * (m : ℤ) = ((q - 1 : ℕ) : ℤ) := by
    exact_mod_cast hqm1_eq
  have hpow_sub : Valued.v (((x ^ (v₀ * (m : ℤ))) ^ (2 ^ a)).1.1 - 1) < 1 := by
    have heq : (x ^ (v₀ * (m : ℤ))) ^ (2 ^ a) = (x ^ (q - 1)) ^ v₀ := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
      congr 1
      calc v₀ * (m : ℤ) * ((2 ^ a : ℕ) : ℤ)
          = ((2 ^ a : ℕ) : ℤ) * (m : ℤ) * v₀ := by ring
        _ = ((q - 1 : ℕ) : ℤ) * v₀ := by push_cast at hqm1_z ⊢; rw [hqm1_z]
    rw [heq]
    exact local_unit_sub_lt_pow v hx_qm1_sub v₀
  obtain ⟨w, hw_sub, hw_pow⟩ :=
    newton_pow_root v (2 ^ a) (pow_pos (by decide) a) (hv_2k a) hpow_sub
  have hw_val : Valued.v w = 1 := valued_eq_one_of_sub_lt_one v hw_sub
  let wu : (v.adicCompletionIntegers K)ˣ := mkLocalUnit v w hw_val
  let y : (v.adicCompletionIntegers K)ˣ := x ^ (v₀ * (m : ℤ)) * wu⁻¹
  let z : (v.adicCompletionIntegers K)ˣ := x ^ (u₀ * ((2 ^ a : ℕ) : ℤ)) * wu
  have hxy_eq : x = y * z := by
    dsimp [y, z]
    rw [mul_assoc, mul_left_comm wu⁻¹, inv_mul_cancel, mul_one, ← zpow_add]
    have hexp : v₀ * (m : ℤ) + u₀ * (2 : ℤ) ^ a = 1 := by
      linarith
    rw [hexp, zpow_one]
  refine ⟨y, z, hxy_eq, ?_, ?_⟩
  · intro k
    have hy_pow : y ^ (2 ^ a) = 1 := by
      dsimp [y]
      rw [mul_pow, inv_pow, mul_eq_one_iff_eq_inv, inv_inv]
      apply Units.ext; apply Subtype.ext
      change ((x ^ (v₀ * (m : ℤ))) ^ (2 ^ a)).1.1 = w ^ (2 ^ a)
      exact hw_pow.symm
    exact coprime_unit_pow_root v y (2 ^ a) (3 ^ k) hy_pow (Nat.Coprime.pow a k (by decide))
  · intro k
    have hzm_sub : Valued.v ((z ^ m).1.1 - 1) < 1 := by
      have hzm_eq : z ^ m = (x ^ (q - 1)) ^ u₀ * wu ^ m := by
        dsimp [z]
        rw [mul_pow]
        congr 1
        rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
        congr 1
        calc u₀ * ((2 ^ a : ℕ) : ℤ) * (m : ℤ)
            = ((2 ^ a : ℕ) : ℤ) * (m : ℤ) * u₀ := by ring
          _ = ((q - 1 : ℕ) : ℤ) * u₀ := by push_cast at hqm1_z ⊢; rw [hqm1_z]
      have h1 : Valued.v (((x ^ (q - 1)) ^ u₀).1.1 - 1) < 1 :=
        local_unit_sub_lt_pow v hx_qm1_sub u₀
      have h2 : Valued.v ((wu ^ m).1.1 - 1) < 1 := by
        have hw_lt : Valued.v (wu.1.1 - 1) < 1 := hw_sub
        simpa using local_unit_sub_lt_pow v hw_lt (m : ℤ)
      rw [hzm_eq]
      have hle1 : Valued.v (((x ^ (q - 1)) ^ u₀).1.1) ≤ 1 := ((x ^ (q - 1)) ^ u₀).1.2
      have hsplit : (((x ^ (q - 1)) ^ u₀ * wu ^ m).1.1) - 1 =
          (((x ^ (q - 1)) ^ u₀).1.1) * ((wu ^ m).1.1 - 1) +
            ((((x ^ (q - 1)) ^ u₀).1.1) - 1) := by
        change (((x ^ (q - 1)) ^ u₀).1.1 * (wu ^ m).1.1) - 1 = _
        ring
      rw [hsplit]
      have hm1 : Valued.v ((((x ^ (q - 1)) ^ u₀).1.1) * ((wu ^ m).1.1 - 1)) < 1 := by
        rw [map_mul]
        calc Valued.v (((x ^ (q - 1)) ^ u₀).1.1) * Valued.v ((wu ^ m).1.1 - 1)
            ≤ 1 * Valued.v ((wu ^ m).1.1 - 1) :=
              mul_le_mul_of_nonneg_right hle1 zero_le
          _ < 1 := by simpa using h2
      exact (Valued.v.map_add _ _).trans_lt (max_lt hm1 h1)
    obtain ⟨r, hr_sub, hr_pow⟩ :=
      newton_pow_root v (2 ^ k) (pow_pos (by decide) k) (hv_2k k) hzm_sub
    have hr_val : Valued.v r = 1 := valued_eq_one_of_sub_lt_one v hr_sub
    let ru : (v.adicCompletionIntegers K)ˣ := mkLocalUnit v r hr_val
    have hru_pow : ru ^ (2 ^ k) = z ^ m := by
      apply Units.ext; apply Subtype.ext
      change r ^ (2 ^ k) = (z ^ m).1.1
      exact hr_pow
    have hcop_m : Nat.Coprime m (2 ^ k) := Nat.Coprime.pow_right k hm_odd.coprime_two_right
    have hbez2 := Nat.gcd_eq_gcd_ab m (2 ^ k)
    rw [hcop_m, Nat.cast_one] at hbez2
    refine ⟨ru ^ Nat.gcdA m (2 ^ k) * z ^ Nat.gcdB m (2 ^ k), ?_⟩
    have hexp2 : (m : ℤ) * Nat.gcdA m (2 ^ k) + ((2 ^ k : ℕ) : ℤ) * Nat.gcdB m (2 ^ k) = 1 :=
      hbez2.symm
    have hA : (ru ^ Nat.gcdA m (2 ^ k)) ^ (2 ^ k) = z ^ ((m : ℤ) * Nat.gcdA m (2 ^ k)) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdA m (2 ^ k)), zpow_mul, zpow_natCast,
        hru_pow, ← zpow_natCast, ← zpow_mul]
    have hB : (z ^ Nat.gcdB m (2 ^ k)) ^ (2 ^ k) = z ^ (((2 ^ k : ℕ) : ℤ) * Nat.gcdB m (2 ^ k)) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdB m (2 ^ k))]
    rw [mul_pow, hA, hB, ← zpow_add, hexp2, zpow_one]

private lemma local_unit_decomp {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletionIntegers K)ˣ) :
    ∃ y z : (v.adicCompletionIntegers K)ˣ, x = y * z ∧
      (∀ k : ℕ, ∃ a : (v.adicCompletionIntegers K)ˣ, a ^ (3 ^ k) = y) ∧
      (∀ k : ℕ, ∃ b : (v.adicCompletionIntegers K)ˣ, b ^ (2 ^ k) = z) := by
  by_cases h2 : (2 : 𝓞 K) ∈ v.asIdeal
  · exact local_unit_decomp_two_mem v x h2
  · exact local_unit_decomp_two_not_mem v x h2

private noncomputable def unitSubringToFiniteAdele {K : Type} [Field K] [NumberField K]
    (u : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletionIntegers K)ˣ) :
    (FiniteAdeleRing (𝓞 K) K)ˣ :=
  RestrictedProduct.mkUnit
    (fun v => Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom (u v))
    (Filter.Eventually.of_forall fun v => by
      refine ⟨(u v).1.2, (u v)⁻¹.1.2⟩)

private noncomputable def ofInf {K : Type} [Field K] [NumberField K] (u : (InfiniteAdeleRing K)ˣ) :
    (AdeleRing (𝓞 K) K)ˣ where
  val := (u.1, 1)
  inv := (u⁻¹.1, 1)
  val_inv := Prod.ext u.val_inv (mul_one 1)
  inv_val := Prod.ext u.inv_val (mul_one 1)

private noncomputable def ofFin {K : Type} [Field K] [NumberField K] (u : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (AdeleRing (𝓞 K) K)ˣ where
  val := (1, u.1)
  inv := (1, u⁻¹.1)
  val_inv := Prod.ext (mul_one 1) u.val_inv
  inv_val := Prod.ext (mul_one 1) u.inv_val

private lemma ofInf_pow {K : Type} [Field K] [NumberField K] (u : (InfiniteAdeleRing K)ˣ) (n : ℕ) :
    (ofInf u) ^ n = ofInf (u ^ n) := by
  apply Units.ext
  apply Prod.ext
  · change (u.1, (1 : FiniteAdeleRing (𝓞 K) K)).1 ^ n = (u ^ n).1
    simp
  · change (1 : FiniteAdeleRing (𝓞 K) K) ^ n = 1
    simp

private lemma ofFin_pow {K : Type} [Field K] [NumberField K] (u : (FiniteAdeleRing (𝓞 K) K)ˣ) (n : ℕ) :
    (ofFin u) ^ n = ofFin (u ^ n) := by
  apply Units.ext
  apply Prod.ext
  · change (1 : InfiniteAdeleRing K) ^ n = 1
    simp
  · change (u ^ n).1 = (u ^ n).1
    rfl

private lemma s_maps_U_to_torsion {K : Type} [Field K] [NumberField K]
    (s : (AdeleRing (𝓞 K) K)ˣ →* Kˣ)
    (u : (AdeleRing (𝓞 K) K)ˣ)
    (hu : ∀ v : HeightOneSpectrum (𝓞 K), Valued.v (u.1.2 v) = 1) :
    ∃ y₀ ∈ NumberField.Units.torsion K,
      Units.map (algebraMap (𝓞 K) K).toMonoidHom y₀ = s u := by
  let fstRing : AdeleRing (𝓞 K) K →+* InfiniteAdeleRing K :=
    RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
  let sndRing : AdeleRing (𝓞 K) K →+* FiniteAdeleRing (𝓞 K) K :=
    RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
  let uInf : (InfiniteAdeleRing K)ˣ := Units.map fstRing.toMonoidHom u
  let uFin : (FiniteAdeleRing (𝓞 K) K)ˣ := Units.map sndRing.toMonoidHom u
  have hu_eq : u = ofInf uInf * ofFin uFin := by
    apply Units.ext
    apply Prod.ext
    · change u.1.1 = u.1.1 * 1; rw [mul_one]
    · change u.1.2 = 1 * u.1.2; rw [one_mul]
  have hinf_tors : ∃ y₁ ∈ NumberField.Units.torsion K,
      Units.map (algebraMap (𝓞 K) K).toMonoidHom y₁ = s (ofInf uInf) := by
    have hsq : ∀ k : ℕ, ∃ z : Kˣ, z ^ (2 ^ k) = s (ofInf (uInf ^ 2)) := by
      intro k
      obtain ⟨w, hw⟩ := inf_adele_sq_divisible uInf k
      refine ⟨s (ofInf w), ?_⟩
      rw [← map_pow, ofInf_pow, hw]
    obtain ⟨y2, hy2_tors, hy2_eq⟩ := torsion_of_forall_pow 2 (by decide) (s (ofInf (uInf ^ 2))) hsq
    have hsq_u : (s (ofInf uInf)) ^ 2 = s (ofInf (uInf ^ 2)) := by
      rw [← map_pow, ofInf_pow]
    have hval1 : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K ((s (ofInf uInf) : K)) = 1 := by
      intro v
      have hpow2 : (v.valuation K (s (ofInf uInf) : K)) ^ 2 = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hsq_u, ← hy2_eq]
        change v.valuation K (algebraMap (𝓞 K) K y2.1) = 1
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact v.intValuation_eq_one_iff.mpr fun hmem =>
          v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem y2.isUnit)
      have hne : v.valuation K (s (ofInf uInf) : K) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (s (ofInf uInf)).ne_zero
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne
      rw [← hm, ← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at hpow2
      have hm0 : (2 : ℤ) * Multiplicative.toAdd m = 0 := by
        have := congrArg Multiplicative.toAdd hpow2
        simpa using this
      have hm1 : m = 1 := Multiplicative.toAdd.injective (by
        have := (mul_eq_zero.mp hm0).resolve_left (by decide)
        simpa using this)
      rw [← hm, hm1, WithZero.coe_one]
    have hval1_inv : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K (((s (ofInf uInf))⁻¹ : Kˣ) : K) = 1 := by
      intro v
      rw [Units.val_inv_eq_inv_val, map_inv₀, hval1 v, inv_one]
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun v => (hval1 v).le
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun v => (hval1_inv v).le
    let y₁ : (𝓞 K)ˣ :=
      { val := a, inv := b
        val_inv := RingOfIntegers.coe_injective (by simp [ha, hb])
        inv_val := RingOfIntegers.coe_injective (by simp [ha, hb]) }
    have hy₁_eq : Units.map (algebraMap (𝓞 K) K).toMonoidHom y₁ = s (ofInf uInf) := by
      ext; exact ha
    refine ⟨y₁, ?_, hy₁_eq⟩
    rw [NumberField.Units.torsion, CommGroup.mem_torsion] at hy2_tors ⊢
    rw [isOfFinOrder_iff_pow_eq_one] at hy2_tors ⊢
    obtain ⟨m, hm_pos, hm_pow⟩ := hy2_tors
    refine ⟨2 * m, by omega, ?_⟩
    apply Units.map_injective RingOfIntegers.coe_injective
    rw [map_pow, hy₁_eq, pow_mul, hsq_u, ← hy2_eq, ← map_pow, hm_pow, map_one]
  have hloc : ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ y_v z_v : (v.adicCompletionIntegers K)ˣ,
        mkLocalUnit v (uFin.1 v) (hu v) = y_v * z_v ∧
        (∀ k : ℕ, ∃ a : (v.adicCompletionIntegers K)ˣ, a ^ (3 ^ k) = y_v) ∧
        (∀ k : ℕ, ∃ b : (v.adicCompletionIntegers K)ˣ, b ^ (2 ^ k) = z_v) :=
    fun v => local_unit_decomp v (mkLocalUnit v (uFin.1 v) (hu v))
  choose y_v z_v hxyz hy_div hz_div using hloc
  let yFin : (FiniteAdeleRing (𝓞 K) K)ˣ := unitSubringToFiniteAdele y_v
  let zFin : (FiniteAdeleRing (𝓞 K) K)ˣ := unitSubringToFiniteAdele z_v
  have huFin_eq : uFin = yFin * zFin := by
    refine Units.ext (Subtype.ext (funext fun v => ?_))
    exact congrArg (fun t : (v.adicCompletionIntegers K)ˣ => t.1.1) (hxyz v)
  have hyFin_div : ∀ k : ℕ, ∃ w : (FiniteAdeleRing (𝓞 K) K)ˣ, w ^ (3 ^ k) = yFin := by
    intro k
    choose a_v ha_v using fun v => hy_div v k
    refine ⟨unitSubringToFiniteAdele a_v, Units.ext (Subtype.ext (funext fun v => ?_))⟩
    exact congrArg (fun t : (v.adicCompletionIntegers K)ˣ => t.1.1) (ha_v v)
  have hzFin_div : ∀ k : ℕ, ∃ w : (FiniteAdeleRing (𝓞 K) K)ˣ, w ^ (2 ^ k) = zFin := by
    intro k
    choose b_v hb_v using fun v => hz_div v k
    refine ⟨unitSubringToFiniteAdele b_v, Units.ext (Subtype.ext (funext fun v => ?_))⟩
    exact congrArg (fun t : (v.adicCompletionIntegers K)ˣ => t.1.1) (hb_v v)
  obtain ⟨y₂, hy₂_tors, hy₂_eq⟩ := torsion_of_forall_pow 3 (by decide) (s (ofFin yFin)) fun k => by
    obtain ⟨w, hw⟩ := hyFin_div k
    exact ⟨s (ofFin w), by rw [← map_pow, ofFin_pow, hw]⟩
  obtain ⟨y₃, hy₃_tors, hy₃_eq⟩ := torsion_of_forall_pow 2 (by decide) (s (ofFin zFin)) fun k => by
    obtain ⟨w, hw⟩ := hzFin_div k
    exact ⟨s (ofFin w), by rw [← map_pow, ofFin_pow, hw]⟩
  obtain ⟨y₁, hy₁_tors, hy₁_eq⟩ := hinf_tors
  refine ⟨y₁ * y₂ * y₃, Subgroup.mul_mem _ (Subgroup.mul_mem _ hy₁_tors hy₂_tors) hy₃_tors, ?_⟩
  rw [map_mul, map_mul, hy₁_eq, hy₂_eq, hy₃_eq, hu_eq, map_mul, huFin_eq]
  have hofFin_mul : ofFin (yFin * zFin) = ofFin yFin * ofFin zFin := by
    apply Units.ext; apply Prod.ext
    · change (1 : InfiniteAdeleRing K) = 1 * 1; rw [mul_one]
    · rfl
  rw [hofFin_mul, map_mul, mul_assoc]

private lemma finite_units_of_splits {K : Type} [Field K] [NumberField K]
    (hs : OMA.S_mo_120585.AdeleSplits K) : Finite (𝓞 K)ˣ := by
  obtain ⟨s, hs_comp⟩ := hs
  have hx_tors : ∀ x : (𝓞 K)ˣ, x ∈ NumberField.Units.torsion K := by
    intro x
    let xK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom x
    let u := Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom xK
    have hu : ∀ v : HeightOneSpectrum (𝓞 K), Valued.v (u.1.2 v) = 1 := by
      intro v
      change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K x.1)) = 1
      rw [val_algebraMap_field, HeightOneSpectrum.valuation_of_algebraMap]
      exact v.intValuation_eq_one_iff.mpr fun hmem =>
        v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem x.isUnit)
    obtain ⟨y₀, hy₀_tors, hy₀_eq⟩ := s_maps_U_to_torsion s u hu
    have hsu : s u = xK := by
      change (s.comp (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom)) xK = xK
      rw [hs_comp, MonoidHom.id_apply]
    have hxy : x = y₀ :=
      Units.map_injective RingOfIntegers.coe_injective (hy₀_eq.trans hsu).symm
    exact hxy ▸ hy₀_tors
  exact Finite.of_injective (fun x : (𝓞 K)ˣ => (⟨x, hx_tors x⟩ : NumberField.Units.torsion K))
    fun _ _ h => congrArg Subtype.val h

open Classical in
private noncomputable def singleFinElem {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K)
    (w : HeightOneSpectrum (𝓞 K)) : w.adicCompletion K :=
  if h : w = v then h ▸ x else 1

open Classical in
private noncomputable def singleFinUnit {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    (FiniteAdeleRing (𝓞 K) K)ˣ where
  val := ⟨singleFinElem v u.1, by
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton v).subset ?_
    intro w hw
    by_contra hne_w
    rw [Set.mem_singleton_iff] at hne_w
    apply hw
    change singleFinElem v u.1 w ∈ w.adicCompletionIntegers K
    dsimp [singleFinElem]
    rw [dif_neg hne_w]
    exact one_mem _⟩
  inv := ⟨singleFinElem v u⁻¹.1, by
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton v).subset ?_
    intro w hw
    by_contra hne_w
    rw [Set.mem_singleton_iff] at hne_w
    apply hw
    change singleFinElem v u⁻¹.1 w ∈ w.adicCompletionIntegers K
    dsimp [singleFinElem]
    rw [dif_neg hne_w]
    exact one_mem _⟩
  val_inv := by
    apply Subtype.ext
    funext w
    change singleFinElem v u.1 w * singleFinElem v u⁻¹.1 w = 1
    by_cases hw : w = v
    · subst hw; simp [singleFinElem]
    · simp [singleFinElem, hw]
  inv_val := by
    apply Subtype.ext
    funext w
    change singleFinElem v u⁻¹.1 w * singleFinElem v u.1 w = 1
    by_cases hw : w = v
    · subst hw; simp [singleFinElem]
    · simp [singleFinElem, hw]

open Classical in
private lemma singleFinUnit_apply_self {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    (singleFinUnit v u).1 v = u.1 := by
  change singleFinElem v u.1 v = u.1
  dsimp [singleFinElem]
  rw [if_pos rfl]

open Classical in
private lemma singleFinUnit_apply_ne {K : Type} [Field K] [NumberField K]
    (v w : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) (hwv : w ≠ v) :
    (singleFinUnit v u).1 w = 1 := by
  change singleFinElem v u.1 w = 1
  dsimp [singleFinElem]
  rw [dif_neg hwv]

open Classical nonZeroDivisors in
private lemma classNumber_one_of_splits {K : Type} [Field K] [NumberField K]
    (hs : OMA.S_mo_120585.AdeleSplits K) : NumberField.classNumber K = 1 := by
  rw [NumberField.classNumber_eq_one_iff]
  refine IsPrincipalIdealRing.of_prime_ne_bot fun P hP hne => ?_
  obtain ⟨s, hs_comp⟩ := hs
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP, hne⟩
  let d : ℕ := Fintype.card (ClassGroup (𝓞 K))
  have hd_pos : 0 < d := Fintype.card_pos
  let P_nz : (Ideal (𝓞 K))⁰ := ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩
  have hpow_cls : (ClassGroup.mk0 P_nz) ^ d = 1 := pow_card_eq_one
  rw [← map_pow, ClassGroup.mk0_eq_one_iff] at hpow_cls
  obtain ⟨a, ha_eq⟩ := hpow_cls
  have ha_span : Ideal.span {a} = P ^ d := by
    simpa [P_nz] using ha_eq.symm
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_zero] at ha_span
    exact pow_ne_zero d hne ha_span.symm
  obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
  have hϖ_val : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) ϖ) = WithZero.exp (-1 : ℤ) := by
    rw [val_algebraMap_ringOfIntegers, hϖ]
  have hϖ_ne : algebraMap (𝓞 K) (v.adicCompletion K) ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ_val
    exact WithZero.coe_ne_zero hϖ_val.symm
  let ϖ_u : (v.adicCompletion K)ˣ := Units.mk0 (algebraMap (𝓞 K) (v.adicCompletion K) ϖ) hϖ_ne
  let eFin : (FiniteAdeleRing (𝓞 K) K)ˣ := singleFinUnit v ϖ_u
  let e : (AdeleRing (𝓞 K) K)ˣ := ofFin eFin
  let aK : Kˣ := Units.mk0 (algebraMap (𝓞 K) K a) (RingOfIntegers.coe_ne_zero_iff.mpr ha0)
  let u : (AdeleRing (𝓞 K) K)ˣ :=
    e ^ d * (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom aK)⁻¹
  have hu : ∀ w : HeightOneSpectrum (𝓞 K), Valued.v (u.1.2 w) = 1 := by
    intro w
    have hed : (e ^ d).1.2 w = (eFin.1 w) ^ d := by
      have h1 : (e ^ d).1.2 = (eFin ^ d).1 := by
        change (ofFin eFin ^ d).1.2 = _
        rw [ofFin_pow]
        rfl
      rw [h1]
      rfl
    have hainv : ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom aK)⁻¹).1.2 w =
        (algebraMap K (w.adicCompletion K) (algebraMap (𝓞 K) K a))⁻¹ := by
      have h1 : ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom aK)⁻¹) =
          Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom aK⁻¹ :=
        (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).map_inv aK
      rw [h1]
      change (algebraMap K (FiniteAdeleRing (𝓞 K) K) ((aK⁻¹ : Kˣ) : K)) w = _
      rw [FiniteAdeleRing.algebraMap_apply]
      have hinvK : ((aK⁻¹ : Kˣ) : K) = (algebraMap (𝓞 K) K a)⁻¹ := rfl
      rw [hinvK]
      change algebraMap K (w.adicCompletion K) (algebraMap (𝓞 K) K a)⁻¹ = _
      rw [map_inv₀]
    have huw : u.1.2 w =
        (eFin.1 w) ^ d * (algebraMap K (w.adicCompletion K) (algebraMap (𝓞 K) K a))⁻¹ := by
      change (e ^ d * (Units.map _ aK)⁻¹).1.2 w = _
      rw [← hed, ← hainv]
      rfl
    rw [huw, map_mul, map_pow, map_inv₀, val_algebraMap_field, HeightOneSpectrum.valuation_of_algebraMap]
    by_cases hwv : w = v
    · subst hwv
      have he_v : eFin.1 v = algebraMap (𝓞 K) (v.adicCompletion K) ϖ :=
        singleFinUnit_apply_self v ϖ_u
      rw [he_v, hϖ_val]
      have ha_val : v.intValuation a = WithZero.exp (-(d : ℤ)) := by
        have hle : v.intValuation a ≤ WithZero.exp (-(d : ℤ)) := by
          rw [v.intValuation_le_pow_iff_dvd, ha_span]
        have hnot : ¬ v.intValuation a ≤ WithZero.exp (-((d + 1 : ℕ) : ℤ)) := by
          rw [v.intValuation_le_pow_iff_dvd, ha_span]
          intro hdvd
          have hdvd' : v.asIdeal ^ d * v.asIdeal ∣ v.asIdeal ^ d * ⊤ := by
            simpa [pow_succ, mul_one] using hdvd
          have htop : v.asIdeal ∣ ⊤ :=
            (mul_dvd_mul_iff_left (pow_ne_zero d v.ne_bot)).mp hdvd'
          exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd htop))
        rw [not_le] at hnot
        have hne : v.intValuation a ≠ 0 := by
          rw [← HeightOneSpectrum.valuation_of_algebraMap (K := K)]
          exact (Valuation.ne_zero_iff _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha0)
        obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne
        let z : ℤ := Multiplicative.toAdd m
        have hm_exp : v.intValuation a = WithZero.exp z := hm.symm
        rw [hm_exp, WithZero.exp_le_exp] at hle
        rw [hm_exp, WithZero.exp_lt_exp] at hnot
        have hz_eq : z = -(d : ℤ) := by omega
        rw [hm_exp, hz_eq]
      rw [ha_val, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, ← WithZero.exp_neg,
        mul_one, ← WithZero.exp_add, neg_neg, neg_add_cancel, WithZero.exp_zero]
    · have he_w : eFin.1 w = 1 := singleFinUnit_apply_ne v w ϖ_u hwv
      have ha_not : a ∉ w.asIdeal := by
        intro hmem
        have hle1 : P ^ d ≤ w.asIdeal := by
          rw [← ha_span, Ideal.span_singleton_le_iff_mem]
          exact hmem
        have hle2 : P ≤ w.asIdeal := fun z hz =>
          w.isPrime.mem_of_pow_mem d (hle1 (Ideal.pow_mem_pow hz d))
        have heq : P = w.asIdeal := (hP.isMaximal hne).eq_of_le w.isPrime.ne_top hle2
        exact hwv (HeightOneSpectrum.ext heq.symm)
      rw [he_w, map_one, one_pow, one_mul, w.intValuation_eq_one_iff.mpr ha_not, inv_one]
  obtain ⟨ζ, _, hζ_eq⟩ := s_maps_U_to_torsion s u hu
  have hsu : s u = (s e) ^ d * aK⁻¹ := by
    dsimp [u]
    rw [map_mul, map_pow, map_inv]
    congr 2
    change (s.comp (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom)) aK = aK
    rw [hs_comp, MonoidHom.id_apply]
  have hpow_se : (s e : K) ^ d = algebraMap (𝓞 K) K (a * ζ.1) := by
    have h1 : (s e) ^ d = aK * Units.map (algebraMap (𝓞 K) K).toMonoidHom ζ := by
      calc (s e) ^ d = (s e) ^ d * aK⁻¹ * aK := (inv_mul_cancel_right _ _).symm
        _ = s u * aK := by rw [hsu]
        _ = aK * Units.map (algebraMap (𝓞 K) K).toMonoidHom ζ := by rw [← hζ_eq, mul_comm]
    have h2 : ((s e ^ d : Kˣ) : K) = (aK : K) * (algebraMap (𝓞 K) K ζ.1) :=
      congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val] at h2
    rw [h2, map_mul]
    rfl
  have hint : IsIntegral (𝓞 K) (s e : K) := by
    refine ⟨Polynomial.X ^ d - Polynomial.C (a * ζ.1), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ hd_pos.ne'
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hpow_se, sub_self]
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hspan_pow : (Ideal.span {x}) ^ d = P ^ d := by
    rw [Ideal.span_singleton_pow, ← ha_span]
    have hx_pow : x ^ d = a * ζ.1 := by
      apply RingOfIntegers.coe_injective
      rw [map_pow, hx, hpow_se]
    rw [hx_pow]
    exact Ideal.span_singleton_mul_right_unit ζ.isUnit a
  have hspan_eq : Ideal.span {x} = P := by
    have hne_x : Ideal.span {x} ≠ ⊥ := by
      intro hbot
      rw [hbot, ← Ideal.zero_eq_bot, zero_pow hd_pos.ne'] at hspan_pow
      exact pow_ne_zero d hne hspan_pow.symm
    have hnf : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}) =
        UniqueFactorizationMonoid.normalizedFactors P := by
      have h := congrArg UniqueFactorizationMonoid.normalizedFactors hspan_pow
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow] at h
      exact (smul_right_inj hd_pos.ne').mp h
    have hassoc : Associated (Ideal.span {x}) P := by
      have h1 := UniqueFactorizationMonoid.prod_normalizedFactors hne_x
      have h2 := UniqueFactorizationMonoid.prod_normalizedFactors hne
      rw [hnf] at h1
      exact h1.symm.trans h2
    exact associated_iff_eq.mp hassoc
  exact ⟨⟨x, hspan_eq.symm⟩⟩

end OMA.Mo120585

theorem OMA.solution : type_of% @OMA.S_mo_120585.main :=
  ⟨OMA.Mo120585.adeleSplits_rat, fun _ _ _ hs =>
    ⟨OMA.Mo120585.finite_units_of_splits hs, OMA.Mo120585.classNumber_one_of_splits hs⟩⟩
