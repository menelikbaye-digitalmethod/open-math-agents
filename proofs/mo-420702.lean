import OMAStatements.S_mo_420702

-- Problem: Codimension inequality of prime ideal in a regular local ring
-- Upstream: formal-conjectures statements/mo-420702.lean:0 (declaration OMA.S_mo_420702.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P420702

variable {R S : Type} [CommRing R] [CommRing S]

lemma height_of_minimal_over_extension [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (p : Ideal R) [p.IsPrime]
    {q : Ideal S} (hq : q ∈ (p.map (algebraMap R S)).minimalPrimes) :
    q.height = p.height := by
  have := hq.isPrime
  obtain ⟨q', hle, hpr, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (p := p) (q := q.under R) q (Ideal.map_le_iff_le_comap.mp hq.le)
  have heq : q' = q := hle.antisymm (hq.2 ⟨hpr, Ideal.map_le_iff_le_comap.mpr hlo.over.le⟩ hle)
  subst q'
  let I := p.map (algebraMap R S)
  have hmin : q ∈ I.minimalPrimes := hq
  rw [Ideal.minimalPrimes_eq_comap] at hmin
  obtain ⟨t, ht, rfl⟩ := hmin
  have := ht.isPrime
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.height_eq_zero_iff.mpr ht, add_zero]

lemma height_le_height_extension [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (I : Ideal R) :
    I.height ≤ (I.map (algebraMap R S)).height := by
  rw [Ideal.height_eq_inf_minimalPrimes (I.map _)]
  refine le_iInf₂ fun q hq ↦ ?_
  have := hq.isPrime
  calc
    I.height ≤ (q.under R).height := Ideal.height_mono (Ideal.map_le_iff_le_comap.mp hq.le)
    _ ≤ q.height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (q.under R) q]
      exact le_self_add

lemma spanFinrank_le_quotient [IsNoetherianRing S] (I M : Ideal S) (hle : I ≤ M) :
    M.spanFinrank ≤ I.spanFinrank + (M.map (Ideal.Quotient.mk I)).spanFinrank := by
  classical
  let g := Ideal.Quotient.mk I
  obtain ⟨s, hs, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank I.fg_of_isNoetherianRing
  obtain ⟨t, ht, hmap⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (M.map g).fg_of_isNoetherianRing
  obtain ⟨u, hu⟩ := (Ideal.Quotient.mk_surjective (I := I)).hasRightInverse
  let N := Ideal.span (u '' (t : Set (S ⧸ I)))
  have hN : N.map g = M.map g := by
    dsimp only [N]
    rw [Ideal.map_span, ← Set.image_comp]
    change Ideal.span (((Ideal.Quotient.mk I) ∘ u) '' (t : Set (S ⧸ I))) = _
    rw [hu.comp_eq_id, Set.image_id]
    exact hmap
  have heq : N ⊔ I = M := by
    have H := congrArg (Ideal.comap g) hN
    rw [Ideal.comap_map_of_surjective g Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective g Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, show RingHom.ker g = I from Ideal.mk_ker,
      sup_eq_left.mpr hle] at H
    exact H
  let w := s ∪ t.image u
  have hw : Ideal.span (w : Set S) = M := by
    rw [show (w : Set S) = (s : Set S) ∪ (u '' (t : Set (S ⧸ I))) by simp [w],
      Ideal.span_union, show Ideal.span (s : Set S) = I from hspan, sup_comm]
    exact heq
  calc
    M.spanFinrank = (Ideal.span (w : Set S)).spanFinrank := congrArg _ hw.symm
    _ ≤ w.card := by
      simpa using Submodule.spanFinrank_span_le_ncard_of_finite (R := S) w.finite_toSet
    _ ≤ s.card + t.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    _ = _ := by rw [hs, ht]

open IsLocalRing in
lemma regular_of_regular_closedFiber [IsRegularLocalRing R] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.HasGoingDown R S]
    [IsRegularLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S))] : IsRegularLocalRing S := by
  let m := maximalIdeal R
  let n := maximalIdeal S
  let I := m.map (algebraMap R S)
  let F := S ⧸ I
  have hlo : n.LiesOver m := ⟨(maximalIdeal_comap (algebraMap R S)).symm⟩
  have hmap : n.map (Ideal.Quotient.mk I) = maximalIdeal F :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hd := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown m n
  have hdim : ringKrullDim S = ringKrullDim R + ringKrullDim F := by
    rw [← maximalIdeal_height_eq_ringKrullDim (R := S), ← maximalIdeal_height_eq_ringKrullDim (R := R),
      ← maximalIdeal_height_eq_ringKrullDim (R := F), ← WithBot.coe_add]
    exact congrArg _ (hd.trans (congrArg (m.height + ·) (congrArg Ideal.height hmap)))
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hdim, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R),
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := F), ← Nat.cast_add, Nat.cast_le]
  calc
    n.spanFinrank ≤ I.spanFinrank + (n.map (Ideal.Quotient.mk I)).spanFinrank :=
      spanFinrank_le_quotient I n (map_maximalIdeal_le _)
    _ ≤ m.spanFinrank + (maximalIdeal F).spanFinrank := by
      rw [hmap]
      exact Nat.add_le_add_right (Ideal.spanFinrank_map_le_of_fg _ m.fg_of_isNoetherianRing) _

open IsLocalRing

lemma completion_map_exists (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map f ≤ J) :
    ∃ g : AdicCompletion I R →+* AdicCompletion J S,
      g.comp (algebraMap R _) = (algebraMap S _).comp f := by
  let d (n : ℕ) := Ideal.quotientMap (J ^ n) f
    (Ideal.map_le_iff_le_comap.mp (show (I ^ n).map f ≤ J ^ n by
      rw [Ideal.map_pow]; exact pow_le_pow_left' h n))
  let e (n : ℕ) := (d n).comp (AdicCompletion.evalₐ I n).toRingHom
  have he {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow J hmn).comp (e n) = e m := by
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective I R x
    simp only [e, d, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    apply Ideal.map_le_iff_le_comap.mp (show (I ^ m).map f ≤ J ^ m by
      rw [Ideal.map_pow]; exact pow_le_pow_left' h m)
    have hy := y.property hmn
    simpa [SModEq.sub_mem] using hy.symm
  refine ⟨AdicCompletion.liftRingHom J e he, RingHom.ext fun x ↦ ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ J n (AdicCompletion.liftRingHom J e he (AdicCompletion.of I R x)) =
    AdicCompletion.evalₐ J n (AdicCompletion.of J S (f x))
  rw [AdicCompletion.evalₐ_liftRingHom J e he]
  simp [e, d]

lemma completion_surjection (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (hi : I.FG) (hj : J.FG) (hmap : I.map f = J)
    (hs : Function.Surjective ((Ideal.Quotient.mk J).comp f)) :
    ∃ g : AdicCompletion I R →+* AdicCompletion J S,
      Function.Surjective g ∧ g.comp (algebraMap R _) = (algebraMap S _).comp f := by
  obtain ⟨g, hg⟩ := completion_map_exists f I J hmap.le
  let L := I.map (algebraMap R (AdicCompletion I R))
  let K := J.map (algebraMap S (AdicCompletion J S))
  have hLK : L.map g = K := by
    change (I.map _).map g = J.map _
    rw [Ideal.map_map, hg, ← Ideal.map_map, hmap]
  have := AdicCompletion.isAdicComplete_self I hi
  have : IsAdicComplete (L.map g) (AdicCompletion J S) :=
    hLK ▸ AdicCompletion.isAdicComplete_self J hj
  refine ⟨g, surjective_of_mk_map_comp_surjective (I := L) g ?_, hg⟩
  intro z
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r, hr⟩ := hs (AdicCompletion.evalOneₐ J t)
  use algebraMap R _ r
  apply Ideal.Quotient.eq.mpr
  simp only [hLK, K]
  rw [← AdicCompletion.ker_evalOneₐ_eq_map J hj, RingHom.mem_ker, map_sub, sub_eq_zero]
  change AdicCompletion.evalOneₐ J (g.comp (algebraMap R _) r) = _
  rw [hg]
  exact hr

lemma powerSeries_regular [IsRegularLocalRing R] : IsRegularLocalRing (PowerSeries R) := by
  let c := PowerSeries.constantCoeff (R := R)
  have heq : Ideal.span {(PowerSeries.X : PowerSeries R)} = RingHom.ker c := by
    ext x; exact (Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff)
  have hX : (PowerSeries.X : PowerSeries R) ∈ maximalIdeal _ := by
    exact fun h ↦ not_isUnit_zero (M₀ := R) (by simpa [c] using h.map c)
  have hd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson
    (x := (PowerSeries.X : PowerSeries R)) PowerSeries.X_mul_injective
    (by simpa [ringJacobson_eq_maximalIdeal] using hX)
  have hc : Function.Surjective c := PowerSeries.constantCoeff_surj
  rw [heq, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hc)] at hd
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hd, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), ← Nat.cast_one,
    ← Nat.cast_add, Nat.cast_le]
  have h := PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_isPrime
    (P := maximalIdeal (PowerSeries R))
  rwa [map_maximalIdeal_of_surjective c hc] at h

lemma mvPowerSeries_regular [IsRegularLocalRing R] (n : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero => exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).symm.toRingEquiv
  | succ n ih =>
    have := powerSeries_regular (R := MvPowerSeries (Fin n) R)
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv R n).symm.toRingEquiv

lemma variables_completion_surjection_of_generators (f : R →+* S) (J : Ideal S) (t : Finset S)
    (ht : Ideal.span (t : Set S) = J)
    (hs : Function.Surjective ((Ideal.Quotient.mk J).comp f)) :
    ∃ (g : AdicCompletion (MvPolynomial.idealOfVars (Fin t.card) R)
      (MvPolynomial (Fin t.card) R) →+* AdicCompletion J S),
      Function.Surjective g ∧ g.comp (algebraMap R _) = (algebraMap S _).comp f := by
  classical
  let e := t.equivFin.symm
  let v : Fin t.card → S := fun i ↦ (e i).val
  let P := MvPolynomial (Fin t.card) R
  let F : P →+* S := MvPolynomial.eval₂Hom f v
  let I := MvPolynomial.idealOfVars (Fin t.card) R
  have hC : F.comp MvPolynomial.C = f := RingHom.ext fun _ ↦ MvPolynomial.eval₂_C ..
  have hmap : I.map F = J := by
    change (Ideal.span (Set.range MvPolynomial.X)).map F = J
    rw [Ideal.map_span, ← Set.range_comp]
    convert ht using 2
    change Set.range (F ∘ MvPolynomial.X) = _
    have hv : F ∘ MvPolynomial.X = v := funext fun _ ↦ MvPolynomial.eval₂_X ..
    rw [hv, show v = Subtype.val ∘ e from rfl, Set.range_comp, e.surjective.range_eq]
    simp
  have hs' : Function.Surjective ((Ideal.Quotient.mk J).comp F) := by
    intro x
    obtain ⟨r, hr⟩ := hs x
    use MvPolynomial.C r
    simpa [RingHom.comp_apply, F, MvPolynomial.eval₂Hom] using hr
  obtain ⟨g, hg, hcomp⟩ := completion_surjection F I J (MvPolynomial.idealOfVars_fg _ _) ⟨t, ht⟩ hmap hs'
  refine ⟨g, hg, ?_⟩
  rw [IsScalarTower.algebraMap_eq R P _, ← RingHom.comp_assoc, hcomp, RingHom.comp_assoc]
  exact congrArg _ hC

lemma variables_completion_surjection (f : R →+* S) (J : Ideal S) (hj : J.FG)
    (hs : Function.Surjective ((Ideal.Quotient.mk J).comp f)) :
    ∃ (n : ℕ) (g : AdicCompletion (MvPolynomial.idealOfVars (Fin n) R)
      (MvPolynomial (Fin n) R) →+* AdicCompletion J S),
      Function.Surjective g ∧ g.comp (algebraMap R _) = (algebraMap S _).comp f := by
  obtain ⟨t, ht⟩ := hj
  exact ⟨t.card, variables_completion_surjection_of_generators f J t ht hs⟩

lemma regular_presentation_of_residue_surjective [IsRegularLocalRing R] [IsNoetherianRing S]
    [IsLocalRing S] (f : R →+* S)
    (hs : Function.Surjective ((residue S).comp f)) :
    let T := AdicCompletion (maximalIdeal S) S
    ∃ (A : Type) (_ : CommRing A) (_ : IsRegularLocalRing A) (_ : Algebra R A)
      (_ : Module.Flat R A) (g : A →+* T), Function.Surjective g ∧
        g.comp (algebraMap R A) = (algebraMap S T).comp f := by
  obtain ⟨n, g, hg, hc⟩ := variables_completion_surjection f
    (maximalIdeal S) (maximalIdeal S).fg_of_isNoetherianRing hs
  let P := MvPolynomial (Fin n) R
  let A := AdicCompletion (MvPolynomial.idealOfVars (Fin n) R) P
  have := mvPowerSeries_regular (R := R) n
  have : IsRegularLocalRing A := IsRegularLocalRing.of_ringEquiv
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
  exact ⟨A, inferInstance, inferInstance, inferInstance,
    Module.Flat.trans R P A, g, hg, hc⟩

private lemma unramified_ascends [IsLocalRing R] [IsLocalRing S] [Algebra R S] [Module.Flat R S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (l : ℕ)
    (h1 : (l : R) ∈ maximalIdeal R) (h2 : (l : R) ∉ maximalIdeal R ^ 2) :
    (l : S) ∈ maximalIdeal S ∧ (l : S) ∉ maximalIdeal S ^ 2 := by
  let f := algebraMap R S
  have : IsLocalHom f := ((local_hom_TFAE f).out 2 0).mp hm.le
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨hm ▸ map_natCast f l ▸ Ideal.mem_map_of_mem f h1, fun hs ↦ h2 ?_⟩
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (maximalIdeal R ^ 2),
    Ideal.map_pow,hm]
  change f (l : R) ∈ maximalIdeal S ^ 2
  rwa [map_natCast]

open Polynomial in
/-- A parameter in the coefficient ring stays outside the square after localizing
a polynomial ring at a prime over the closed point. -/
lemma polynomial_parameter_atPrime [IsRegularLocalRing R] (q : Ideal (Polynomial R)) [q.IsPrime]
    (hc : q.comap C = maximalIdeal R) (l : ℕ) (hl : (l : R) ∈ maximalIdeal R)
    (h2 : (l : R) ∉ maximalIdeal R ^ 2) :
    (l : Localization.AtPrime q) ∈ maximalIdeal (Localization.AtPrime q) ∧
      (l : Localization.AtPrime q) ∉ maximalIdeal (Localization.AtPrime q) ^ 2 := by
  let D := Localization.AtPrime q
  let i := algebraMap (Polynomial R) D
  have hq : (l : Polynomial R) ∈ q := by
    have H : (l : R) ∈ q.comap C := hc.symm ▸ hl
    change C (l : R) ∈ q at H
    rwa [map_natCast] at H
  have h1 : (l : D) ∈ maximalIdeal D := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q D]
    exact (map_natCast i l) ▸ Ideal.mem_map_of_mem i hq
  refine ⟨h1,?_⟩
  let m := maximalIdeal R
  by_cases he : q = m.map C
  · have : Module.Flat R D := Module.Flat.trans R (Polynomial R) D
    apply (unramified_ascends (S := D) _ l hl h2).2
    rw [IsScalarTower.algebraMap_eq R (Polynomial R) D,← Ideal.map_map,← IsLocalization.AtPrime.map_eq_maximalIdeal q D]
    exact congrArg (Ideal.map i) he.symm
  have hmax : (q.comap C).IsMaximal := hc ▸ maximalIdeal.isMaximal R
  obtain ⟨y,hy,hyq⟩ := Polynomial.exists_monic_span_sup_map_eq R q hmax (by rwa [hc])
  rw [hc] at hyq
  let I := Ideal.span {y}
  let Q := Polynomial R ⧸ I
  let z := Ideal.Quotient.mk I
  have hIq : I ≤ q := hyq ▸ le_sup_right
  let P := q.map z
  have : P.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIq
  let E := Localization.AtPrime P
  let j := algebraMap Q E
  let v := Localization.localRingHom q P z (Ideal.comap_map_mk hIq).symm
  have hv : IsLocalHom v := inferInstance
  have : Module.Free R Q := hy.free_quotient
  have : Module.Flat R E := Module.Flat.trans R Q E
  have hP : m.map (algebraMap R Q) = P := by
    change _ = q.map z
    rw [hyq,Ideal.map_sup,show (Ideal.span {y}).map z = ⊥ from Ideal.map_quotient_self _,sup_bot_eq,
      Ideal.map_map]
    rfl
  have hE : m.map (algebraMap R E) = maximalIdeal E := by
    rw [IsScalarTower.algebraMap_eq R Q E,← Ideal.map_map,hP,IsLocalization.AtPrime.map_eq_maximalIdeal P E]
  have hE2 := (unramified_ascends (S := E) hE l hl h2).2
  intro hd
  apply hE2
  have h := Ideal.mem_map_of_mem v hd
  rw [Ideal.map_pow,map_natCast] at h
  exact pow_le_pow_left' (map_maximalIdeal_le v) 2 h

lemma lift_finite_set_preserving_parameters [IsRegularLocalRing R] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] (s : Finset S) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra R B)
      (_ : Module.Flat R B) (h : B →+* S) (_ : IsLocalHom h),
      h.comp (algebraMap R B) = f ∧ ((s : Set S) ⊆ Set.range h) ∧
        ∀ l : ℕ, (l : R) ∈ maximalIdeal R → (l : R) ∉ maximalIdeal R ^ 2 →
          (l : B) ∈ maximalIdeal B ∧ (l : B) ∉ maximalIdeal B ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, f, inferInstance, by ext; simp, by simp, fun _ h1 h2 ↦ ⟨h1,h2⟩⟩
  | @insert x s _ ih =>
    obtain ⟨B, _, _, _, _, h, _, hc, hs, hu⟩ := ih
    let P := Polynomial B
    let F : P →+* S := Polynomial.eval₂RingHom h x
    let q := (maximalIdeal S).comap F
    have : q.IsPrime := Ideal.comap_isPrime F _
    let D := Localization.AtPrime q
    let j := algebraMap P D
    have hC : F.comp Polynomial.C = h := RingHom.ext fun _ ↦ Polynomial.eval₂_C ..
    have hq : q.comap Polynomial.C = maximalIdeal B := by
      simp only [q, Ideal.comap_comap, hC, maximalIdeal_comap]
    have : IsRegularLocalRing D :=
      Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal B q hq
    have hunits (y : q.primeCompl) : IsUnit (F y) := by
      exact not_not.mp y.property
    let k : D →+* S := IsLocalization.lift hunits
    have hk : k.comp j = F := IsLocalization.lift_comp hunits
    have : IsLocalHom k := ((local_hom_TFAE k).out 4 0).mp (by
      apply (Function.LeftInverse.injective (IsLocalization.map_under q.primeCompl D))
      change ((maximalIdeal S).comap k).comap j = _
      rw [Ideal.comap_comap, hk]
      exact (IsLocalization.AtPrime.under_maximalIdeal D q).symm)
    have : Module.Flat B D := Module.Flat.trans B P D
    have hB : k.comp (algebraMap B D) = h := by
      rw [IsScalarTower.algebraMap_eq B P D, ← RingHom.comp_assoc]
      exact congrArg (fun z : P →+* S ↦ z.comp Polynomial.C) hk |>.trans hC
    refine ⟨D, _, inferInstance, _, Module.Flat.trans R B D, k, inferInstance, ?_, ?_, ?_⟩
    · rw [IsScalarTower.algebraMap_eq R B D, ← RingHom.comp_assoc, hB, hc]
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨j Polynomial.X, (DFunLike.congr_fun hk _).trans (Polynomial.eval₂_X ..)⟩
      · obtain ⟨b, rfl⟩ := hs ha
        exact ⟨algebraMap B D b, DFunLike.congr_fun hB _⟩
    · intro l h1 h2
      obtain ⟨hb1,hb2⟩ := hu l h1 h2
      exact polynomial_parameter_atPrime q hq l hb1 hb2

lemma lift_finite_set [IsRegularLocalRing R] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] (s : Finset S) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra R B)
      (_ : Module.Flat R B) (h : B →+* S) (_ : IsLocalHom h),
      h.comp (algebraMap R B) = f ∧ (s : Set S) ⊆ Set.range h := by
  obtain ⟨B,_,_,_,_,h,_,hc,hs,_⟩ := lift_finite_set_preserving_parameters f s
  exact ⟨B,_,inferInstance,_,inferInstance,h,inferInstance,hc,hs⟩

def FiniteResidueGenerators [IsLocalRing S] (f : R →+* S) : Prop :=
  ∃ s : Finset S, Subfield.closure
    (Set.range ((residue S).comp f) ∪ residue S '' (s : Set S)) = ⊤

lemma coefficient_cover_finite_residue [IsRegularLocalRing R] [IsNoetherianRing S]
    [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (hfin : FiniteResidueGenerators f) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra R B)
      (_ : Module.Flat R B) (h : B →+* S) (_ : IsLocalHom h),
      h.comp (algebraMap R B) = f ∧ Function.Surjective ((residue S).comp h) ∧
        ∀ l : ℕ, (l : R) ∈ maximalIdeal R → (l : R) ∉ maximalIdeal R ^ 2 →
          (l : B) ∈ maximalIdeal B ∧ (l : B) ∉ maximalIdeal B ^ 2 := by
  obtain ⟨s, hs⟩ := hfin
  obtain ⟨B, _, _, _, _, h, _, hc, hl, hu⟩ := lift_finite_set_preserving_parameters f s
  let k := ResidueField.map h
  have H (b : B) : residue S (h b) ∈ k.fieldRange :=
    ⟨residue B b, ResidueField.map_residue h b⟩
  have htop : ⊤ ≤ k.fieldRange := by
    rw [← hs, Subfield.closure_le]
    apply Set.union_subset
    · rintro _ ⟨r, rfl⟩
      rw [← hc]
      exact H _
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, rfl⟩ := hl ha
      exact H _
  have hsur : Function.Surjective ((residue S).comp h) := by
    intro x
    obtain ⟨y, rfl⟩ := htop (show x ∈ (⊤ : Subfield _) from trivial)
    obtain ⟨b, rfl⟩ := residue_surjective y
    exact ⟨b, (ResidueField.map_residue h b).symm⟩
  exact ⟨B,_,inferInstance,_,inferInstance,h,inferInstance,hc,hsur,hu⟩

lemma regular_presentation_finite_residue [IsRegularLocalRing R] [IsNoetherianRing S]
    [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (hfin : FiniteResidueGenerators f) :
    let T := AdicCompletion (maximalIdeal S) S
    ∃ (A : Type) (_ : CommRing A) (_ : IsRegularLocalRing A) (_ : Algebra R A)
      (_ : Module.Flat R A) (g : A →+* T), Function.Surjective g ∧
        g.comp (algebraMap R A) = (algebraMap S T).comp f := by
  obtain ⟨B,_,_,_,_,h,_,hc,hsur,_⟩ := coefficient_cover_finite_residue f hfin
  obtain ⟨A, _, _, _, _, g, hg, hcomp⟩ := regular_presentation_of_residue_surjective h hsur
  let : Algebra R A := ((algebraMap B A).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨A, _, inferInstance, _, Module.Flat.trans R B A, g, hg, ?_⟩
  rw [IsScalarTower.algebraMap_eq R B A, ← RingHom.comp_assoc, hcomp, RingHom.comp_assoc, hc]

lemma height_map_le_of_contraction [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (p : Ideal R) [p.IsPrime] (h : (p.map f).comap f = p) :
    (p.map f).height ≤ p.height := by
  let := f.toAlgebra
  have hp : p ∈ ((p.map f).comap f).minimalPrimes := by
    rw [h]; exact ⟨⟨inferInstance, le_rfl⟩, fun _ ht _ ↦ ht.2⟩
  obtain ⟨q, hq, hc⟩ := Ideal.exists_minimalPrimes_comap_eq f p hp
  have hle := Ideal.height_mono hq.le
  rw [Ideal.minimalPrimes_eq_comap] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  have := hz.isPrime
  have : (z.comap (Ideal.Quotient.mk (p.map f))).LiesOver p := ⟨hc.symm⟩
  refine hle.trans ?_
  have hb := Ideal.height_le_height_add_of_liesOver p (z.comap (Ideal.Quotient.mk (p.map f)))
  change _ ≤ p.height + ((z.comap _).map (Ideal.Quotient.mk (p.map f))).height at hb
  rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.height_eq_zero_iff.mpr hz, add_zero] at hb

lemma completion_noetherian [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨n, g, hg, _⟩ := variables_completion_surjection (RingHom.id R) I
    I.fg_of_isNoetherianRing Ideal.Quotient.mk_surjective
  have := isNoetherianRing_of_ringEquiv (MvPowerSeries (Fin n) R)
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ g hg

lemma height_map_le_of_radical_generators [IsNoetherianRing S]
    (f : R →+* S) (p : Ideal R) (hp : p.map f ≠ ⊤)
    (s : Finset R) (hgen : (Ideal.span (s : Set R)).radical = p)
    (hcard : s.card ≤ p.height) : (p.map f).height ≤ p.height := by
  let I := Ideal.span (s : Set R)
  have hI : I.map f ≤ p.map f := Ideal.map_mono (I.le_radical.trans_eq hgen)
  have hproper : I.map f ≠ ⊤ := (lt_of_le_of_lt hI (lt_top_iff_ne_top.mpr hp)).ne
  have hpr : p.map f ≤ (I.map f).radical := hgen ▸ Ideal.map_radical_le f
  calc
    (p.map f).height ≤ (I.map f).radical.height := Ideal.height_mono hpr
    _ = (I.map f).height := by
      rw [Ideal.height_eq_inf_minimalPrimes, Ideal.radical_minimalPrimes,
        ← Ideal.height_eq_inf_minimalPrimes]
    _ ≤ (I.map f).spanFinrank := Ideal.height_le_spanFinrank _ hproper
    _ ≤ s.card := by
      have h := (Ideal.spanFinrank_map_le_of_fg f (Submodule.fg_span s.finite_toSet)).trans
        (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet)
      exact_mod_cast (show (I.map f).spanFinrank ≤ s.card by simpa [I] using h)
    _ ≤ p.height := hcard

/-- At the bottom of a prime chain as long as a generating list for the
maximal ideal, the prime is zero. -/
lemma head_eq_bot_of_length [IsLocalRing R] [IsNoetherianRing R]
    (n : ℕ) (s : Finset R) (hs : Ideal.span (s : Set R) = maximalIdeal R)
    (c : LTSeries (PrimeSpectrum R)) (hc : c.length = n)
    (hn : s.card ≤ n) (hl : c.last.asIdeal = maximalIdeal R) : c.head.asIdeal = ⊥ := by
  classical
  induction n generalizing R with
  | zero =>
    have h : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    exact bot_unique ((show c.head.asIdeal ≤ c.last.asIdeal from c.head_le_last).trans (hl.trans_le (by simp [← hs, h])))
  | succ n ih =>
    have hlt : c.head < c.last := c.strictMono (show (0 : Fin (c.length+1)) < Fin.last _ by
      simp [Fin.lt_def, hc])
    obtain ⟨x, hxs, hx⟩ : ∃ x ∈ s, x ∉ c.head.asIdeal := by
      by_contra! h
      exact hlt.not_ge (show c.last.asIdeal ≤ c.head.asIdeal by
        rw [hl, ← hs]; exact Ideal.span_le.mpr h)
    have hxm : x ∈ maximalIdeal R := hs ▸ Ideal.subset_span hxs
    obtain ⟨q, hx1, hlen, hhead, hlast⟩ := PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last c (hl ▸ hxm)
    let I := Ideal.span {x}
    let g := Ideal.Quotient.mk I
    have hIm : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hxm
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (hIm.trans_lt (maximalIdeal.isMaximal R).lt_top).ne
    have : IsLocalRing (R ⧸ I) := .of_surjective' g Ideal.Quotient.mk_surjective
    let e := I.primeSpectrumQuotientOrderIsoZeroLocus.symm
    have hnq : q.length = n+1 := hlen.symm.trans hc
    let idx (i : Fin (n+1)) : Fin (q.length+1) := ⟨i.val + 1, by have := i.isLt; omega⟩
    have hi (i : Fin (n+1)) : (1 : Fin (q.length+1)) ≤ idx i := by
      rw [Fin.one_eq_mk_of_lt (by omega)]
      exact Nat.le_add_left _ _
    let pt (i : Fin (n+1)) : PrimeSpectrum.zeroLocus (R := R) I :=
      ⟨q (idx i), (Ideal.span_singleton_le_iff_mem _).mpr (q.monotone (hi i) hx1)⟩
    let d : LTSeries (PrimeSpectrum (R ⧸ I)) :=
      { length := n
        toFun := fun i ↦ e (pt i)
        step := fun i ↦ e.strictMono (show q (idx i.castSucc) < q (idx i.succ) from
          q.strictMono (show (idx i.castSucc).val < (idx i.succ).val by simp [idx])) }
    have hlastidx : idx (Fin.last n) = Fin.last _ := Fin.ext (by simp [idx, hnq])
    have hdlast : d.last.asIdeal = maximalIdeal (R ⧸ I) := by
      change (q (idx (Fin.last n))).asIdeal.map g = _
      rw [hlastidx]
      change q.last.asIdeal.map g = _
      rw [← hlast, hl, map_maximalIdeal_of_surjective g Ideal.Quotient.mk_surjective]
    let t := (s.erase x).image g
    have hspan : Ideal.span (t : Set (R ⧸ I)) = maximalIdeal _ := by
      have hh := congrArg (Ideal.map g) hs
      rw [map_maximalIdeal_of_surjective g Ideal.Quotient.mk_surjective] at hh
      rw [← hh, ← Finset.insert_erase hxs, Finset.coe_insert, Ideal.span_insert,
        Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      have hzero : g x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      simp [hzero, t, Ideal.map_span]
    have hcard : t.card ≤ n := Finset.card_image_le.trans (by
      have := Finset.card_erase_add_one hxs; omega)
    have hd := ih t hspan d rfl hcard hdlast
    change (q (idx 0)).asIdeal.map g = ⊥ at hd
    have hle : c.head.asIdeal ≤ I := by
      have h0 : c.head.asIdeal ≤ (q (idx 0)).asIdeal := hhead ▸ q.monotone (Fin.zero_le _)
      exact h0.trans (show (q (idx 0)).asIdeal ≤ I by
        intro a ha
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        exact (show g a ∈ (⊥ : Ideal _) from hd ▸ Ideal.mem_map_of_mem g ha))
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I _ (IsNoetherian.noetherian _) _ (hIm.trans (maximalIdeal_le_jacobson _))
    intro z hz
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (hle hz)
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ((c.head.isPrime.mem_or_mem hz).resolve_left hx)

lemma regularLocal_isDomain [IsRegularLocalRing R] : IsDomain R := by
  let m := maximalIdeal R
  obtain ⟨c, hl, hn⟩ := m.exists_ltSeries_length_eq_height
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank m.fg_of_isNoetherianRing
  have he : (s.card : WithBot ℕ∞) = c.length := by
    rw [hs, IsRegularLocalRing.spanFinrank_maximalIdeal, ← maximalIdeal_height_eq_ringKrullDim (R := R)]
    exact congrArg _ hn.symm
  have h := head_eq_bot_of_length c.length s hspan c rfl (le_of_eq (by exact_mod_cast he)) (congrArg PrimeSpectrum.asIdeal hl)
  have hprime := c.head.isPrime
  rw [h] at hprime
  exact IsDomain.of_bot_isPrime R

section
open IsLocalRing Pointwise RingTheory.Sequence Submodule
variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private lemma exists_killed_mod_regular {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (p : Ideal R) {x : R} (hx : IsSMulRegular M x) (hxm : x ∈ maximalIdeal R)
    (h : ∃ z : M, z ≠ 0 ∧ ∀ a ∈ p, a • z = 0) :
    ∃ z : QuotSMulTop x M, z ≠ 0 ∧ ∀ a ∈ p, a • z = 0 := by
  let N : Submodule R M :=
    { carrier := {z | ∀ a ∈ p, a • z = 0}
      zero_mem' := by simp
      add_mem' := fun hu hv a ha ↦ by rw [smul_add, hu a ha, hv a ha, add_zero]
      smul_mem' := fun r _ hu a ha ↦ by rw [smul_comm, hu a ha, smul_zero] }
  have hn : N ≠ ⊥ := by
    obtain ⟨z,hz,hp⟩ := h
    intro he
    exact hz (show z ∈ (⊥ : Submodule R M) from he ▸ (show z ∈ N from hp))
  by_contra! hbad
  apply hn
  let I := Ideal.span {x}
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I _ (IsNoetherian.noetherian _) _
    ((Ideal.span_singleton_le_iff_mem _).mpr ((maximalIdeal_le_jacobson _) hxm))
  intro z hz
  let f := (x • (⊤ : Submodule R M)).mkQ
  have hf : f z = 0 := by
    by_contra hh
    obtain ⟨a,ha,hn⟩ := hbad (f z) hh
    exact hn (by rw [← map_smul, (show ∀ a ∈ p, a • z = 0 from hz) a ha, map_zero])
  obtain ⟨w, _, hw⟩ := (show z ∈ x • (⊤ : Submodule R M) from (Submodule.Quotient.mk_eq_zero _).mp hf)
  rw [← hw, Submodule.ideal_span_singleton_smul]
  refine ⟨w, ?_, rfl⟩
  intro a ha
  apply hx.right_eq_zero_of_smul
  change x • w = z at hw
  rw [smul_comm, hw]
  exact hz a ha

private lemma length_le_dim_of_killed {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R) (reg : IsRegular M rs) (mem : ∀ a ∈ rs, a ∈ maximalIdeal R)
    (p : Ideal R) [p.IsPrime] (h : ∃ z : M, z ≠ 0 ∧ ∀ a ∈ p, a • z = 0) :
    (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction rs generalizing M p with
  | nil => simpa using ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p)
  | cons x rs ih =>
    obtain ⟨hx,ht⟩ := (isRegular_cons_iff M x rs).mp reg
    obtain ⟨z,hz,hp⟩ := exists_killed_mod_regular p hx (mem x List.mem_cons_self) h
    obtain ⟨P,hP,hann⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R z hz
    have := hP.isPrime
    have hle : p ≤ P := fun a ha ↦ hann (by simpa [mem_colon_singleton] using hp a ha)
    have hxn : x ∉ p := by
      obtain ⟨w,hw,hh⟩ := h
      exact fun he ↦ hw (hx.right_eq_zero_of_smul (hh x he))
    have hxP : x ∈ P := by
      apply hann
      rw [mem_colon_singleton, mem_bot]
      induction z using Submodule.Quotient.induction_on with
      | _ y => exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, trivial, rfl⟩
    obtain ⟨w,hw⟩ := (isAssociatedPrime_iff.mp hP).2
    have hw0 : w ≠ 0 := by
      rintro rfl
      apply hP.isPrime.ne_top
      rw [hw, Ideal.eq_top_iff_one]
      simp [mem_colon_singleton]
    have hd := ih ht (fun a ha ↦ mem a (List.mem_cons_of_mem _ ha)) P
      ⟨w, hw0, fun a ha ↦ by simpa [hw, mem_colon_singleton] using ha⟩
    have hf := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
      (Ideal.Quotient.factor_surjective hle) (r := Ideal.Quotient.mk p x)
      (mem_nonZeroDivisors_of_ne_zero (fun he ↦ hxn (Ideal.Quotient.eq_zero_iff_mem.mp he)))
      (Ideal.Quotient.eq_zero_iff_mem.mpr hxP)
    simpa using (add_le_add_left hd 1).trans hf
open CategoryTheory Abelian Limits ModuleCat in
private lemma regular_length_mod_module {V : Type} [AddCommGroup V] [Module R V]
    [Module.Finite R V] [Nontrivial V] (n : ℕ) {rs : List R} (len : rs.length = n + 1)
    (reg : IsRegular V rs) (mem : ∀ a ∈ rs, a ∈ maximalIdeal R)
    {x : R} (hx : IsSMulRegular V x) (hxm : x ∈ maximalIdeal R) :
    ∃ t : List R, t.length = n ∧ (∀ a ∈ t, a ∈ maximalIdeal R) ∧ IsRegular (QuotSMulTop x V) t := by
  let m := maximalIdeal R
  let M := ModuleCat.of R V
  let N := ModuleCat.of R (R ⧸ m)
  have hsup : Module.support R N = PrimeSpectrum.zeroLocus m := by
    rw [Module.support_eq_zeroLocus]; change PrimeSpectrum.zeroLocus (R := R) (Module.annihilator R (R ⧸ m)) = _
    rw [Ideal.annihilator_quotient]
  have hmt : m • (⊤ : Submodule R M) < ⊤ := by
    exact (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (maximalIdeal_le_jacobson _)).symm.lt_top
  have H := ModuleCat.subsingleton_ext_of_exists_isRegular m N hsup.subset M hmt rs mem reg
  let Q := ModuleCat.of R (QuotSMulTop x V)
  have hQ : Nontrivial (QuotSMulTop x V) := nontrivial_quotSMulTop_of_mem_maximalIdeal V hxm
  have hmQ : m • (⊤ : Submodule R Q) < ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (maximalIdeal_le_jacobson _)).symm.lt_top
  apply ModuleCat.exists_isRegular_of_exists_subsingleton_ext m n Q hmQ N hsup
  intro i hi
  have regM : IsSMulRegular M x := hx
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    ((Ext.covariant_sequence_exact₃' N regM.smulShortComplex_shortExact) i (i + 1) rfl)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr (H i (by omega))).eq_zero_of_src _)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr (H (i+1) (by omega))).eq_zero_of_tgt _)

private lemma regular_inside_prime {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V]
    [Nontrivial V] (n : ℕ) {rs : List R} (len : rs.length = n)
    (reg : IsRegular V rs) (mem : ∀ a ∈ rs, a ∈ maximalIdeal R)
    (p : Ideal R) [p.IsPrime] :
    ∃ t : List R, IsRegular V t ∧ (∀ a ∈ t, a ∈ p) ∧
      (n : WithBot ℕ∞) ≤ (t.length : WithBot ℕ∞) + ringKrullDim (R ⧸ p) := by
  induction n generalizing V rs with
  | zero => exact ⟨[], IsRegular.nil R V, by simp, by simpa using ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p)⟩
  | succ n ih =>
    by_cases h : ∃ x ∈ p, IsSMulRegular V x
    · obtain ⟨x,hxp,hx⟩ := h
      have hxm := le_maximalIdeal_of_isPrime p hxp
      obtain ⟨s,hs,hm,hr⟩ := regular_length_mod_module n len reg mem hx hxm
      have := nontrivial_quotSMulTop_of_mem_maximalIdeal V hxm
      obtain ⟨t,ht,htm,hd⟩ := ih hs hr hm
      refine ⟨x :: t, IsRegular.cons hx ht, by simpa using And.intro hxp htm, ?_⟩
      simpa [add_right_comm, add_assoc, add_comm] using add_le_add_left hd 1
    · have hnot : ¬ Subsingleton ((R ⧸ p) →ₗ[R] V) := by
        rwa [IsSMulRegular.subsingleton_linearMap_iff, Ideal.annihilator_quotient]
      have := not_subsingleton_iff_nontrivial.mp hnot
      obtain ⟨f,hf⟩ := exists_ne (0 : (R ⧸ p) →ₗ[R] V)
      obtain ⟨z,hz⟩ : ∃ z, f z ≠ 0 := by
        by_contra! he
        exact hf (LinearMap.ext he)
      refine ⟨[], IsRegular.nil R V, by simp, ?_⟩
      simp only [List.length_nil, Nat.cast_zero, zero_add, ← len]
      refine length_le_dim_of_killed rs reg mem p ⟨f z,hz,fun a ha ↦ ?_⟩
      rw [← map_smul, Module.mem_annihilator.mp (show a ∈ Module.annihilator R (R ⧸ p) by rwa [Ideal.annihilator_quotient]) z, map_zero]

omit [IsLocalRing R] [IsNoetherianRing R] in
private lemma localize_regular_sequence (p : Ideal R) [p.IsPrime] {t : List R}
    (ht : IsRegular R t) (hm : ∀ a ∈ t, a ∈ p) :
    let B := Localization.AtPrime p
    let u := t.map (algebraMap R B)
    IsRegular B u ∧ ∀ a ∈ u, a ∈ maximalIdeal B := by
  let B := Localization.AtPrime p
  let f := algebraMap R B
  have hm' : ∀ a ∈ t.map f, a ∈ maximalIdeal B := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact (IsLocalization.AtPrime.under_maximalIdeal B p).ge (hm x hx)
  exact ⟨IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal B hm' (ht.toIsWeaklyRegular.of_flat (S := B)), hm'⟩

/-- The length of a regular sequence in a Noetherian local ring is bounded
by the height and quotient dimension at each prime. -/
lemma regular_length_le_height_add_dim (n : ℕ) {rs : List R} (len : rs.length = n)
    (reg : IsRegular R rs) (mem : ∀ a ∈ rs, a ∈ maximalIdeal R)
    (p : Ideal R) [p.IsPrime] :
    (n : WithBot ℕ∞) ≤ (p.height : WithBot ℕ∞) + ringKrullDim (R ⧸ p) := by
  obtain ⟨t,ht,hm,hd⟩ := regular_inside_prime n len reg mem p
  let B := Localization.AtPrime p
  let u := t.map (algebraMap R B)
  obtain ⟨hu,hum⟩ := localize_regular_sequence p ht hm
  have hproper : Ideal.ofList u ≠ ⊤ := ((Ideal.span_le.mpr hum).trans_lt (maximalIdeal.isMaximal B).lt_top).ne
  have := Ideal.Quotient.nontrivial_iff.mpr hproper
  have he := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular u hu
  have hle : (u.length : WithBot ℕ∞) ≤ ringKrullDim B := by
    rw [← he]
    simpa using add_le_add_left (ringKrullDim_nonneg_of_nontrivial (R := B ⧸ Ideal.ofList u)) (u.length : WithBot ℕ∞)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, show u.length = t.length from List.length_map _] at hle
  exact hd.trans (add_le_add_left hle _)

omit [IsLocalRing R] [IsNoetherianRing R] in
private lemma spanFinrank_ofList_le (rs : List R) : (Ideal.ofList rs).spanFinrank ≤ rs.length := by
  classical
  have he : Ideal.ofList rs = Ideal.span (rs.toFinset : Set R) := by simp [Ideal.ofList]
  rw [he]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite rs.toFinset.finite_toSet).trans
    (by rw [Set.ncard_coe_finset]; exact List.toFinset_card_le rs)

/-- Every system of generators of the maximal ideal of minimal possible
length in a regular local ring is a regular sequence. -/
lemma regular_generators_of_length (n : ℕ) {rs : List R} (len : rs.length = n)
    (hs : Ideal.ofList rs = maximalIdeal R) (hd : (n : WithBot ℕ∞) = ringKrullDim R) :
    IsRegular R rs := by
  classical
  induction n generalizing R with
  | zero =>
    rw [List.length_eq_zero_iff.mp len]
    exact IsRegular.nil R R
  | succ n ih =>
    cases rs with
    | nil => simp at len
    | cons x t =>
      have ht : t.length = n := by simpa using len
      have hR : IsRegularLocalRing R := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R (by
        rw [← hs, ← hd, ← len]
        exact_mod_cast spanFinrank_ofList_le (x :: t))
      have := regularLocal_isDomain (R := R)
      have hx0 : x ≠ 0 := by
        rintro rfl
        have hspan : Ideal.ofList t = maximalIdeal R := by simpa [Ideal.ofList_cons] using hs
        have hle := spanFinrank_ofList_le t
        rw [hspan, ht] at hle
        have hh : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ n := hd.trans_le
          ((IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm.trans_le (by exact_mod_cast hle))
        exact Nat.not_succ_le_self n (by exact_mod_cast hh)
      have hxm : x ∈ maximalIdeal R := hs ▸ Ideal.subset_span List.mem_cons_self
      have hx : IsSMulRegular R x := Module.Flat.isSMulRegular_of_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hx0)
      let I := x • (⊤ : Ideal R)
      let B := R ⧸ I
      let f := Ideal.Quotient.mk I
      have hI : I = Ideal.span {x} := by simp [I, ← Submodule.ideal_span_singleton_smul]
      have hIk : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Ideal.mem_span_singleton_self x)
      have : Nontrivial B := nontrivial_quotSMulTop_of_mem_maximalIdeal R hxm
      have : IsLocalRing B := .of_surjective' f Ideal.Quotient.mk_surjective
      have hm : Ideal.ofList (t.map f) = maximalIdeal B := by
        have h := congrArg (Ideal.map f) hs
        rw [Ideal.ofList_cons, Ideal.map_sup, Ideal.map_span, Set.image_singleton, hIk,
          Ideal.span_singleton_zero, bot_sup_eq, Ideal.map_ofList,
          map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective] at h
        exact h
      have hdim := ringKrullDim_quotSMulTop_succ_eq_ringKrullDim hx hxm
      change ringKrullDim B + 1 = _ at hdim
      have hb : (n : WithBot ℕ∞) = ringKrullDim B := by
        rw [← hd, Nat.cast_add_one] at hdim
        rw [← maximalIdeal_height_eq_ringKrullDim (R := B)] at hdim ⊢
        apply le_antisymm
        all_goals apply WithBot.coe_le_coe.mpr
        all_goals apply (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
        · exact_mod_cast hdim.ge
        · exact_mod_cast hdim.le
      have hr := ih (by simpa using ht : (t.map f).length = n) hm hb
      exact IsRegular.cons hx ((AddEquiv.refl B).isRegular_congr
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ _ ↦
          (algebraMap_smul B r _).symm)) |>.mpr hr)

omit [IsLocalRing R] [IsNoetherianRing R] in
lemma regularLocal_dim_le_height_add_quotient [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime] :
    ringKrullDim R ≤ (p.height : WithBot ℕ∞) + ringKrullDim (R ⧸ p) := by
  classical
  obtain ⟨s,hc,hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal R).fg_of_isNoetherianRing
  let t := s.toList
  have hspan : Ideal.ofList t = maximalIdeal R := by simpa [t, Ideal.ofList] using hs
  have hd : (t.length : WithBot ℕ∞) = ringKrullDim R := by
    simp [t, hc, IsRegularLocalRing.spanFinrank_maximalIdeal]
  rw [← hd]
  exact regular_length_le_height_add_dim _ rfl (regular_generators_of_length _ rfl hspan hd)
    (fun _ ha ↦ hspan ▸ Ideal.subset_span ha) p

private lemma dim_quotient_add_height_le (p : Ideal R) [p.IsPrime] :
    ringKrullDim (R ⧸ p) + (p.height : WithBot ℕ∞) ≤ ringKrullDim R := by
  let f := Ideal.Quotient.mk p
  let B := R ⧸ p
  have : IsLocalRing B := .of_surjective' f Ideal.Quotient.mk_surjective
  let m := maximalIdeal B
  obtain ⟨l,hl,hn⟩ := m.exists_ltSeries_length_eq_height
  let c := l.map (PrimeSpectrum.comap f) (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  obtain ⟨d,hd,hdn⟩ := p.exists_ltSeries_length_eq_height
  have hle : d.last ≤ c.head := by
    rw [hd]; change p ≤ l.head.asIdeal.comap f
    exact (Ideal.mk_ker (I := p)).symm.le.trans (Ideal.ker_le_comap _)
  have bound : ((d.length + c.length : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
    obtain hh | he := lt_or_eq_of_le hle
    · exact le_trans (by exact_mod_cast (show d.length + c.length ≤ (d.append c hh).length by simp))
        (Order.LTSeries.length_le_krullDim (d.append c hh))
    · simpa [ringKrullDim] using Order.LTSeries.length_le_krullDim (d.smash c he)
  rw [← maximalIdeal_height_eq_ringKrullDim (R := B), ← hn, ← hdn, add_comm]
  exact_mod_cast bound

omit [IsLocalRing R] [IsNoetherianRing R] in
lemma regularLocal_height_add_dim_quotient [IsRegularLocalRing R] (q : Ideal R) [q.IsPrime] :
    (q.height : WithBot ℕ∞) + ringKrullDim (R ⧸ q) = ringKrullDim R :=
  le_antisymm (by simpa only [add_comm] using dim_quotient_add_height_le q)
    (regularLocal_dim_le_height_add_quotient q)

omit [IsLocalRing R] [IsNoetherianRing R] in
lemma local_regular_sequence [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime] :
    let B := Localization.AtPrime p
    ∃ t : List B, IsRegular B t ∧ (∀ a ∈ t, a ∈ maximalIdeal B) ∧
      ringKrullDim B ≤ (t.length : WithBot ℕ∞) := by
  classical
  let B := Localization.AtPrime p
  obtain ⟨s,hc,hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal R).fg_of_isNoetherianRing
  let t := s.toList
  have hspan : Ideal.ofList t = maximalIdeal R := by simpa [t, Ideal.ofList] using hs
  have hd : (t.length : WithBot ℕ∞) = ringKrullDim R := by
    simp [t, hc, IsRegularLocalRing.spanFinrank_maximalIdeal]
  obtain ⟨u,hu,hm,hbound⟩ := regular_inside_prime _ rfl (regular_generators_of_length _ rfl hspan hd)
    (fun _ ha ↦ hspan ▸ Ideal.subset_span ha) p
  obtain ⟨hu',hm'⟩ := localize_regular_sequence p hu hm
  refine ⟨u.map (algebraMap R B), hu', hm', ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, List.length_map]
  rw [hd, add_comm] at hbound
  have h := (dim_quotient_add_height_le p).trans hbound
  have : IsLocalRing (R ⧸ p) := .of_surjective' _ (Ideal.Quotient.mk_surjective (I := p))
  rw [← maximalIdeal_height_eq_ringKrullDim (R := R ⧸ p), ← WithBot.coe_natCast,
      ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  exact_mod_cast (ENat.add_le_add_iff_left (Ideal.height_ne_top_of_isPrime (I := maximalIdeal (R ⧸ p)))).mp h

omit [IsLocalRing R] [IsNoetherianRing R] in
lemma local_dim_le_height_add_quotient [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime]
    (q : Ideal (Localization.AtPrime p)) [q.IsPrime] :
    ringKrullDim (Localization.AtPrime p) ≤ (q.height : WithBot ℕ∞) +
      ringKrullDim (Localization.AtPrime p ⧸ q) := by
  obtain ⟨t,ht,hm,hd⟩ := local_regular_sequence p
  exact hd.trans (regular_length_le_height_add_dim _ rfl ht hm q)
omit [IsLocalRing R] [IsNoetherianRing R] in
lemma height_component_le_add_equations [IsRegularLocalRing R] (q I : Ideal R) [q.IsPrime]
    {P : Ideal R} (hP : P ∈ (q ⊔ I).minimalPrimes) :
    P.height ≤ q.height + I.spanFinrank := by
  have := hP.isPrime
  let L := Localization.AtPrime P
  let f := algebraMap R L
  let J := q.map f
  let K := I.map f
  have hdis : Disjoint (P.primeCompl : Set R) (q : Set R) :=
    Set.disjoint_left.mpr fun _ hx hi ↦ hx ((show q ≤ P from le_sup_left.trans hP.le) hi)
  have : J.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl L q ‹q.IsPrime› hdis
  let g := Ideal.Quotient.mk J
  have : IsLocalRing (L ⧸ J) := .of_surjective' g Ideal.Quotient.mk_surjective
  have hm : maximalIdeal L ∈ (K ⊔ J).minimalPrimes := by
    change maximalIdeal L ∈ (I.map f ⊔ q.map f).minimalPrimes
    rw [sup_comm, ← Ideal.map_sup, IsLocalization.minimalPrimes_map P.primeCompl,
      Set.mem_preimage, IsLocalization.AtPrime.under_maximalIdeal L P]
    exact hP
  have hm' : maximalIdeal (L ⧸ J) ∈ (K.map g).minimalPrimes := by
    rw [Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective,
      ← map_maximalIdeal_of_surjective g Ideal.Quotient.mk_surjective]
    exact ⟨_, by rwa [Ideal.mk_ker], rfl⟩
  have hd := local_dim_le_height_add_quotient P J
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, ← maximalIdeal_height_eq_ringKrullDim (R := L ⧸ J),
    ← WithBot.coe_add, WithBot.coe_le_coe, show J.height = q.height from IsLocalization.height_map_of_disjoint _ _ hdis] at hd
  obtain ⟨s,hs,hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (K.map g).fg_of_isNoetherianRing
  rw [← hspan] at hm'
  have hb := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm'
  rw [hs] at hb
  apply hd.trans (add_le_add_right (hb.trans _) q.height)
  exact_mod_cast (Ideal.spanFinrank_map_le_of_fg g K.fg_of_isNoetherianRing).trans
    (Ideal.spanFinrank_map_le_of_fg f I.fg_of_isNoetherianRing)
end

lemma intersection_height_le_two [IsRegularLocalRing R] (a p : Ideal R)
    [a.IsPrime] [p.IsPrime] {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes)
    (hsmall : b.height ≤ 2) : b.height ≤ a.height + p.height := by
  have : IsDomain R := regularLocal_isDomain
  by_cases ha : a = ⊥
  · subst a
    have he : b = p := by simpa only [bot_sup_eq, Ideal.minimalPrimes_eq_subsingleton_self,
      Set.mem_singleton_iff] using hb
    subst b
    exact le_add_self
  by_cases hp : p = ⊥
  · subst p
    have he : b = a := by simpa only [sup_bot_eq, Ideal.minimalPrimes_eq_subsingleton_self,
      Set.mem_singleton_iff] using hb
    subst b
    exact le_self_add
  have h₁ : 1 ≤ a.height := Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr ha)
  have h₂ : 1 ≤ p.height := Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hp)
  exact hsmall.trans (add_le_add h₁ h₂)

/-- Lift three primes across a local going-down map, keeping the component
of the intersection and the three heights. -/
lemma lift_intersection_component [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.HasGoingDown R S] (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    ∃ (A P B : Ideal S), A.IsPrime ∧ P.IsPrime ∧ B ∈ (A ⊔ P).minimalPrimes ∧
      A.height = a.height ∧ P.height = p.height ∧ B.height = b.height := by
  let f := algebraMap R S
  have := hb.isPrime
  have hproper : b.map f ≠ ⊤ := ((Ideal.map_mono (le_maximalIdeal hb.isPrime.ne_top)).trans
    (map_maximalIdeal_le f)).trans_lt (maximalIdeal.isMaximal S).lt_top |>.ne
  obtain ⟨B, hB⟩ := Ideal.nonempty_minimalPrimes hproper
  have := hB.isPrime
  have hbB : b ≤ B.comap f := Ideal.map_le_iff_le_comap.mp hB.le
  obtain ⟨B', hle, hpr, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (p := b) (q := B.under R) B hbB
  have heq : B' = B := hle.antisymm (hB.2 ⟨hpr, Ideal.map_le_iff_le_comap.mpr hlo.over.le⟩ hle)
  subst B'
  have hu : B.comap f = b := hlo.over.symm
  obtain ⟨A, hA, hAB⟩ := Ideal.exists_minimalPrimes_le
    (Ideal.map_mono (le_sup_left.trans hb.le) |>.trans hB.le : a.map f ≤ B)
  obtain ⟨P, hP, hPB⟩ := Ideal.exists_minimalPrimes_le
    (Ideal.map_mono (le_sup_right.trans hb.le) |>.trans hB.le : p.map f ≤ B)
  refine ⟨A, P, B, hA.isPrime, hP.isPrime, ⟨⟨hB.isPrime, sup_le hAB hPB⟩, ?_⟩,
    height_of_minimal_over_extension _ hA, height_of_minimal_over_extension _ hP,
    height_of_minimal_over_extension _ hB⟩
  intro t ht htB
  have hct : a ⊔ p ≤ t.comap f := sup_le
    (Ideal.map_le_iff_le_comap.mp (hA.le.trans (le_sup_left.trans ht.2)))
    (Ideal.map_le_iff_le_comap.mp (hP.le.trans (le_sup_right.trans ht.2)))
  have htpr := ht.1
  have hbt := hb.2 ⟨Ideal.comap_isPrime f t, hct⟩ ((Ideal.comap_mono htB).trans_eq hu)
  exact hB.2 ⟨ht.1, Ideal.map_le_iff_le_comap.mpr hbt⟩ htB

lemma regular_completion [IsRegularLocalRing R] :
    IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) := by
  let T := AdicCompletion (maximalIdeal R) R
  have : IsNoetherianRing T := completion_noetherian _
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [AdicCompletion.spanFinrank_maximalIdeal_eq, IsRegularLocalRing.spanFinrank_maximalIdeal,
    ← maximalIdeal_height_eq_ringKrullDim (R := T), ← maximalIdeal_height_eq_ringKrullDim (R := R),
    AdicCompletion.maximalIdeal_eq_map, WithBot.coe_le_coe]
  exact height_le_height_extension _

/-- The height form of the closed-point intersection inequality. -/
def ClosedPointHeight (D : Type) [CommRing D] [IsLocalRing D] : Prop :=
  ∀ (a p : Ideal D) [a.IsPrime] [p.IsPrime],
    (a ⊔ p).radical = maximalIdeal D → (maximalIdeal D).height ≤ a.height + p.height

section
open MvPowerSeries

lemma flat_function_module (D ι : Type) [CommRing D] [IsNoetherianRing D] :
    Module.Flat D (ι → D) := by
  classical
  apply Module.Flat.of_forall_isTrivialRelation
  intro l f x hx
  let F : (Fin l → D) →ₗ[D] D := ∑ i, f i • LinearMap.proj i
  have hF (v : Fin l → D) : F v = ∑ i, f i * v i := by simp [F, smul_eq_mul]
  let v (k : ι) : LinearMap.ker F := ⟨fun i ↦ x i k, by
    rw [LinearMap.mem_ker, hF]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx k⟩
  obtain ⟨n, w, hw⟩ := Module.Finite.exists_fin (R := D) (M := LinearMap.ker F)
  have he (k : ι) : ∃ t : Fin n → D, v k = ∑ j, t j • w j := by
    have hm : v k ∈ Submodule.span D (Set.range w) := hw ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
    exact ⟨t, ht.symm⟩
  choose t ht using he
  refine ⟨n, fun i j ↦ (w j).val i, fun j k ↦ t k j, fun i ↦ funext fun k ↦ ?_, fun j ↦ ?_⟩
  · have H := congrArg (fun z : LinearMap.ker F ↦ z.val i) (ht k)
    simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using H
  · exact (hF (w j).val).symm.trans (w j).property

private def pack {σ B : Type} (f : (σ →₀ ℕ) → B) : MvPowerSeries σ B := f

@[simp] private lemma coeff_pack {σ B : Type} [CommRing B] (f : (σ →₀ ℕ) → B) (d : σ →₀ ℕ) :
    coeff d (pack f) = f d := rfl

lemma flat_map_powerSeries_coeff (k B : Type) [Field k] [CommRing B] [Algebra k B] (n : ℕ) :
    (MvPowerSeries.map (σ := Fin n) (algebraMap k B)).Flat := by
  classical
  let A := MvPowerSeries (Fin n) k
  let T := MvPowerSeries (Fin n) B
  let φ : A →+* T := MvPowerSeries.map (algebraMap k B)
  let : Algebra A T := φ.toAlgebra
  change Module.Flat A T
  let b := Module.Free.chooseBasis k B
  let ι := Module.Free.ChooseBasisIndex k B
  let u : B →ₗ[k] (ι → k) := Finsupp.lcoeFun.comp b.repr.toLinearMap
  have hu : Function.Injective u := DFunLike.coe_injective.comp b.repr.injective
  obtain ⟨v, hv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let U : T →ₗ[A] (ι → A) :=
    { toFun := fun z i ↦ pack fun d ↦ u (coeff d z) i
      map_add' := by intro x y; ext i d; simp
      map_smul' := by
        intro a z
        ext i d
        change coeff d (pack fun e ↦ u (coeff e (φ a * z)) i) =
          coeff d (a * pack fun e ↦ u (coeff e z) i)
        rw [coeff_pack, MvPowerSeries.coeff_mul d (φ a) z, MvPowerSeries.coeff_mul]
        simp only [map_sum, Finset.sum_apply, coeff_pack]
        apply Finset.sum_congr rfl
        intro e _
        rw [show coeff e.1 (φ a) = algebraMap k B (coeff e.1 a) from rfl, ← Algebra.smul_def]
        exact congrFun (u.map_smul (coeff e.1 a) (coeff e.2 z)) i }
  let V : (ι → A) →ₗ[A] T :=
    { toFun := fun z ↦ pack fun d ↦ v (fun i ↦ coeff d (z i))
      map_add' := by
        intro x y
        ext d
        simpa [Pi.add_def] using v.map_add (fun i ↦ coeff d (x i)) (fun i ↦ coeff d (y i))
      map_smul' := by
        intro a z
        ext d
        change v (fun i ↦ coeff d (a * z i)) = coeff d (φ a * pack fun e ↦ v (fun i ↦ coeff e (z i)))
        simp_rw [MvPowerSeries.coeff_mul d a (z _)]
        rw [MvPowerSeries.coeff_mul d (φ a) _]
        simp only [coeff_pack]
        let w (e : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) : ι → k :=
          coeff e.1 a • fun i ↦ coeff e.2 (z i)
        have hw : (fun i ↦ ∑ e ∈ Finset.HasAntidiagonal.antidiagonal d, coeff e.1 a * coeff e.2 (z i)) =
            ∑ e ∈ Finset.HasAntidiagonal.antidiagonal d, w e := by
          ext i
          simp [w, Finset.sum_apply, smul_eq_mul]
        rw [hw, map_sum]
        apply Finset.sum_congr rfl
        intro e _
        rw [show coeff e.1 (φ a) = algebraMap k B (coeff e.1 a) from rfl, ← Algebra.smul_def]
        exact v.map_smul (coeff e.1 a) _ }
  have := flat_function_module A ι
  apply Module.Flat.of_retract U V
  ext1 z
  apply MvPowerSeries.ext
  intro d
  exact LinearMap.congr_fun hv (coeff d z)
private def seriesFrom {σ B : Type} (f : (σ →₀ ℕ) → B) : MvPowerSeries σ B := f

lemma ker_map_quotient_powerSeries [IsNoetherianRing R] (σ : Type) (a : Ideal R) :
    RingHom.ker (map (σ := σ) (Ideal.Quotient.mk a)) = a.map C := by
  classical
  apply le_antisymm _ (Ideal.map_le_iff_le_comap.mpr ?_)
  · intro z hz
    obtain ⟨l,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := a)
    have hcoeff (d : σ →₀ ℕ) : coeff d z ∈ a := Ideal.Quotient.eq_zero_iff_mem.mp
      (show coeff d (map (Ideal.Quotient.mk a) z) = 0 by rw [(show map (Ideal.Quotient.mk a) z = 0 from hz)]; simp)
    have hrepr (d : σ →₀ ℕ) : ∃ t : Fin l → R, (⟨coeff d z,hcoeff d⟩ : a) = ∑ i, t i • v i := by
      have hh : (⟨coeff d z,hcoeff d⟩ : a) ∈ Submodule.span R (Set.range v) := hv ▸ Submodule.mem_top
      obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hh
      exact ⟨t,ht.symm⟩
    choose t ht using hrepr
    let w (i : Fin l) := seriesFrom fun d ↦ t d i
    have he : z = ∑ i, C (v i).val * w i := by
      ext d
      simp only [map_sum, coeff_C_mul]
      change coeff d z = ∑ i, (v i).val * t d i
      simpa [Submodule.coe_sum, smul_eq_mul, mul_comm, w, seriesFrom, coeff_apply] using congrArg Subtype.val (ht d)
    rw [he]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C (v i).property)
  · intro x hx
    change map (Ideal.Quotient.mk a) (C x) = 0
    rw [map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

private noncomputable def seriesFlip (σ : Type) (k : Type) [CommRing k] :
    MvPowerSeries σ (MvPowerSeries σ k) ≃+* MvPowerSeries σ (MvPowerSeries σ k) where
  toFun z := seriesFrom fun d ↦ seriesFrom fun e ↦ coeff d (coeff e z)
  invFun z := seriesFrom fun d ↦ seriesFrom fun e ↦ coeff d (coeff e z)
  left_inv z := rfl
  right_inv z := rfl
  map_add' _ _ := rfl
  map_mul' u v := by
    classical
    ext d e
    change coeff d (coeff e (u*v)) = coeff e (coeff d (_*_))
    rw [coeff_mul, coeff_mul, map_sum, map_sum]
    simp only [coeff_mul]
    exact Finset.sum_comm

private lemma seriesFlip_C (σ k : Type) [CommRing k] (x : MvPowerSeries σ k) :
    seriesFlip σ k (C x) = map (C : k →+* MvPowerSeries σ k) x := by
  classical
  ext d e
  change coeff d (coeff e (C x)) = coeff e (C (coeff d x))
  by_cases he : e = 0 <;> simp [coeff_C, he]

private lemma quotient_one_factor (k : Type) [CommRing k] [IsNoetherianRing k] (n : ℕ)
    (a : Ideal (MvPowerSeries (Fin n) k)) :
    let A := MvPowerSeries (Fin n) k
    let T := MvPowerSeries (Fin n) A
    ∃ F : T →+* MvPowerSeries (Fin n) (A ⧸ a), Function.Surjective F ∧
      RingHom.ker F = a.map C ∧ F.comp (map (C : k →+* A)) = map (algebraMap k (A ⧸ a)) := by
  let f := Ideal.Quotient.mk a
  refine ⟨map f, ?_, ker_map_quotient_powerSeries _ a, (map_comp ..).symm⟩
  intro z
  exact ⟨seriesFrom fun e ↦ Function.surjInv Ideal.Quotient.mk_surjective (z e),
    MvPowerSeries.ext fun _ ↦ Function.surjInv_eq Ideal.Quotient.mk_surjective _⟩

private lemma under_of_minimal_over_flat {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) (p : Ideal A) [p.IsPrime] {P : Ideal B}
    (hP : P ∈ (p.map f).minimalPrimes) : P.comap f = p := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  have := hP.isPrime
  obtain ⟨t,hle,ht,hover⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (p := p) (q := P.under A) P (Ideal.map_le_iff_le_comap.mp hP.le)
  have he : t = P := hle.antisymm (hP.2 ⟨ht, Ideal.map_le_iff_le_comap.mpr hover.over.le⟩ hle)
  exact he ▸ hover.over.symm

private lemma height_le_of_fiber_surjection {A D L : Type} [CommRing A] [CommRing D] [CommRing L]
    [IsNoetherianRing A] [IsNoetherianRing D] [Algebra A D]
    (a : Ideal A) [a.IsPrime] (Q : Ideal D) [Q.IsPrime] [Q.LiesOver a]
    (F : D →+* L) (hF : Function.Surjective F) (hk : RingHom.ker F = a.map (algebraMap A D)) :
    Q.height ≤ a.height + (Q.map F).height := by
  have h := Ideal.height_le_height_add_of_liesOver a Q
  change _ ≤ _ + (Q.map (Ideal.Quotient.mk (a.map (algebraMap A D)))).height at h
  rw [← hk] at h
  let e := RingHom.quotientKerEquivOfSurjective hF
  have he : F = e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker F)) :=
    RingHom.ext fun _ ↦ rfl
  calc
    Q.height ≤ a.height + (Q.map (Ideal.Quotient.mk (RingHom.ker F))).height := h
    _ = _ := by
      conv_rhs => rw [he, ← Ideal.map_map]
      exact congrArg (a.height + ·) (RingEquiv.height_map e _).symm

private lemma height_of_minimal_over_flat {A B : Type} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] (f : A →+* B) (hf : f.Flat)
    (p : Ideal A) [p.IsPrime] {P : Ideal B} (hP : P ∈ (p.map f).minimalPrimes) :
    P.height = p.height := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  exact height_of_minimal_over_extension p hP

set_option maxHeartbeats 1500000 in
lemma product_component_height_of_flat (k : Type) [CommRing k] [IsNoetherianRing k] (n : ℕ)
    (a p : Ideal (MvPowerSeries (Fin n) k)) [a.IsPrime] [p.IsPrime]
    (haFlat : (map (σ := Fin n) (algebraMap k (MvPowerSeries (Fin n) k ⧸ a))).Flat)
    (hpFlat : (map (σ := Fin n) (algebraMap k (MvPowerSeries (Fin n) k ⧸ p))).Flat)
    (Q : Ideal (MvPowerSeries (Fin n) (MvPowerSeries (Fin n) k)))
    (hQ : Q ∈ (a.map C ⊔ p.map (map (C : k →+* MvPowerSeries (Fin n) k))).minimalPrimes) :
    Q.height ≤ a.height + p.height := by
  let A := MvPowerSeries (Fin n) k
  let T := MvPowerSeries (Fin n) A
  let i : A →+* T := C
  let j : A →+* T := map (C : k →+* A)
  let E := seriesFlip (Fin n) k
  have he : E.toRingHom.comp i = j := RingHom.ext (seriesFlip_C _ _)
  have he' : E.symm.toRingHom.comp i = j := RingHom.ext (seriesFlip_C _ _)
  obtain ⟨F,hF,hFk,hFj⟩ := quotient_one_factor k n a
  obtain ⟨G,hG,hGk,hGj⟩ := quotient_one_factor k n p
  let H := G.comp E.toRingHom
  have hH : Function.Surjective H := hG.comp E.surjective
  have hHi : H.comp i = map (algebraMap k (A ⧸ p)) := by
    rw [show H.comp i = G.comp (E.toRingHom.comp i) from rfl, he]
    exact hGj
  have hHk : RingHom.ker H = p.map j := by
    rw [← RingHom.comap_ker, hGk]
    change (p.map i).comap E.toRingHom = _
    calc
      _ = (p.map i).map E.symm.toRingHom := (Ideal.map_comap_of_equiv E.symm).symm
      _ = _ := by rw [Ideal.map_map, he']
  have := hQ.isPrime
  have hmk : Q.map H ∈ (a.map (map (algebraMap k (A ⧸ p)))).minimalPrimes := by
    rw [← hHi, ← Ideal.map_map, Ideal.minimalPrimes_map_of_surjective hH, hHk]
    exact ⟨Q,hQ,rfl⟩
  have hc := under_of_minimal_over_flat _ hpFlat a hmk
  have hHK : RingHom.ker H ≤ Q := hHk ▸ le_sup_right.trans hQ.le
  rw [← hHi, ← Ideal.comap_comap, Ideal.comap_map_of_surjective H hH, ← RingHom.ker_eq_comap_bot,
    sup_eq_left.mpr hHK] at hc
  let : Algebra A T := i.toAlgebra
  have hl : @Ideal.LiesOver A _ T _ i.toAlgebra Q a := ⟨hc.symm⟩
  have hmf : Q.map F ∈ (p.map (map (algebraMap k (A ⧸ a)))).minimalPrimes := by
    rw [← hFj, ← Ideal.map_map, Ideal.minimalPrimes_map_of_surjective hF, hFk, sup_comm]
    exact ⟨Q,hQ,rfl⟩
  have hb := height_of_minimal_over_flat _ haFlat p hmf
  have Hle := @height_le_of_fiber_surjection A T _ _ _ _ _ _ i.toAlgebra a _ Q _ hl F hF hFk
  rwa [hb] at Hle


set_option maxHeartbeats 1500000 in
lemma product_component_height (k : Type) [Field k] (n : ℕ)
    (a p : Ideal (MvPowerSeries (Fin n) k)) [a.IsPrime] [p.IsPrime]
    (Q : Ideal (MvPowerSeries (Fin n) (MvPowerSeries (Fin n) k)))
    (hQ : Q ∈ (a.map C ⊔ p.map (map (C : k →+* MvPowerSeries (Fin n) k))).minimalPrimes) :
    Q.height ≤ a.height + p.height := by
  exact product_component_height_of_flat k n a p (flat_map_powerSeries_coeff k _ n)
    (flat_map_powerSeries_coeff k _ n) Q hQ

end

section
open IsLocalRing
variable {A T B : Type} [CommRing A] [CommRing T] [CommRing B]
lemma product_dimension_lower_bound [IsLocalRing A] [IsNoetherianRing A]
    [IsLocalRing T] [IsNoetherianRing T] [Nontrivial B] [Algebra A T] [Module.Flat A T]
    (g : T →+* B) (hg : Function.Surjective g)
    (hkill : (maximalIdeal A).map (algebraMap A T) ≤ RingHom.ker g)
    (p : Ideal A) [p.IsPrime] :
    ringKrullDim (A ⧸ p) + ringKrullDim B ≤ ringKrullDim (T ⧸ p.map (algebraMap A T)) := by
  let P := A ⧸ p
  let J := p.map (algebraMap A T)
  let U := T ⧸ J
  have hpJ : J ≤ RingHom.ker g := (Ideal.map_mono (le_maximalIdeal_of_isPrime p)).trans hkill
  let h := Ideal.Quotient.lift J g hpJ
  have hsur : Function.Surjective h := by
    intro b
    obtain ⟨t, rfl⟩ := hg b
    exact ⟨Ideal.Quotient.mk J t, rfl⟩
  have : Nontrivial U := hsur.nontrivial
  have : IsLocalRing U := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsLocalRing P := .of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  let F := (maximalIdeal P).map (algebraMap P U)
  have hFk : F ≤ RingHom.ker h := by
    dsimp only [F]
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective, Ideal.map_map]
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact hkill (Ideal.mem_map_of_mem (algebraMap A T) hx)
  let k := Ideal.Quotient.lift F h hFk
  have hk : Function.Surjective k := by
    intro b
    obtain ⟨u, rfl⟩ := hsur b
    exact ⟨Ideal.Quotient.mk F u, rfl⟩
  have : Nontrivial (U ⧸ F) := hk.nontrivial
  have : IsLocalRing (U ⧸ F) := .of_surjective' (Ideal.Quotient.mk F) Ideal.Quotient.mk_surjective
  have : Module.Flat P U := Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T p).toLinearEquiv
  have hloc : F ≤ maximalIdeal U := hFk.trans (le_maximalIdeal (RingHom.ker_ne_top h))
  have : (maximalIdeal U).LiesOver (maximalIdeal P) := ⟨(maximalIdeal.isMaximal P).eq_of_le
    ((maximalIdeal.isMaximal U).isPrime.comap (algebraMap P U)).ne_top (Ideal.map_le_iff_le_comap.mp hloc)⟩
  have hd := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal P) (maximalIdeal U)
  change _ = _ + ((maximalIdeal U).map (Ideal.Quotient.mk F)).height at hd
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at hd
  have hdim : ringKrullDim U = ringKrullDim P + ringKrullDim (U ⧸ F) := by
    simp only [← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_add]
    exact congrArg _ hd
  change _ ≤ ringKrullDim U
  rw [hdim]
  exact add_le_add_right (ringKrullDim_le_of_surjective k hk) _
end

section
open IsLocalRing

/-- The generator count on the diagonal in formal difference coordinates. -/
lemma spanFinrank_ker_constantCoeff (n : ℕ) :
    (RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := R))).spanFinrank ≤ n := by
  induction n with
  | zero =>
    have h : Function.Injective (MvPowerSeries.constantCoeff (σ := Fin 0) (R := R)) :=
      (MvPowerSeries.isEmptyEquiv (Fin 0) R).injective
    simp [ (RingHom.injective_iff_ker_eq_bot _).mp h ]
  | succ n ih =>
    let e := (MvPowerSeries.finSuccEquiv R n).toRingEquiv
    let c := MvPowerSeries.constantCoeff (σ := Fin n) (R := R)
    let d := PowerSeries.constantCoeff (R := MvPowerSeries (Fin n) R)
    have hcomp : (c.comp d).comp e.toRingHom = MvPowerSeries.constantCoeff := by
      ext1 z
      change MvPowerSeries.constantCoeff (PowerSeries.constantCoeff (MvPowerSeries.finSuccEquiv R n z)) = _
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.coeff_coeff_finSuccEquiv]
      simp
    let I := RingHom.ker (c.comp d)
    have him : I.map d = RingHom.ker c := by
      dsimp only [I]
      rw [← RingHom.comap_ker, Ideal.map_comap_of_surjective d PowerSeries.constantCoeff_surj]
    have hX : PowerSeries.X ∈ I := by
      change c (d PowerSeries.X) = 0
      simp [d]
    have hb := PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_X_mem hX
    change I.spanFinrank ≤ (I.map d).spanFinrank + 1 at hb
    rw [him] at hb
    rw [← hcomp, ← RingHom.comap_ker]
    have hmap := Ideal.spanFinrank_map_eq_of_ringEquiv e (I.comap e)
    rw [Ideal.map_comap_of_surjective _ e.surjective] at hmap
    exact hmap ▸ hb.trans (Nat.add_le_add_right ih 1)

/-- If imposing a surjective diagonal map makes the quotient zero dimensional,
its dimension before imposing the diagonal is bounded by the generator count. -/
lemma quotient_dim_le_diagonal [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing S]
    (g : R →+* S) (hg : Function.Surjective g) (J : Ideal R)
    (hJ : (J.map g).radical = maximalIdeal S) :
    ringKrullDim (R ⧸ J) ≤ (RingHom.ker g).spanFinrank := by
  have := IsLocalHom.of_surjective g hg
  have hj : J ≠ ⊤ := by
    rintro rfl
    rw [Ideal.map_top, Ideal.radical_top] at hJ
    exact (maximalIdeal.isMaximal S).ne_top hJ.symm
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hj
  let f := Ideal.Quotient.mk J
  have : IsLocalRing (R ⧸ J) := .of_surjective' f Ideal.Quotient.mk_surjective
  let K := RingHom.ker g
  have hr : (K ⊔ J).radical = maximalIdeal R := by
    change (RingHom.ker g ⊔ J).radical = _
    rw [RingHom.ker_eq_comap_bot, sup_comm, ← Ideal.comap_map_of_surjective g hg J, ← Ideal.comap_radical, hJ, maximalIdeal_comap]
  have hm : maximalIdeal R ∈ (K ⊔ J).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hr, Ideal.minimalPrimes_eq_subsingleton_self]
    rfl
  have hm' : maximalIdeal (R ⧸ J) ∈ (K.map f).minimalPrimes := by
    rw [Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective,
      ← map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective]
    exact ⟨_, by rwa [Ideal.mk_ker], rfl⟩
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (K.map f).fg_of_isNoetherianRing
  rw [← hspan] at hm'
  have hb := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm'
  rw [hs] at hb
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast hb.trans (Nat.cast_le.mpr (Ideal.spanFinrank_map_le_of_fg f K.fg_of_isNoetherianRing))

lemma formal_diagonal_dimension_bound [IsLocalRing R] [IsNoetherianRing R] (n : ℕ)
    (J : Ideal (MvPowerSeries (Fin n) R))
    (hJ : (J.map MvPowerSeries.constantCoeff).radical = maximalIdeal R) :
    ringKrullDim (MvPowerSeries (Fin n) R ⧸ J) ≤ n := by
  let g := MvPowerSeries.constantCoeff (σ := Fin n) (R := R)
  have hg : Function.Surjective g := fun r ↦ ⟨MvPowerSeries.C r, MvPowerSeries.constantCoeff_C _⟩
  apply (quotient_dim_le_diagonal g hg J hJ).trans
  exact_mod_cast spanFinrank_ker_constantCoeff (R := R) n
section
open MvPowerSeries MvPowerSeries.WithPiTopology

private lemma eval_variable {K S : Type} [CommRing K] [UniformSpace K] [IsUniformAddGroup K]
    [IsTopologicalRing K] [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [CompleteSpace S] [T2Space S] [IsLinearTopology S S] [IsTopologicalRing S]
    [Algebra K S] [ContinuousSMul K S] {σ : Type} {v : σ → S} (hv : HasEval v) (i : σ) :
    aeval (R := K) hv (X i) = v i := by
  rw [← MvPolynomial.coe_X, aeval_coe, MvPolynomial.aeval_X]

private lemma series_ext {K S : Type} [CommRing K] [UniformSpace K] [IsUniformAddGroup K]
    [IsTopologicalRing K] [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [CompleteSpace S] [T2Space S] [IsLinearTopology S S] [IsTopologicalRing S]
    [Algebra K S] [ContinuousSMul K S] {σ : Type} (F G : MvPowerSeries σ K →ₐ[K] S)
    (hF : Continuous F) (hG : Continuous G) (hX : ∀ i, F (X i) = G (X i)) : F = G := by
  rw [← aeval_unique hF, ← aeval_unique hG]
  congr 1
  exact funext hX

lemma formal_diagonal_coordinates (k : Type) [CommRing k] (n : ℕ) :
    let A := MvPowerSeries (Fin n) k
    let T := MvPowerSeries (Fin n) A
    ∃ E : T ≃+* T, E.toRingHom.comp C = C ∧
      (constantCoeff.comp E.toRingHom).comp (map (C : k →+* A)) = RingHom.id A := by
  let : UniformSpace k := ⊥
  let A := MvPowerSeries (Fin n) k
  let T := MvPowerSeries (Fin n) A
  let : Algebra A T := MvPowerSeries.instAlgebra
  let c (i : Fin n) : T := C (X i)
  let u (i : Fin n) : T := c i + X i
  let v (i : Fin n) : T := -c i + X i
  have hc : HasEval c := HasEval.X.map continuous_C
  have hu : HasEval u := hc.add HasEval.X
  have hv : HasEval v := by
    have H := hc.mul_left (fun _ ↦ (-1 : T))
    apply (show ((fun _ ↦ (-1 : T)) * c + X) = v from funext fun i ↦
      congrArg (· + X i) (neg_one_mul (c i))) ▸ H.add HasEval.X
  let U := aeval (R := A) hu
  let V := aeval (R := A) hv
  have hU : Continuous U := continuous_aeval _
  have hV : Continuous V := continuous_aeval _
  have hUc (i : Fin n) : U (c i) = c i := U.commutes _
  have hVc (i : Fin n) : V (c i) = c i := V.commutes _
  let E : T ≃ₐ[A] T := AlgEquiv.ofAlgHom U V (series_ext _ _ (hU.comp hV) continuous_id fun i ↦ by
    change U (V (X i)) = X i
    rw [show V (X i) = v i from eval_variable hv i]
    simp [v, hUc, U, eval_variable, u]) (series_ext _ _ (hV.comp hU) continuous_id fun i ↦ by
    change V (U (X i)) = X i
    rw [show U (X i) = u i from eval_variable hu i]
    simp [u, hVc, V, eval_variable, v])
  let cc := constantCoeff (R := A) (σ := Fin n)
  let g := cc.comp E.toRingHom
  have hg (i : Fin n) : g (X i) = (X i : A) := by
    change cc (U (X i)) = _
    rw [show U (X i) = u i from eval_variable hu i]
    simp [cc, u, c]
  have hgc (x : A) : g (C x) = x := by
    change cc (U (C x)) = _
    rw [show U (C x) = C x from U.commutes x]
    exact constantCoeff_C x
  let m := MvPowerSeries.map (σ := Fin n) (C : k →+* A)
  let d : A →ₐ[k] A :=
    { toRingHom := g.comp m
      commutes' := fun r ↦ by
        change g (m (C r)) = _
        rw [show m (C r) = C (C r) from MvPowerSeries.map_C .., hgc]
        rfl }
  have hcont : Continuous m := continuous_pi fun i ↦ continuous_C.comp (continuous_coeff k i)
  have hd : d = AlgHom.id k A := series_ext _ _ (((continuous_constantCoeff A).comp hU).comp hcont)
    continuous_id (fun i ↦ by
      change g (m (X i)) = X i
      rw [show m (X i) = X i from map_X _ i, hg])
  exact ⟨E.toRingEquiv, RingHom.ext fun x ↦ E.commutes x, congrArg AlgHom.toRingHom hd⟩

lemma formal_diagonal_map (k : Type) [CommRing k] (n : ℕ) :
    let A := MvPowerSeries (Fin n) k
    let T := MvPowerSeries (Fin n) A
    ∃ g : T →+* A, g.comp C = RingHom.id A ∧ g.comp (map (C : k →+* A)) = RingHom.id A ∧
      (RingHom.ker g).spanFinrank ≤ n := by
  let A := MvPowerSeries (Fin n) k
  obtain ⟨E,hC,hd⟩ := formal_diagonal_coordinates k n
  let cc := constantCoeff (R:=A) (σ:=Fin n)
  let g := cc.comp E.toRingHom
  refine ⟨g,RingHom.ext (fun x ↦ (congrArg cc (DFunLike.congr_fun hC x)).trans (constantCoeff_C x)),hd,?_⟩
  have hM := Ideal.spanFinrank_map_eq_of_ringEquiv E (RingHom.ker g)
  have hm : (RingHom.ker g).map E = RingHom.ker cc := by
    change ((RingHom.ker cc).comap E.toRingHom).map E.toRingHom = _
    exact Ideal.map_comap_of_surjective E.toRingHom E.surjective _
  rw [hm] at hM
  exact hM ▸ spanFinrank_ker_constantCoeff n
end
end

section
open IsLocalRing MvPowerSeries

set_option maxHeartbeats 1500000 in
/-- The closed-point dimension inequality for a power series ring over a field. -/
lemma serre_dimension_powerSeries (k : Type) [Field k] (n : ℕ)
    (a p : Ideal (MvPowerSeries (Fin n) k)) [a.IsPrime] [p.IsPrime]
    (hr : (a ⊔ p).radical = maximalIdeal _) :
    ringKrullDim (MvPowerSeries (Fin n) k ⧸ a) + ringKrullDim (MvPowerSeries (Fin n) k ⧸ p) ≤ n := by
  let A := MvPowerSeries (Fin n) k
  let T := MvPowerSeries (Fin n) A
  let B := A ⧸ a
  let L := MvPowerSeries (Fin n) B
  let qa := Ideal.Quotient.mk a
  let i : A →+* T := C
  let j : A →+* T := map (C : k →+* A)
  let J := a.map i ⊔ p.map j
  obtain ⟨g, hi, hj, hker⟩ := formal_diagonal_map k n
  have hg : Function.Surjective g := fun x ↦ ⟨i x, DFunLike.congr_fun hi x⟩
  have hJ : (J.map g).radical = maximalIdeal A := by
    change ((a.map C ⊔ p.map (map (C : k →+* A))).map g).radical = _
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map, hi, hj, Ideal.map_id, Ideal.map_id, hr]
  have hdim := quotient_dim_le_diagonal g hg J hJ
  let φ : A →+* L := map (algebraMap k B)
  let f : T →+* L := map qa
  have hf : Function.Surjective f := by
    intro z
    use (fun e ↦ Function.surjInv Ideal.Quotient.mk_surjective (z e) : T)
    exact MvPowerSeries.ext fun d ↦ Function.surjInv_eq Ideal.Quotient.mk_surjective _
  have hfi : f.comp i = C.comp qa := RingHom.ext fun x ↦ MvPowerSeries.map_C qa x
  have hfj : f.comp j = φ := (map_comp ..).symm
  have heq : J.map f = p.map φ := by
    change (a.map i ⊔ p.map j).map f = _
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map, hfi, hfj, ← Ideal.map_map,
      Ideal.map_quotient_self, Ideal.map_bot, bot_sup_eq]
  let F : T ⧸ J →+* L ⧸ p.map φ := Ideal.quotientMap (p.map φ) f (Ideal.map_le_iff_le_comap.mp heq.le)
  have hF : Function.Surjective F := Ideal.quotientMap_surjective hf
  have hle := ringKrullDim_le_of_surjective (R := T ⧸ J) (S := L ⧸ p.map φ) F hF
  let : Algebra A L := φ.toAlgebra
  have hφ : φ.Flat := flat_map_powerSeries_coeff k B n
  have hflat : @Module.Flat A L _ _ φ.toAlgebra.toModule := hφ
  have : IsLocalRing B := .of_surjective' qa Ideal.Quotient.mk_surjective
  let cc := constantCoeff (R := B) (σ := Fin n)
  have hcs : Function.Surjective cc := fun b ↦ ⟨C b, constantCoeff_C b⟩
  have hc : (maximalIdeal A).map (algebraMap A L) ≤ RingHom.ker cc := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have cs : Function.Surjective (constantCoeff (σ := Fin n) (R := k)) :=
      fun r ↦ ⟨C r, constantCoeff_C r⟩
    have := IsLocalHom.of_surjective _ cs
    rw [← maximalIdeal_comap (constantCoeff (σ := Fin n) (R := k)), maximalIdeal_eq_bot, Ideal.mem_comap,
      Ideal.mem_bot] at hx
    change algebraMap k B (constantCoeff x) = 0
    rw [hx, map_zero]
  have hlow := @product_dimension_lower_bound A L B _ _ _ _ _ _ _ _ φ.toAlgebra hflat cc hcs hc p _
  rw [add_comm]
  exact (hlow.trans hle).trans (hdim.trans (by exact_mod_cast hker))
end

section
open IsLocalRing

lemma closedPointHeight_of_equiv [IsLocalRing R] [IsLocalRing S]
    (e : R ≃+* S) (H : ClosedPointHeight S) : ClosedPointHeight R := by
  intro a p ha hp hr
  have : (a.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have : (p.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have hm : (maximalIdeal R).map e = maximalIdeal S := map_maximalIdeal_of_surjective e.toRingHom e.surjective
  have hrad : ((a.map e) ⊔ (p.map e)).radical = maximalIdeal S := by
    apply (maximalIdeal.isMaximal S).isPrime.radical_le_iff.mpr (sup_le
      ((Ideal.map_mono (le_maximalIdeal ha.ne_top)).trans hm.le)
      ((Ideal.map_mono (le_maximalIdeal hp.ne_top)).trans hm.le)) |>.antisymm
    rw [← hm, ← hr, ← Ideal.map_sup]
    exact Ideal.map_radical_le _
  simpa only [← hm, RingEquiv.height_map] using H (a.map e) (p.map e) hrad

/-- Only the dimension-to-height direction of the codimension formula is
needed to convert the power series dimension inequality into the requested bound. -/
lemma closedPointHeight_powerSeries (k : Type) [Field k] (n : ℕ)
    (hcodim : ∀ (q : Ideal (MvPowerSeries (Fin n) k)) [q.IsPrime],
      (n : WithBot ℕ∞) ≤ (q.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) k ⧸ q)) :
    ClosedPointHeight (MvPowerSeries (Fin n) k) := by
  intro a p ha hp hr
  let A := MvPowerSeries (Fin n) k
  have : IsLocalRing (A ⧸ a) := .of_surjective' _ (Ideal.Quotient.mk_surjective (I := a))
  have : IsLocalRing (A ⧸ p) := .of_surjective' _ (Ideal.Quotient.mk_surjective (I := p))
  let da := (maximalIdeal (A ⧸ a)).height
  let dp := (maximalIdeal (A ⧸ p)).height
  have hq (q : Ideal A) [q.IsPrime] [IsLocalRing (A ⧸ q)] :
      (n : ℕ∞) ≤ q.height + (maximalIdeal (A ⧸ q)).height := by
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add, maximalIdeal_height_eq_ringKrullDim]
    exact hcodim q
  have hd : da + dp ≤ (n : ℕ∞) := by
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add]
    simpa only [da, dp, maximalIdeal_height_eq_ringKrullDim, WithBot.coe_natCast] using serre_dimension_powerSeries k n a p hr
  have hnum : (n : ℕ∞) ≤ a.height + p.height := by
    apply (ENat.add_le_add_iff_left (ENat.natCast_ne_top n)).mp
    calc
      (n : ℕ∞) + n ≤ (a.height + da) + (p.height + dp) := add_le_add (hq a) (hq p)
      _ = (da + dp) + (a.height + p.height) := by ac_rfl
      _ ≤ _ := add_le_add_left hd _
  let f := MvPowerSeries.constantCoeff (σ := Fin n) (R := k)
  have hs : Function.Surjective f := fun r ↦ ⟨MvPowerSeries.C r, MvPowerSeries.constantCoeff_C r⟩
  have := IsLocalHom.of_surjective f hs
  have hker : RingHom.ker f = maximalIdeal A := by
    rw [RingHom.ker_eq_comap_bot, ← maximalIdeal_eq_bot (R := k)]
    exact maximalIdeal_comap f
  apply ((maximalIdeal A).height_le_spanFinrank (maximalIdeal.isMaximal A).ne_top).trans
  apply le_trans _ hnum
  exact_mod_cast hker ▸ spanFinrank_ker_constantCoeff (R := k) n

def HasPowerSeriesCodimensionModel (R : Type) [CommRing R] : Prop :=
  ∃ (k : Type) (_ : Field k) (n : ℕ) (_ : R ≃+* MvPowerSeries (Fin n) k),
    ∀ (q : Ideal (MvPowerSeries (Fin n) k)) [q.IsPrime],
      (n : WithBot ℕ∞) ≤ (q.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) k ⧸ q)

lemma dim_powerSeries_field (k : Type) [Field k] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) k) = n := by
  induction n with
  | zero => rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) k).toRingEquiv]; simp
  | succ n ih =>
    let B := MvPowerSeries (Fin n) k
    let c := PowerSeries.constantCoeff (R := B)
    have hker : Ideal.span {(PowerSeries.X : PowerSeries B)} = RingHom.ker c := by
      ext x; exact Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff
    have hx : (PowerSeries.X : PowerSeries B) ∈ maximalIdeal _ :=
      fun h ↦ not_isUnit_zero (M₀ := B) (by simpa [c] using h.map c)
    have hd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
      (x := (PowerSeries.X : PowerSeries B)) PowerSeries.X_mul_injective hx
    rw [hker, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (f := c) PowerSeries.constantCoeff_surj)] at hd
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv k n).toRingEquiv,
      ← hd, show ringKrullDim B = n from ih, Nat.cast_add_one]

open MvPowerSeries in
lemma dim_le_powerSeries_dim (R : Type) [CommRing R] (n : ℕ) :
    ringKrullDim R + n ≤ ringKrullDim (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero => rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv]; simp
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv R n).toRingEquiv, Nat.cast_add_one, ← add_assoc]
    exact (add_le_add_left ih 1).trans ringKrullDim_succ_le_ringKrullDim_powerseries

open MvPowerSeries in
set_option maxHeartbeats 1500000 in
/-- The diagonal bounds every component of an intersection, including
components away from the closed point and over finite coefficient fields. -/
lemma intersection_height_series_of_flat (k : Type) [CommRing k] [IsRegularLocalRing k] (n : ℕ)
    (a p : Ideal (MvPowerSeries (Fin n) k)) [a.IsPrime] [p.IsPrime]
    (haFlat : (map (σ := Fin n) (algebraMap k (MvPowerSeries (Fin n) k ⧸ a))).Flat)
    (hpFlat : (map (σ := Fin n) (algebraMap k (MvPowerSeries (Fin n) k ⧸ p))).Flat)
    {b : Ideal (MvPowerSeries (Fin n) k)} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    b.height ≤ a.height + p.height := by
  let A := MvPowerSeries (Fin n) k
  let D := MvPowerSeries (Fin n) A
  have : IsRegularLocalRing A := mvPowerSeries_regular n
  have : IsRegularLocalRing D := mvPowerSeries_regular n
  let i : A →+* D := C
  let j : A →+* D := map (C : k →+* A)
  let J := a.map i ⊔ p.map j
  obtain ⟨g,hi,hj,hker⟩ := formal_diagonal_map k n
  have hg : Function.Surjective g := fun x ↦ ⟨i x, DFunLike.congr_fun hi x⟩
  let P := b.comap g
  have := hb.isPrime
  have : P.IsPrime := Ideal.comap_isPrime g _
  have hJ : J.map g = a ⊔ p := by
    change (a.map i ⊔ p.map j).map g = _
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map, hi, hj, Ideal.map_id, Ideal.map_id]
  have hmin : P ∈ (J ⊔ RingHom.ker g).minimalPrimes := by
    have H := Ideal.minimalPrimes_comap_of_surjective hg (hJ ▸ hb : b ∈ (J.map g).minimalPrimes)
    rwa [Ideal.comap_map_of_surjective g hg, ← RingHom.ker_eq_comap_bot] at H
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hmin.le : J ≤ P)
  have := hQ.isPrime
  have hmin' : P ∈ (Q ⊔ RingHom.ker g).minimalPrimes :=
    ⟨⟨inferInstance, sup_le hQP (le_sup_right.trans hmin.le)⟩, fun t ht hle ↦
      hmin.2 ⟨ht.1, (sup_le_sup_right hQ.le _).trans ht.2⟩ hle⟩
  have hPu := height_component_le_add_equations Q _ hmin'
  have hupper : P.height ≤ (a.height + p.height) + n := hPu.trans
    (add_le_add (product_component_height_of_flat k n a p haFlat hpFlat Q hQ) (Nat.cast_le.mpr hker))
  let F := (Ideal.Quotient.mk b).comp g
  have hF : Function.Surjective F := Ideal.Quotient.mk_surjective.comp hg
  have hFk : RingHom.ker F = P := by rw [← RingHom.comap_ker, Ideal.mk_ker]
  have he : ringKrullDim (D ⧸ P) = ringKrullDim (A ⧸ b) := by
    rw [← hFk]; exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hF)
  have hlow := regularLocal_dim_le_height_add_quotient P
  rw [he] at hlow
  have hD := dim_le_powerSeries_dim A n
  let m := (maximalIdeal A).height
  have hA : ringKrullDim A = (m : WithBot ℕ∞) := maximalIdeal_height_eq_ringKrullDim.symm
  rw [hA] at hD
  have hDb := dim_quotient_add_height_le b
  rw [hA] at hDb
  have : IsLocalRing (A ⧸ b) := .of_surjective' _ (Ideal.Quotient.mk_surjective (I := b))
  let d := (maximalIdeal (A ⧸ b)).height
  have hd : (d : WithBot ℕ∞) = ringKrullDim (A ⧸ b) := maximalIdeal_height_eq_ringKrullDim
  have h1 : m + n ≤ P.height + d := by
    have H := hD.trans hlow
    rw [← hd] at H
    exact_mod_cast H
  have h2 : d + b.height ≤ m := by rw [← hd] at hDb; exact_mod_cast hDb
  have h3 : n + b.height ≤ P.height := by
    apply (ENat.add_le_add_iff_right (Ideal.height_ne_top_of_isPrime (I := maximalIdeal (A ⧸ b)))).mp
    calc
      (n : ℕ∞) + b.height + d = n + (d + b.height) := by ac_rfl
      _ ≤ m + n := by simpa [add_comm] using add_le_add_right h2 (n : ℕ∞)
      _ ≤ P.height + d := h1
  apply (ENat.add_le_add_iff_left (ENat.natCast_ne_top n)).mp
  simpa only [add_comm (a.height + p.height) (n : ℕ∞)] using h3.trans hupper

open MvPowerSeries in
set_option maxHeartbeats 1500000 in
/-- The diagonal bounds every component of an intersection, including
components away from the closed point and over finite coefficient fields. -/
lemma intersection_height_field_powerSeries (k : Type) [Field k] (n : ℕ)
    (a p : Ideal (MvPowerSeries (Fin n) k)) [a.IsPrime] [p.IsPrime]
    {b : Ideal (MvPowerSeries (Fin n) k)} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    b.height ≤ a.height + p.height := by
  exact intersection_height_series_of_flat k n a p (flat_map_powerSeries_coeff k _ n)
    (flat_map_powerSeries_coeff k _ n) hb

lemma powerSeries_codimension (k : Type) [Field k] (n : ℕ)
    (q : Ideal (MvPowerSeries (Fin n) k)) [q.IsPrime] :
    (n : WithBot ℕ∞) ≤ (q.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) k ⧸ q) := by
  have := mvPowerSeries_regular (R := k) n
  rw [← dim_powerSeries_field k n]
  exact regularLocal_dim_le_height_add_quotient q

lemma closedPointHeight_field_powerSeries (k : Type) [Field k] (n : ℕ) :
    ClosedPointHeight (MvPowerSeries (Fin n) k) :=
  closedPointHeight_powerSeries k n (powerSeries_codimension k n)

lemma powerSeriesEquiv_of_coefficient_field [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (k : Type) [Field k] (f : k →+* R)
    (hs : Function.Surjective ((residue R).comp f)) : ∃ n : ℕ, Nonempty (R ≃+* MvPowerSeries (Fin n) k) := by
  classical
  let m := maximalIdeal R
  obtain ⟨s,hc,hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank m.fg_of_isNoetherianRing
  let A := MvPowerSeries (Fin s.card) k
  obtain ⟨g,hg,_⟩ := variables_completion_surjection_of_generators f m s hspan hs
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (Fin s.card) k
  let d := (AdicCompletion.ofAlgEquiv m).symm
  let F : A →+* R := d.toRingHom.comp (g.comp e.toRingHom)
  have hF : Function.Surjective F := d.surjective.comp (hg.comp e.surjective)
  have hr : ringKrullDim R = s.card := by rw [hc, IsRegularLocalRing.spanFinrank_maximalIdeal]
  have hi : Function.Injective F := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply eq_bot_iff.mpr
    intro x hx
    by_contra hn
    have hne : x ≠ 0 := hn
    have hd := ringKrullDim_succ_le_of_surjective F hF (mem_nonZeroDivisors_of_ne_zero hne) hx
    rw [hr, show ringKrullDim A = s.card from dim_powerSeries_field k s.card] at hd
    exact Nat.not_succ_le_self s.card (by exact_mod_cast hd)
  exact ⟨s.card, ⟨(RingEquiv.ofBijective F ⟨hi,hF⟩).symm⟩⟩

lemma powerSeriesModel_of_coefficient_field [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (k : Type) [Field k] (f : k →+* R)
    (hs : Function.Surjective ((residue R).comp f)) : HasPowerSeriesCodimensionModel R := by
  obtain ⟨n,⟨e⟩⟩ := powerSeriesEquiv_of_coefficient_field k f hs
  exact ⟨k, _, n, e, powerSeries_codimension k n⟩

lemma powerSeriesModel_of_formallySmooth_residue [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (K : Type) [Field K] [Algebra K R]
    [Algebra.FormallySmooth K (R ⧸ maximalIdeal R)] : HasPowerSeriesCodimensionModel R := by
  let k := R ⧸ maximalIdeal R
  let : Field k := Ideal.Quotient.field _
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal R) (AlgHom.id K k)
  exact powerSeriesModel_of_coefficient_field k f.toRingHom fun x ↦ ⟨x, DFunLike.congr_fun hf x⟩


lemma formallySmooth_charZero (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨ι,v,hv⟩ := exists_isTranscendenceBasis' K L
  have := hv.isAlgebraic_field
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hv.1

private lemma ratMap_of_charZero_residue [IsLocalRing R] [CharZero (ResidueField R)] :
    Nonempty (ℚ →+* R) := by
  let f := Int.castRingHom R
  have hu (z : nonZeroDivisors ℤ) : IsUnit (f z) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    change residue R (z.val : R) ≠ 0
    rw [map_intCast]
    exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero z.2)
  exact ⟨IsLocalization.lift hu⟩

lemma coefficient_field_of_charZero_residue [IsLocalRing R] [CharZero (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] :
    ∃ f : ResidueField R →+* R, (residue R).comp f = RingHom.id _ := by
  let k := R ⧸ maximalIdeal R
  let : Field k := Ideal.Quotient.field _
  obtain ⟨a⟩ := ratMap_of_charZero_residue (R := R)
  let := a.toAlgebra
  have := formallySmooth_charZero ℚ k
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal R) (AlgHom.id ℚ k)
  exact ⟨g.toRingHom, RingHom.ext fun x ↦ DFunLike.congr_fun hg x⟩
private lemma perfect_coefficient_lift [IsLocalRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    [CharP (R ⧸ maximalIdeal R) p] [IsAdicComplete (maximalIdeal R) R]
    (k : Type) [Field k] [CharP k p] [PerfectRing k p] (f : k →+* R ⧸ maximalIdeal R) :
    ∃! g : k →+* R, (Ideal.Quotient.mk (maximalIdeal R)).comp g = f := by
  let m := maximalIdeal R
  let K := R ⧸ m
  let u := Perfection.map p (Ideal.Quotient.mk m)
  let e := RingEquiv.ofBijective u (Perfection.quotientMulEquiv p m).bijective
  let j := Perfection.lift p k K f
  let g := (Perfection.coeff R p 0).comp (e.symm.toRingHom.comp j)
  refine ⟨g, RingHom.ext (fun x ↦ ?_), fun g' hg' ↦ ?_⟩
  · change Ideal.Quotient.mk m (Perfection.coeff R p 0 (e.symm (j x))) = f x
    rw [← Perfection.coeff_map p (Ideal.Quotient.mk m)]
    change Perfection.coeff K p 0 (e (e.symm (j x))) = f x
    rw [e.apply_symm_apply]; rfl
  · let j' := Perfection.lift p k R g'
    have h : e.toRingHom.comp j' = j := by
      apply Perfection.hom_ext
      intro x
      exact DFunLike.congr_fun hg' x
    exact RingHom.ext fun x ↦ congrArg (Perfection.coeff R p 0) (e.injective
      (show e (j' x) = e (e.symm (j x)) by rw [e.apply_symm_apply]; exact DFunLike.congr_fun h x))

lemma coefficient_field_of_perfect_residue [IsLocalRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    [CharP (R ⧸ maximalIdeal R) p] [PerfectRing (R ⧸ maximalIdeal R) p]
    [IsAdicComplete (maximalIdeal R) R] :
    ∃ f : ResidueField R →+* R, (residue R).comp f = RingHom.id _ := by
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  obtain ⟨g,hg,_⟩ := perfect_coefficient_lift (R := R) p (R ⧸ maximalIdeal R) (RingHom.id _)
  exact ⟨g,hg⟩

lemma closedPointHeight_of_coefficient_field [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (k : Type) [Field k] (f : k →+* R) (hs : Function.Surjective ((residue R).comp f)) :
    ClosedPointHeight R := by
  obtain ⟨K, _, n, e, _⟩ := powerSeriesModel_of_coefficient_field k f hs
  exact closedPointHeight_of_equiv e (closedPointHeight_field_powerSeries K n)

lemma closedPointHeight_of_charZero_residue [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [CharZero (ResidueField R)] : ClosedPointHeight R := by
  obtain ⟨f,hf⟩ := coefficient_field_of_charZero_residue (R := R)
  exact closedPointHeight_of_coefficient_field _ f (fun x ↦ ⟨x, DFunLike.congr_fun hf x⟩)

end

/-- At the closed point the maximal ideal extends to the maximal ideal of the
completion, so choosing formal branches preserves the primary intersection. -/
lemma closedPointHeight_of_completion [IsNoetherianRing R] [IsLocalRing R]
    (H : ClosedPointHeight (AdicCompletion (maximalIdeal R) R)) : ClosedPointHeight R := by
  intro a p ha hp heq
  let T := AdicCompletion (maximalIdeal R) R
  let f := algebraMap R T
  have : IsNoetherianRing T := completion_noetherian _
  have hm : (maximalIdeal R).map f = maximalIdeal T := AdicCompletion.maximalIdeal_eq_map.symm
  have hma : a.map f ≤ maximalIdeal T :=
    (Ideal.map_mono (le_maximalIdeal ha.ne_top)).trans hm.le
  have hmp : p.map f ≤ maximalIdeal T :=
    (Ideal.map_mono (le_maximalIdeal hp.ne_top)).trans hm.le
  obtain ⟨A, hA, hAm⟩ := Ideal.exists_minimalPrimes_le hma
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le hmp
  have := hA.isPrime
  have := hP.isPrime
  have hrad : (A ⊔ P).radical = maximalIdeal T := by
    refine le_antisymm ((maximalIdeal.isMaximal T).isPrime.radical_le_iff.mpr (sup_le hAm hPm)) ?_
    rw [← hm, ← congrArg (Ideal.map f) heq]
    apply (Ideal.map_radical_le f).trans
    apply Ideal.radical_mono
    rw [Ideal.map_sup]
    exact sup_le_sup hA.le hP.le
  have h := H A P hrad
  rw [height_of_minimal_over_extension _ hA, height_of_minimal_over_extension _ hP] at h
  exact (height_le_height_extension (S := T) _).trans (hm ▸ h)

/-- Localize at the chosen component.  This transport of the inequality
uses no regularity or catenarity assertion about the localization. -/
lemma intersection_height_atPrime
    (a p : Ideal R) [a.IsPrime] [p.IsPrime] {b : Ideal R}
    (hb : b ∈ (a ⊔ p).minimalPrimes)
    (H : letI := hb.isPrime
         let L := Localization.AtPrime b
         let f := algebraMap R L
         (a.map f).IsPrime → (p.map f).IsPrime →
           ((a.map f) ⊔ (p.map f)).radical = maximalIdeal L →
           (maximalIdeal L).height ≤ (a.map f).height + (p.map f).height) :
    b.height ≤ a.height + p.height := by
  have := hb.isPrime
  let L := Localization.AtPrime b
  let f := algebraMap R L
  have hdis (i : Ideal R) (h : i ≤ b) : Disjoint (b.primeCompl : Set R) (i : Set R) :=
    Set.disjoint_left.mpr fun _ hx hi ↦ hx (h hi)
  have da := hdis a (le_sup_left.trans hb.le)
  have dp := hdis p (le_sup_right.trans hb.le)
  have : (a.map f).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint b.primeCompl L a ‹a.IsPrime› da
  have : (p.map f).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint b.primeCompl L p ‹p.IsPrime› dp
  have hr := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes L b (a ⊔ p) hb
  rw [Ideal.map_sup, IsLocalization.AtPrime.map_eq_maximalIdeal b L] at hr
  have h := H inferInstance inferInstance hr
  rw [IsLocalization.height_map_of_disjoint b.primeCompl _ da,
    IsLocalization.height_map_of_disjoint b.primeCompl _ dp] at h
  rwa [← IsLocalization.height_under b.primeCompl,
    IsLocalization.AtPrime.under_maximalIdeal L b] at h


/-- A set-theoretic complete intersection needs only as many equations as its height. -/
def HasHeightManyEquations (I : Ideal R) : Prop :=
  ∃ s : Finset R, (Ideal.span (s : Set R)).radical = I ∧ s.card ≤ I.height

lemma primary_intersection_of_equations [IsLocalRing R] [IsNoetherianRing R]
    (a p : Ideal R) (ha : HasHeightManyEquations a) (hp : HasHeightManyEquations p)
    (hr : (a ⊔ p).radical = maximalIdeal R) :
    (maximalIdeal R).height ≤ a.height + p.height := by
  classical
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, htp⟩ := hp
  have he : (Ideal.span ((s ∪ t : Finset R) : Set R)).radical = maximalIdeal R := by
    rw [Finset.coe_union, Ideal.span_union, Ideal.radical_sup, hs, ht, hr]
  have hm : maximalIdeal R ∈ (Ideal.span ((s ∪ t : Finset R) : Set R)).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, he, Ideal.minimalPrimes_eq_subsingleton_self]
    rfl
  calc
    _ ≤ ((s ∪ t : Finset R).card : ℕ∞) := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm
    _ ≤ ((s.card + t.card : ℕ) : ℕ∞) := Nat.cast_le.mpr (Finset.card_union_le _ _)
    _ ≤ _ := by rw [Nat.cast_add]; exact add_le_add hsa htp

/-- Only the equations at the chosen component matter. -/
lemma intersection_height_of_local_equations [IsNoetherianRing R]
    (a p : Ideal R) [a.IsPrime] [p.IsPrime] {b : Ideal R}
    (hb : b ∈ (a ⊔ p).minimalPrimes)
    (hloc : letI := hb.isPrime
            let f := algebraMap R (Localization.AtPrime b)
            HasHeightManyEquations (a.map f) ∧ HasHeightManyEquations (p.map f)) :
    b.height ≤ a.height + p.height := by
  apply intersection_height_atPrime a p hb
  dsimp only
  intro _ _ hr
  exact primary_intersection_of_equations _ _ hloc.1 hloc.2 hr

lemma intersection_height_of_model (H : HasPowerSeriesCodimensionModel R)
    (a p : Ideal R) [a.IsPrime] [p.IsPrime] {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    b.height ≤ a.height + p.height := by
  obtain ⟨k, _, n, e, _⟩ := H
  have : (a.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have : (p.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have hb' : b.map e ∈ (a.map e ⊔ p.map e).minimalPrimes := by
    change b.map e.toRingHom ∈ (a.map e.toRingHom ⊔ p.map e.toRingHom).minimalPrimes
    rw [← Ideal.map_sup, Ideal.minimalPrimes_map_of_surjective e.surjective,
      (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective, sup_bot_eq]
    exact ⟨_,hb,rfl⟩
  simpa only [RingEquiv.height_map] using intersection_height_field_powerSeries k n (a.map e) (p.map e) hb'

private lemma height_drop_regular {S : Type} [CommRing S] [IsNoetherianRing S]
    (f : R →+* S) (hf : Function.Surjective f) {x : R} (hnr : x ∈ nonZeroDivisors R) (hk : f x = 0)
    (q : Ideal S) [q.IsPrime] : q.height + 1 ≤ (q.comap f).height := by
  obtain ⟨l,hl,hn⟩ := q.exists_ltSeries_length_eq_height
  let c := l.map (PrimeSpectrum.comap f) (RingHom.strictMono_comap_of_surjective hf)
  obtain ⟨t,ht,hle⟩ := Ideal.exists_minimalPrimes_le (J := c.head.asIdeal) bot_le
  have hlt : (⟨t,ht.isPrime⟩ : PrimeSpectrum R) < c.head := by
    refine lt_of_le_of_ne hle fun he ↦ ?_
    apply Set.disjoint_iff.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes ht) (show x ∈ (t : Set R) ∩ (nonZeroDivisors R : Set R) from ?_)
    refine ⟨?_,hnr⟩
    change x ∈ (⟨t,ht.isPrime⟩ : PrimeSpectrum R).asIdeal
    rw [he]
    change f x ∈ l.head.asIdeal
    rw [hk]; exact Ideal.zero_mem _
  have bound := Order.length_le_height_last (p := c.cons ⟨t,ht.isPrime⟩ hlt)
  rw [← hn]
  simpa [c, hl, ← PrimeSpectrum.height_eq_orderHeight] using bound

/-- If one prime contains a nonzero equation, the component inequality
descends to the hypersurface after cutting the other prime by that equation. -/
lemma intersection_height_of_hypersurface [IsRegularLocalRing R] (a p : Ideal R)
    [a.IsPrime] [p.IsPrime] {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes)
    (x : R) (hx : x ≠ 0) (hxa : x ∈ a)
    (H : HasPowerSeriesCodimensionModel (R ⧸ Ideal.span {x})) :
    b.height ≤ a.height + p.height := by
  let I := Ideal.span {x}
  let f := Ideal.Quotient.mk I
  have ha : I ≤ a := (Ideal.span_singleton_le_iff_mem a).mpr hxa
  have hab : a ≤ b := le_sup_left.trans hb.le
  have hIb := ha.trans hab
  have := hb.isPrime
  obtain ⟨q,hq,hqb⟩ := Ideal.exists_minimalPrimes_le (sup_le (le_sup_right.trans hb.le : p ≤ b) hIb)
  have := hq.isPrime
  have hIq : I ≤ q := le_sup_right.trans hq.le
  have hb' : b ∈ (a ⊔ q).minimalPrimes := ⟨⟨inferInstance,sup_le hab hqb⟩, fun t ht hle ↦
    hb.2 ⟨ht.1,(sup_le_sup_left (le_sup_left.trans hq.le : p ≤ q) a).trans ht.2⟩ hle⟩
  have hm : b.map f ∈ (a.map f ⊔ q.map f).minimalPrimes := by
    rw [← Ideal.map_sup, Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, sup_eq_left.mpr (ha.trans le_sup_left)]
    exact ⟨_,hb',rfl⟩
  have : (a.map f).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime ha
  have : (q.map f).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIq
  have hdown := intersection_height_of_model H (a.map f) (q.map f) hm
  have hI : I.spanFinrank ≤ 1 := by
    simpa [I] using Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton x)
  have hI' : (I.spanFinrank : ℕ∞) ≤ 1 := by exact_mod_cast hI
  have : IsDomain R := regularLocal_isDomain
  have drop (t : Ideal R) [t.IsPrime] (hle : I ≤ t) : (t.map f).height + 1 ≤ t.height := by
    have := Ideal.isPrime_map_quotientMk_of_isPrime hle
    have he := height_drop_regular f Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero hx)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)) (t.map f)
    rwa [Ideal.comap_map_mk hle] at he
  have hcut : (q.map f).height ≤ p.height := (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    ((drop q hIq).trans ((height_component_le_add_equations p I hq).trans (add_le_add_right hI' _)))
  calc
    b.height ≤ (b.map f).height + I.spanFinrank := Ideal.height_le_height_add_spanFinrank_of_le hIb
    _ ≤ ((a.map f).height + (q.map f).height) + 1 := add_le_add hdown hI'
    _ = ((a.map f).height + 1) + (q.map f).height := by ac_rfl
    _ ≤ _ := add_le_add (drop a ha) hcut

section
open CategoryTheory
open scoped Pointwise
variable [IsLocalRing R] [IsNoetherianRing R]
private lemma pd_quot_regular_iff (n : ℕ) {x : R} (hx : x ∈ maximalIdeal R)
    (hr : IsSMulRegular R x) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hm : IsSMulRegular M x) :
    HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) n ↔
      HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  let B := R ⧸ Ideal.span {x}
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr
    (((Ideal.span_singleton_le_iff_mem _).mpr hx).trans_lt (maximalIdeal.isMaximal R).lt_top).ne
  have : IsLocalRing B := .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  induction n generalizing M with
  | zero =>
    have := Module.finitePresentation_of_finite R M
    have := Module.Finite.of_restrictScalars_finite R B (QuotSMulTop x M)
    simp only [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one,
      ← IsProjective.iff_projective]
    exact ⟨fun h ↦ @Module.Projective.of_free _ _ _ _ _ ((Module.free_quotSMulTop_iff_free R M
        (maximalIdeal_le_jacobson _ hx) hm).mp Module.free_of_flat_of_isLocalRing),
      fun h ↦ by
        have := Module.free_of_flat_of_isLocalRing (R := R) (P := M)
        exact Module.Projective.of_free⟩
  | succ n ih =>
    obtain ⟨P,_,_,_,_,f,hf⟩ := Module.exists_finite_presentation R M
    let K := LinearMap.ker f
    let g := K.subtype
    let F := (QuotSMulTop.map x f).extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
    let G := (QuotSMulTop.map x g).extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
    have hgf : Function.Exact g f := by rw [LinearMap.exact_iff]; simp [g,K]
    have hGF : Function.Exact G F := QuotSMulTop.map_exact x hgf hf
    have hG : Function.Injective G := by
      have h := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
        (f₁ := (0 : K →ₗ[R] K)) (f₂ := g) (f₃ := f)
        (by rw [LinearMap.exact_iff]; simp [g]) hgf hm
      change Function.Injective (QuotSMulTop.map x g)
      rw [LinearMap.map_zero] at h
      rw [← LinearMap.ker_eq_bot, h.linearMap_ker_eq]
      simp
    let S := ShortComplex.mk (ModuleCat.ofHom G) (ModuleCat.ofHom F)
      (ModuleCat.hom_ext (LinearMap.ext fun y ↦ hGF.apply_apply_eq_zero y))
    have hS : S.ShortExact := {
      exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hGF
      mono_f := (ModuleCat.mono_iff_injective _).mpr hG
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (QuotSMulTop.map_surjective x hf) }
    have hP : IsSMulRegular P x := Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all x)).mpr hr)
    exact (hS.hasProjectiveDimensionLT_X₃_iff n (inferInstanceAs (Projective
      (ModuleCat.of B (QuotSMulTop x P))))).trans ((ih K (IsSMulRegular.submodule K x hP)).trans
        ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff n inferInstance).symm)

open scoped TensorProduct
/-- If the residue field embeds in the ring, every finite module of finite
projective dimension is free. Tensor the embedding with a free syzygy to test
injectivity of the presentation over the residue field. -/
private lemma free_of_socle_pd (i : ResidueField R →ₗ[R] R) (hi : Function.Injective i)
    (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hd : HasProjectiveDimensionLE (ModuleCat.of R M) n) : Module.Free R M := by
  induction n generalizing M with
  | zero =>
    have := projective_iff_hasProjectiveDimensionLT_one.mpr hd
    have := (IsProjective.iff_projective M).mpr this
    exact Module.free_of_flat_of_isLocalRing
  | succ n ih =>
    obtain ⟨P,_,_,_,_,f,hf⟩ := Module.exists_finite_presentation R M
    let K := LinearMap.ker f
    let g := K.subtype
    have := ih K (((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hd)
    apply Module.free_of_lTensor_residueField_injective g f hf (LinearMap.exact_subtype_ker_map f)
    have hcomp : (i.rTensor P).comp (g.lTensor (ResidueField R)) =
        (g.lTensor R).comp (i.rTensor K) := by ext; simp
    apply Function.Injective.of_comp (f := i.rTensor P)
    change Function.Injective ((i.rTensor P).comp (g.lTensor (ResidueField R)))
    rw [hcomp]
    exact (Module.Flat.lTensor_preserves_injective_linearMap (M := R) g K.injective_subtype).comp
      (Module.Flat.rTensor_preserves_injective_linearMap (M := ↥K) i hi)
open RingTheory.Sequence
/-- A regular sequence generating the maximal ideal bounds the projective
dimension of every finite module. Its first element acts regularly on the syzygy. -/
private lemma pd_of_regular_generators (n : ℕ) {rs : List R} (len : rs.length = n)
    (hs : Ideal.ofList rs = maximalIdeal R) (reg : IsRegular R rs)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  induction n generalizing R M with
  | zero =>
    have hfield : IsField R := isField_iff_maximalIdeal_eq.mpr (by
      simpa [List.length_eq_zero_iff.mp len] using hs.symm)
    let := hfield.toField
    exact projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  | succ n ih =>
    match rs with
    | [] => simp at len
    | x :: t =>
      have hx : x ∈ maximalIdeal R := hs ▸ Ideal.subset_span List.mem_cons_self
      let I := Ideal.span {x}
      let B := R ⧸ I
      let f := Ideal.Quotient.mk I
      have hI : x • (⊤ : Ideal R) = I := by simp [I, ← Submodule.ideal_span_singleton_smul]
      have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr
        (((Ideal.span_singleton_le_iff_mem _).mpr hx).trans_lt (maximalIdeal.isMaximal R).lt_top).ne
      have : IsLocalRing B := .of_surjective' f Ideal.Quotient.mk_surjective
      have hspan : Ideal.ofList (t.map f) = maximalIdeal B := by
        have h := congrArg (Ideal.map f) hs
        rw [Ideal.ofList_cons, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
          show f x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x),
          Ideal.span_singleton_zero, bot_sup_eq, Ideal.map_ofList,
          map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective] at h
        exact h
      have ⟨hr,ht⟩ := (isWeaklyRegular_cons_iff R x t).mp reg.1
      let e : QuotSMulTop x R ≃ₗ[R] B := Submodule.quotEquivOfEq _ _ hI
      have ht' : IsWeaklyRegular B (t.map f) := (AddEquiv.refl B).isWeaklyRegular_congr
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ _ ↦
          (algebraMap_smul B r _).symm)) |>.mp ((e.isWeaklyRegular_congr t).mp ht)
      have htreg := IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal B
        (fun a ha ↦ (show a ∈ maximalIdeal B from hspan ▸ Ideal.subset_span ha)) ht'
      obtain ⟨P,_,_,_,_,g,hg⟩ := Module.exists_finite_presentation R M
      let K := LinearMap.ker g
      have := Module.Finite.of_restrictScalars_finite R B (QuotSMulTop x K)
      have h := ih (by simpa using Nat.succ.inj len : (t.map f).length = n) hspan htreg (QuotSMulTop x K)
      have hp : IsSMulRegular P x := Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all x)).mpr hr)
      exact ((LinearMap.shortExact_shortComplexKer hg).hasProjectiveDimensionLT_X₃_iff n inferInstance).mpr
        ((pd_quot_regular_iff n hx hr K (IsSMulRegular.submodule K x hp)).mp h)
/-- For x in the maximal ideal m outside its square, the class of x spans a
residue-field summand of m/xm. A functional on the cotangent space splits the inclusion. -/
private lemma pd_summand_parameter {x : R} (hx : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2)
    (n : ℕ) (hd : HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {x})
      (QuotSMulTop x (maximalIdeal R))) n) :
    let B := R ⧸ Ideal.span {x}
    letI : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr
      (((Ideal.span_singleton_le_iff_mem _).mpr hx).trans_lt (maximalIdeal.isMaximal R).lt_top).ne
    letI : IsLocalRing B := .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    HasProjectiveDimensionLE (ModuleCat.of B (ResidueField B)) n := by
  dsimp only
  let m := maximalIdeal R
  let B := R ⧸ Ideal.span {x}
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr
    (((Ideal.span_singleton_le_iff_mem _).mpr hx).trans_lt (maximalIdeal.isMaximal R).lt_top).ne
  have : IsLocalRing B := .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let U := QuotSMulTop x m
  let q := (x • (⊤ : Submodule R m)).mkQ
  let v : m := ⟨x,hx⟩
  let j := LinearMap.toSpanSingleton R U (q v)
  have hj : m ≤ j.ker := by
    intro r hr
    change q (r • v) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨⟨r,hr⟩,trivial,Subtype.ext (mul_comm x r)⟩
  let i := m.liftQ j hj
  obtain ⟨d,hdx⟩ := Module.Projective.exists_dual_eq_one (ResidueField R)
    (show m.toCotangent v ≠ 0 from (m.toCotangent_eq_zero v).not.mpr hx2)
  let c := (d.restrictScalars R).comp m.toCotangent
  have hc : x • (⊤ : Submodule R m) ≤ c.ker := by
    intro z hz
    obtain ⟨y,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
    change c (x • y) = 0
    rw [map_smul]
    change residue R x * c y = 0
    rw [(residue_eq_zero_iff x).mpr hx,zero_mul]
  let r := (x • (⊤ : Submodule R m)).liftQ c hc
  let a := (Algebra.ofId R B)
  have : IsLocalHom a.toRingHom := IsLocalHom.of_surjective a.toRingHom (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
  have : IsLocalHom a := ⟨fun z ↦ isUnit_of_map_unit a.toRingHom z⟩
  let u := (ResidueField.mapAlgHom a).toLinearMap
  have hu : Function.Surjective u := by
    intro z
    obtain ⟨y,rfl⟩ := residue_surjective z
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨residue R t,rfl⟩
  let e := LinearEquiv.ofBijective u ⟨(ResidueField.mapAlgHom a).injective,hu⟩
  let inc := (i.comp e.symm.toLinearMap).extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
  let ret := (e.toLinearMap.comp r).extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
  have h : Retract (ModuleCat.of B (ResidueField B)) (ModuleCat.of B U) :=
    ⟨ModuleCat.ofHom inc,ModuleCat.ofHom ret,ModuleCat.hom_ext (LinearMap.ext fun z ↦ by
      change e (r (i (e.symm z))) = z
      refine (congrArg e ?_).trans (e.apply_symm_apply z)
      generalize e.symm z = w
      obtain ⟨t,rfl⟩ := residue_surjective w
      change c (t • v) = residue R t
      rw [map_smul,show c v = 1 from hdx]
      exact mul_one (residue R t))⟩
  exact h.hasProjectiveDimensionLT (n+1)
omit [IsLocalRing R] [IsNoetherianRing R] in
lemma pd_atPrime_residue_of_pd_quotient (p : Ideal R) [p.IsPrime] (n : ℕ)
    (hd : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ p)) n) :
    HasProjectiveDimensionLE (ModuleCat.of (Localization.AtPrime p) p.ResidueField) n := by
  let A := R ⧸ p
  let L := Localization.AtPrime p
  have he : Algebra.algebraMapSubmonoid A p.primeCompl = nonZeroDivisors A := by
    ext z
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro ⟨s,hs,e⟩ ht
      exact hs ((Ideal.Quotient.eq_zero_iff_mem).mp (e.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ht)))
    · intro h
      exact ⟨t,h,rfl⟩
  have : IsLocalization (Algebra.algebraMapSubmonoid A p.primeCompl) p.ResidueField := he ▸ inferInstanceAs (IsFractionRing A p.ResidueField)
  let M := ModuleCat.of R A
  let f : M →ₗ[R] p.ResidueField := (IsScalarTower.toAlgHom R A p.ResidueField).toLinearMap
  have := ModuleCat.localizedModule_hasProjectiveDimensionLE n p.primeCompl M
  have : IsLocalizedModule p.primeCompl (M.localizedModuleMkLinearMap p.primeCompl) := ModuleCat.localizedModule_isLocalizedModule _ _
  have : IsLocalizedModule p.primeCompl f := isLocalizedModule_iff_isLocalization.mpr ‹_›
  let e := (IsLocalizedModule.linearEquiv p.primeCompl (M.localizedModuleMkLinearMap p.primeCompl) f).extendScalarsOfIsLocalization p.primeCompl L
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv (M := M.localizedModule p.primeCompl)
    (N := ModuleCat.of L p.ResidueField) e n

omit [IsNoetherianRing R] in
private lemma regular_of_free_residue [Module.Free R (ResidueField R)] : IsRegularLocalRing R := by
  have h : maximalIdeal R = ⊥ := by
    rw [← (maximalIdeal R).annihilator_quotient]
    exact Module.annihilator_eq_bot.mpr (inferInstanceAs (FaithfulSMul R (ResidueField R)))
  let := (isField_iff_maximalIdeal_eq.mpr h).toField
  infer_instance

private lemma exists_regular_parameter (hf : ¬ IsField R)
    (h : ∃ t ∈ maximalIdeal R, IsSMulRegular R t) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ IsSMulRegular R x := by
  classical
  let m := maximalIdeal R
  let s := insert (m ^ 2) (associatedPrimes R R)
  have hs : s.Finite := (associatedPrimes.finite R R).insert _
  have hn : ¬ (m : Set R) ⊆ ⋃ j ∈ s, (j : Set R) := by
    intro he
    obtain ⟨j,hj,hle⟩ := (Ideal.subset_union_prime_finite hs (f := id) (m^2) (m^2)
      (fun j hj hj' _ ↦ ((Set.mem_insert_iff.mp hj).resolve_left hj').isPrime)).mp he
    rcases Set.mem_insert_iff.mp hj with rfl | hj
    · exact ((maximalIdeal_sq_lt_maximalIdeal R).mpr hf).not_ge hle
    · obtain ⟨t,ht,hr⟩ := h
      have hh : t ∈ ⋃ j ∈ associatedPrimes R R, (j : Set R) :=
        Set.mem_iUnion₂.mpr ⟨_,hj,hle ht⟩
      rw [biUnion_associatedPrimes_eq_compl_regular] at hh
      exact hh hr
  obtain ⟨x,hx,hxs⟩ := Set.not_subset.mp hn
  refine ⟨x,hx,fun hx2 ↦ hxs (Set.mem_iUnion₂.mpr ⟨_,Set.mem_insert _ _,hx2⟩),?_⟩
  by_contra hxr
  have hh : x ∈ ⋃ j ∈ associatedPrimes R R, (j : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular]; exact hxr
  obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hh
  exact hxs (Set.mem_iUnion₂.mpr ⟨_,Set.mem_insert_of_mem _ hj,hxj⟩)
/-- A finite projective dimension for the residue field forces regularity. -/
lemma regular_of_pd_residue (n : ℕ)
    (hd : HasProjectiveDimensionLE (ModuleCat.of R (ResidueField R)) n) :
    IsRegularLocalRing R := by
  induction n generalizing R with
  | zero =>
    have := (IsProjective.iff_projective (ResidueField R)).mpr
      (projective_iff_hasProjectiveDimensionLT_one.mpr hd)
    have : Module.Free R (ResidueField R) := Module.free_of_flat_of_isLocalRing
    exact regular_of_free_residue
  | succ n ih =>
    by_cases hf : IsField R
    · let := hf.toField
      infer_instance
    let m := maximalIdeal R
    by_cases h : ∃ t ∈ m, IsSMulRegular R t
    · obtain ⟨x,hx,hx2,hr⟩ := exists_regular_parameter hf h
      let I := Ideal.span {x}
      let B := R ⧸ I
      have hI : I ≤ m := (Ideal.span_singleton_le_iff_mem _).mpr hx
      have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr (hI.trans_lt (maximalIdeal.isMaximal R).lt_top).ne
      have : IsLocalRing B := .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      let S := ModuleCat.shortComplexOfCompEqZero m.subtype m.mkQ
        (LinearMap.exact_subtype_mkQ m).linearMap_comp_eq_zero
      have hs := ModuleCat.shortComplex_shortExact S (LinearMap.exact_subtype_mkQ m)
        m.injective_subtype m.mkQ_surjective
      have hm := (hs.hasProjectiveDimensionLT_X₃_iff n (inferInstanceAs (Projective (ModuleCat.of R R)))).mp hd
      have hq := (pd_quot_regular_iff n hx hr m (IsSMulRegular.submodule m x hr)).mpr hm
      have : IsRegularLocalRing B := ih (R := B) (pd_summand_parameter hx hx2 n hq)
      have hd' := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hr hx
      apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
      rw [← hd', add_comm, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := B),
        ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
      have h1 : I.spanFinrank ≤ 1 := by
        simpa [I] using Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton x)
      exact_mod_cast (spanFinrank_le_quotient I m hI).trans (Nat.add_le_add_right h1 _)
    · have hnot : ¬ Subsingleton ((R ⧸ m) →ₗ[R] R) := by
        rwa [IsSMulRegular.subsingleton_linearMap_iff, Ideal.annihilator_quotient]
      have := not_subsingleton_iff_nontrivial.mp hnot
      obtain ⟨i,hi⟩ := exists_ne (0 : (R ⧸ m) →ₗ[R] R)
      have hsimple : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R))
      have := free_of_socle_pd i (LinearMap.injective_of_ne_zero (f := i) hi) _ (ResidueField R) hd
      exact regular_of_free_residue
end

open CategoryTheory in
/-- Finite modules over a regular local ring have projective dimension at
most the number of minimal generators of the maximal ideal. -/
lemma regularLocal_pd_bound [IsRegularLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    HasProjectiveDimensionLE (ModuleCat.of R M) (maximalIdeal R).spanFinrank := by
  classical
  obtain ⟨s,hc,hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal R).fg_of_isNoetherianRing
  let t := s.toList
  have hspan : Ideal.ofList t = maximalIdeal R := by simpa [t, Ideal.ofList] using hs
  have len : t.length = (maximalIdeal R).spanFinrank := by simp [t,hc]
  exact pd_of_regular_generators _ len hspan
    (regular_generators_of_length _ len hspan IsRegularLocalRing.spanFinrank_maximalIdeal) M

/-- Localization of a regular local ring at any prime is regular. -/
lemma regularLocal_atPrime [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) :=
  regular_of_pd_residue _ (pd_atPrime_residue_of_pd_quotient p _ (regularLocal_pd_bound (R ⧸ p)))

section
open scoped Pointwise

/-- Artin-Rees corrects an approximate relation on a finite row modulo a prescribed
power of the ideal of definition. -/
private lemma correct_row [IsNoetherianRing R] (I : Ideal R) {l : ℕ} (f : Fin l → R) :
    ∃ c : ℕ, ∀ m (a : Fin l → R), (∑ i, f i * a i) ∈ I ^ (m+c) →
      ∃ b : Fin l → R, (∑ i, f i * b i) = 0 ∧ ∀ i, a i - b i ∈ I ^ m := by
  let F : (Fin l → R) →ₗ[R] R := ∑ i, f i • LinearMap.proj i
  have hF (a) : F a = ∑ i, f i * a i := by simp [F, smul_eq_mul]
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range F)
  refine ⟨c, fun m a ha ↦ ?_⟩
  have hmem : F a ∈ I^(m+c) • (⊤ : Ideal R) ⊓ LinearMap.range F :=
    ⟨by simpa [smul_eq_mul, hF] using ha, ⟨a,rfl⟩⟩
  rw [hc _ (by omega), Nat.add_sub_cancel] at hmem
  have h' : F a ∈ I^m • LinearMap.range F :=
    (smul_mono_right _ (inf_le_right : I^c • ⊤ ⊓ LinearMap.range F ≤ _)) hmem
  rw [← Submodule.map_top, ← Submodule.map_smul''] at h'
  obtain ⟨v,hv,he⟩ := h'
  refine ⟨a-v, by rw [← hF, map_sub, he, sub_self], fun i ↦ ?_⟩
  have hvi := Submodule.mem_map_of_mem (f := LinearMap.proj (R := R) i) hv
  rw [Submodule.map_smul''] at hvi
  change a i - (a i - v i) ∈ _
  rw [sub_sub_cancel]
  exact (show I^m • _ ≤ I^m from (smul_mono_right _ le_top).trans_eq (by simp [smul_eq_mul])) hvi

private lemma flat_row (u : R →+* S) (hu : u.Flat) {l : ℕ} (f : Fin l → R) (x : Fin l → S)
    (hx : ∑ i, u (f i) * x i = 0) : ∃ (k : ℕ) (a : Fin l → Fin k → R) (y : Fin k → S),
      (∀ i, x i = ∑ j, u (a i j) * y j) ∧ ∀ j, ∑ i, f i * a i j = 0 := by
  let := u.toAlgebra
  have : Module.Flat R S := hu
  exact Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := f) (x := x) hx

set_option maxHeartbeats 450000 in
/-- Flatness on each infinitesimal quotient implies flatness of a local Noetherian
target when the congruence ideals correspond. -/
lemma flat_of_flat_quotients [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalRing S]
    (φ : R →+* S) (I : Ideal R) (J : Ideal S) (hIJ : I.map φ ≤ J) (hJ : J ≠ ⊤)
    (H : ∀ n : ℕ, (Ideal.quotientMap (J^n) φ (Ideal.map_le_iff_le_comap.mp
      (by rw [Ideal.map_pow]; exact pow_le_pow_left' hIJ n : (I^n).map φ ≤ J^n))).Flat) :
    φ.Flat := by
  classical
  let := φ.toAlgebra
  change Module.Flat R S
  apply Module.Flat.of_forall_isTrivialRelation
  intro l f x hx
  let E : Set (Fin l → S) := {z | ∃ b : Fin l → R, (∑ i, f i * b i) = 0 ∧ z = φ ∘ b}
  let N := Submodule.span S E
  obtain ⟨c,hc⟩ := correct_row I f
  have approx (m : ℕ) : N.mkQ x ∈ J^m • (⊤ : Submodule S ((Fin l → S) ⧸ N)) := by
    let n := m+c
    let q := Ideal.Quotient.mk (I^n)
    let t := Ideal.Quotient.mk (J^n)
    let u := Ideal.quotientMap (J^n) φ (Ideal.map_le_iff_le_comap.mp
      (by rw [Ideal.map_pow]; exact pow_le_pow_left' hIJ n : (I^n).map φ ≤ J^n))
    have hr : ∑ i, u (q (f i)) * t (x i) = 0 := by
      change ∑ i, t (φ (f i) * x i) = 0
      rw [← map_sum]
      exact (congrArg t hx).trans (map_zero t)
    obtain ⟨k, a, y, hxy, hay⟩ := flat_row u (H n) (q ∘ f) (t ∘ x) hr
    choose α hα using fun (i : Fin l) (j : Fin k) ↦ Ideal.Quotient.mk_surjective (I := I^n) (a i j)
    choose β hβ using fun j : Fin k ↦ Ideal.Quotient.mk_surjective (I := J^n) (y j)
    have hc' (j : Fin k) := hc m (fun i ↦ α i j) (by
      apply (Ideal.Quotient.eq_zero_iff_mem (I := I^n)).mp
      change q (∑ i, f i * α i j) = 0
      rw [map_sum]
      simpa only [map_mul, Function.comp_apply, q, hα] using hay j)
    choose b hb hdiff using hc'
    let z : (Fin l → S) := ∑ j, β j • (φ ∘ b j)
    have hz : z ∈ N := N.sum_mem fun j _ ↦ N.smul_mem _ (Submodule.subset_span ⟨_, hb j, rfl⟩)
    have herr (i) : x i - z i ∈ J^m := by
      have ht : x i - ∑ j, φ (α i j) * β j ∈ J^n := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, sub_eq_zero, map_sum]
        refine (hxy i).trans ?_
        symm
        apply Finset.sum_congr rfl
        intro j _
        change t (φ (α i j) * β j) = u (a i j) * y j
        rw [map_mul, ← hα i j, ← hβ j]
        rfl
      have hd : (∑ j, φ (α i j) * β j) - z i ∈ J^m := by
        simp only [z, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
          mul_comm (β _) _, ← Finset.sum_sub_distrib, ← sub_mul, ← map_sub]
        exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _
          ((show (I^m).map φ ≤ J^m by rw [Ideal.map_pow]; exact pow_le_pow_left' hIJ m)
            (Ideal.mem_map_of_mem φ (hdiff j i)))
      simpa using (J^m).add_mem ((Ideal.pow_le_pow_right (by dsimp [n]; omega : m ≤ n)) ht) hd
    have hvec : x-z ∈ J^m • (⊤ : Submodule S (Fin l → S)) := by
      have hrepr : x-z = ∑ i, (x i-z i) • Pi.single i (1:S) := by
        ext i
        simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
      rw [hrepr]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (herr i) Submodule.mem_top
    have h := Submodule.mem_map_of_mem (f := N.mkQ) hvec
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr N.mkQ_surjective,
      map_sub, show N.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz, sub_zero] at h
    exact h
  have hxN : x ∈ N := (Submodule.Quotient.mk_eq_zero N).mp
    ((J.iInf_pow_smul_eq_bot_of_isLocalRing (M := (Fin l → S) ⧸ N) hJ).le (by rw [Submodule.mem_iInf]; exact approx))
  obtain ⟨t, ht, hfin⟩ := Submodule.mem_span_finite_of_mem_span hxN
  classical
  let s := t
  let z : Fin s.card → (Fin l → S) := fun j ↦ (s.equivFin.symm j).val
  have hz : Set.range z = (t : Set (Fin l → S)) := by
    change Set.range (Subtype.val ∘ s.equivFin.symm) = _
    rw [Set.range_comp, s.equivFin.symm.surjective.range_eq]
    ext i
    simp [s]
  rw [← hz] at hfin
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hfin
  have hj (j) : z j ∈ E := ht (hz ▸ Set.mem_range_self j)
  choose b hb he using hj
  refine ⟨_, fun i j ↦ b j i, d, fun i ↦ ?_, hb⟩
  change x i = ∑ j, φ (b j i) * d j
  have hh := congrFun hd i
  simpa only [Finset.sum_apply, Pi.smul_apply, he, Function.comp_apply, smul_eq_mul,
    mul_comm] using hh.symm
private lemma completion_quotient_bijective (I : Ideal R) (hI : I.FG) (n : ℕ) :
    let A := AdicCompletion I R
    let j := algebraMap R A
    Function.Bijective (Ideal.quotientMap ((I.map j)^n) j
      (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow j I n).le)) := by
  let A := AdicCompletion I R
  let j := algebraMap R A
  let J := I.map j
  let q := Ideal.quotientMap (J^n) j (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow j I n).le)
  have he (z : A) : z ∈ J^n ↔ AdicCompletion.eval I R n z = 0 := by
    change z ∈ (I.map j)^n ↔ _
    rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
      AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker]
  refine ⟨(injective_iff_map_eq_zero q).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hr := (he _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    change Submodule.Quotient.mk r = (0 : R ⧸ (I^n • (⊤ : Ideal R))) at hr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa [smul_eq_mul] using (Submodule.Quotient.mk_eq_zero _).mp hr
  · intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := Submodule.mkQ_surjective (I^n • (⊤ : Ideal R)) (AdicCompletion.eval I R n z)
    refine ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.eq.mpr ((he _).mpr ?_)⟩
    rw [map_sub, sub_eq_zero]
    exact hr

lemma flat_completion_map [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (hf : f.Flat) (I : Ideal R) (J : Ideal S) (hm : I.map f = J)
    [IsLocalRing (AdicCompletion J S)] (g : AdicCompletion I R →+* AdicCompletion J S)
    (hg : g.comp (algebraMap R _) = (algebraMap S _).comp f)
    (hprop : J.map (algebraMap S (AdicCompletion J S)) ≠ ⊤) : g.Flat := by
  let A := AdicCompletion I R
  let B := AdicCompletion J S
  let i := algebraMap R A
  let j := algebraMap S B
  have : IsNoetherianRing A := completion_noetherian _
  have : IsNoetherianRing B := completion_noetherian _
  have hij : (I.map i).map g = J.map j := by rw [Ideal.map_map, hg, ← Ideal.map_map, hm]
  apply flat_of_flat_quotients g _ _ hij.le hprop
  intro n
  let i' := Ideal.quotientMap ((I.map i)^n) i (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow i I n).le)
  let j' := Ideal.quotientMap ((J.map j)^n) j (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow j J n).le)
  let g' := Ideal.quotientMap ((J.map j)^n) g (Ideal.map_le_iff_le_comap.mp
    (by rw [Ideal.map_pow, hij] : ((I.map i)^n).map g ≤ _))
  have hfIJ : (I^n).map f = J^n := by rw [Ideal.map_pow, hm]
  let f' := Ideal.quotientMap (J^n) f (Ideal.map_le_iff_le_comap.mp hfIJ.le)
  have hf' : f'.Flat := by
    subst J
    let := f.toAlgebra
    have : Module.Flat R S := hf
    let L := I^n
    have h : (algebraMap (R ⧸ L) (S ⧸ L.map (algebraMap R S))).Flat :=
      RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S L).toLinearEquiv)
    let e := Ideal.quotEquivOfEq (Ideal.map_pow f I n)
    rw [show f' = e.toRingHom.comp (algebraMap (R ⧸ L) (S ⧸ L.map (algebraMap R S))) from
      RingHom.ext fun x ↦ by obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x; rfl]
    exact h.comp (RingHom.Flat.of_bijective e.bijective)
  let e := RingEquiv.ofBijective i' (completion_quotient_bijective I I.fg_of_isNoetherianRing n)
  have eq : g' = (j'.comp f').comp e.symm.toRingHom := by
    apply RingHom.ext
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    change g' (e z) = j' (f' (e.symm (e z)))
    rw [e.symm_apply_apply]
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun hg r)
  change g'.Flat
  rw [eq]
  exact (RingHom.Flat.of_bijective e.symm.bijective).comp
    (hf'.comp (RingHom.Flat.of_bijective (completion_quotient_bijective J J.fg_of_isNoetherianRing n)))

open MvPowerSeries in
lemma flat_series_coeff_local [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalRing S]
    [Algebra R S] [Module.Flat R S] (n : ℕ) : (map (σ := Fin n) (algebraMap R S)).Flat := by
  let P := MvPolynomial (Fin n) R
  let Q := MvPolynomial (Fin n) S
  let I := MvPolynomial.idealOfVars (Fin n) R
  let J := MvPolynomial.idealOfVars (Fin n) S
  let e := (toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
  let d := (toAdicCompletionAlgEquiv (Fin n) S).toRingEquiv
  let f : P →+* Q := MvPolynomial.map (algebraMap R S)
  let φ := map (σ := Fin n) (algebraMap R S)
  let g := d.toRingHom.comp (φ.comp e.symm.toRingHom)
  have : IsLocalRing (AdicCompletion J Q) := d.isLocalRing
  let : Algebra P Q := MvPolynomial.algebraMvPolynomial
  have hf : f.Flat := by
    have : Algebra.IsPushout R S P Q := (inferInstance : Algebra.IsPushout R P S Q).symm
    exact RingHom.Flat.isStableUnderBaseChange R S P Q (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hm : I.map f = J := by
    change (Ideal.span (Set.range MvPolynomial.X)).map f = Ideal.span (Set.range MvPolynomial.X)
    rw [Ideal.map_span, ← Set.range_comp]
    exact congrArg (fun h ↦ Ideal.span (Set.range h)) (funext fun j ↦ MvPolynomial.map_X _ j)
  have hg : g.comp (algebraMap P _) = (algebraMap Q _).comp f := by
    apply RingHom.ext
    intro x
    change d (φ (e.symm (algebraMap P _ x))) = _
    have hi : e.symm (algebraMap P _ x) = (x : MvPowerSeries (Fin n) R) :=
      (toAdicCompletionAlgEquiv (Fin n) R).symm.commutes x
    rw [hi]
    have hj : φ (x : MvPowerSeries (Fin n) R) = (f x : MvPowerSeries (Fin n) S) := by
      ext t
      change algebraMap R S (MvPolynomial.coeff t x) = MvPolynomial.coeff t (MvPolynomial.map (algebraMap R S) x)
      exact (MvPolynomial.coeff_map _ _ _).symm
    rw [hj]
    exact (toAdicCompletionAlgEquiv (Fin n) S).commutes (f x)
  have hj : J.map (algebraMap Q (AdicCompletion J Q)) ≠ ⊤ := by
    have hk := AdicCompletion.ker_evalOneₐ_eq_map J J.fg_of_isNoetherianRing
    rw [← hk]
    have : Nontrivial (Q ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr (by
      apply ne_top_of_le_ne_top (RingHom.ker_ne_top (MvPolynomial.constantCoeff (σ := Fin n) (R := S)))
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change MvPolynomial.constantCoeff (MvPolynomial.X i : Q) = 0
      simp)
    exact RingHom.ker_ne_top _
  have h := flat_completion_map f hf I J hm g hg hj
  have heq : φ = d.symm.toRingHom.comp (g.comp e.toRingHom) :=
    RingHom.ext fun x ↦ by change _ = d.symm (d (φ (e.symm (e x)))); simp
  change φ.Flat
  rw [heq]
  exact ((RingHom.Flat.of_bijective e.bijective).comp h).comp (RingHom.Flat.of_bijective d.symm.bijective)
open MvPowerSeries in
/-- Each component of a prime intersection in a finite-variable power series ring
over a discrete valuation ring satisfies the height inequality. -/
lemma intersection_height_DVR_series (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (n : ℕ) (a p : Ideal (MvPowerSeries (Fin n) V)) [a.IsPrime] [p.IsPrime]
    {b : Ideal (MvPowerSeries (Fin n) V)} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    b.height ≤ a.height + p.height := by
  let A := MvPowerSeries (Fin n) V
  have : IsRegularLocalRing A := mvPowerSeries_regular n
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  let x : A := C π
  have hx : x ≠ 0 := fun h ↦ hπ.ne_zero (by simpa [x] using congrArg (constantCoeff (σ := Fin n)) h)
  let K := ResidueField V
  let t := map (σ := Fin n) (residue V)
  have ht : Function.Surjective t := by
    intro z
    exact ⟨seriesFrom fun d ↦ Function.surjInv residue_surjective (z d),
      MvPowerSeries.ext fun _ ↦ Function.surjInv_eq residue_surjective _⟩
  have hk : RingHom.ker t = Ideal.span {x} := by
    change RingHom.ker (map (σ := Fin n) (Ideal.Quotient.mk (maximalIdeal V))) = _
    rw [ker_map_quotient_powerSeries, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  let e := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective ht)
  have hm : HasPowerSeriesCodimensionModel (A ⧸ Ideal.span {x}) :=
    ⟨K, inferInstance, n, e, powerSeries_codimension K n⟩
  by_cases ha : x ∈ a
  · exact intersection_height_of_hypersurface a p hb x hx ha hm
  by_cases hp : x ∈ p
  · rw [add_comm]
    exact intersection_height_of_hypersurface p a (sup_comm a p ▸ hb) x hx hp hm
  have H (q : Ideal A) [q.IsPrime] (hq : x ∉ q) :
      (map (σ := Fin n) (algebraMap V (A ⧸ q))).Flat := by
    let j := algebraMap V (A ⧸ q)
    have hj : Function.Injective j := by
      rw [RingHom.injective_iff_ker_eq_bot]
      by_contra hn
      have hm := IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime j).isMaximal hn)
      have hπm : π ∈ RingHom.ker j := hm ▸ (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)
      exact hq (Ideal.Quotient.eq_zero_iff_mem.mp hπm)
    have : Module.IsTorsionFree V (A ⧸ q) := Module.isTorsionFree_iff_algebraMap_injective.mpr hj
    have : IsLocalRing (A ⧸ q) := .of_surjective' _ (Ideal.Quotient.mk_surjective (I := q))
    exact flat_series_coeff_local n
  exact intersection_height_series_of_flat V n a p (H a ha) (H p hp) hb
end

section FieldSmooth
open Polynomial

private lemma subring_isField {B : Type} [CommRing B] [Nontrivial B] (L : Subring B)
    (h : ∀ x ∈ L, x ≠ 0 → ∃ y ∈ L, x * y = 1) : IsField L where
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro a ha
    obtain ⟨y, hy, hxy⟩ := h a a.2 (fun h ↦ ha (Subtype.ext h))
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩

/-- Adjoining a `p`-th root which is not already present keeps a subfield of a ring a field. -/
private lemma adjoin_pth_root (p : ℕ) (hp : p.Prime) (K B : Type) [Field K] [CommRing B]
    (j : K →+* B) (e : B) (a : K) (he : e ^ p = j a) (hna : ∀ b : K, b ^ p ≠ a) :
    ∃ L' : Subring B, j.range ≤ L' ∧ e ∈ L' ∧ (∀ M : Subring B, j.range ≤ M → e ∈ M → L' ≤ M) ∧
      ∀ y ∈ L', y ≠ 0 → ∃ z ∈ L', y * z = 1 := by
  let P : K[X] := X ^ p - C a
  have hirr : Irreducible P := X_pow_sub_C_irreducible_of_prime hp hna
  have : Fact (Irreducible P) := ⟨hirr⟩
  have h0 : eval₂ j e P = 0 := by simp [P, he]
  let φ := AdjoinRoot.lift j e h0
  refine ⟨φ.range, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨AdjoinRoot.of P x, AdjoinRoot.lift_of h0⟩
  · exact ⟨AdjoinRoot.root P, AdjoinRoot.lift_root h0⟩
  · rintro M hM heM _ ⟨y, rfl⟩
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [AdjoinRoot.lift_mk, eval₂_eq_sum_range]
    exact sum_mem fun i _ ↦ mul_mem (hM ⟨_, rfl⟩) (pow_mem heM i)
  · rintro _ ⟨y, rfl⟩ hy
    have hy0 : y ≠ 0 := fun h ↦ hy (by rw [h, map_zero])
    exact ⟨φ y⁻¹, ⟨_, rfl⟩, by rw [← map_mul, mul_inv_cancel₀ hy0, map_one]⟩

/-- A ring map from a field of characteristic `p` lifts across every square-zero
extension of rings of characteristic `p`. A maximal subfield containing the image of
Frobenius maps onto the image of the field. -/
lemma field_lift_square_zero (p : ℕ) [Fact p.Prime] (k B : Type) [Field k] [CommRing B]
    [CharP B p] (I : Ideal B) (hI : I ^ 2 = ⊥) (hI1 : I ≠ ⊤) (f : k →+* B ⧸ I) :
    ∃ g : k →+* B, (Ideal.Quotient.mk I).comp g = f := by
  classical
  have hp : p.Prime := Fact.out
  have hnt : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI1
  have hntB : Nontrivial B :=
    ⟨⟨0, 1, fun h ↦ hI1 ((Ideal.eq_top_iff_one I).mpr (h ▸ I.zero_mem))⟩⟩
  have hfinj : Function.Injective f := f.injective
  have hIp : ∀ i ∈ I, i ^ p = 0 := by
    intro i hi
    have h2 : i ^ 2 = 0 := by
      have : i ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hi 2
      rwa [hI, Ideal.mem_bot] at this
    obtain ⟨m, rfl⟩ : ∃ m, p = 2 + m := ⟨p - 2, by have := hp.two_le; omega⟩
    rw [pow_add, h2, zero_mul]
  let M : Subring B := f.range.comap (Ideal.Quotient.mk I)
  let F : Subring B := M.map (frobenius B p)
  have hFM : F ≤ M := by
    rintro _ ⟨b, hb, rfl⟩
    exact pow_mem hb p
  have hFinv : ∀ x ∈ F, x ≠ 0 → ∃ y ∈ F, x * y = 1 := by
    rintro _ ⟨b, ⟨c, hc⟩, rfl⟩ hne
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact hne (hIp b (Ideal.Quotient.eq_zero_iff_mem.mp hc.symm))
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (f c⁻¹)
    refine ⟨frobenius B p b', ⟨b', ⟨c⁻¹, hb'.symm⟩, rfl⟩, ?_⟩
    have h1 : b * b' - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hc, hb', ← map_mul,
        mul_inv_cancel₀ hc0, map_one, sub_self]
    have h2 := hIp _ h1
    rw [sub_pow_char, one_pow, mul_pow, sub_eq_zero] at h2
    exact h2
  let 𝒮 : Set (Subring B) := {L | F ≤ L ∧ L ≤ M ∧ ∀ x ∈ L, x ≠ 0 → ∃ y ∈ L, x * y = 1}
  have hF : F ∈ 𝒮 := ⟨le_rfl, hFM, hFinv⟩
  obtain ⟨L, hLmax⟩ := zorn_le₀ 𝒮 (by
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨F, hF, by simp⟩
    · refine ⟨sSup c, ⟨?_, sSup_le fun L hL ↦ (hc hL).2.1, ?_⟩, fun L hL ↦ le_sSup hL⟩
      · obtain ⟨L, hL⟩ := hne
        exact (hc hL).1.trans (le_sSup hL)
      · intro x hx hx0
        obtain ⟨L, hL, hxL⟩ := (Subring.mem_sSup_of_directedOn hne hchain.directedOn).mp hx
        obtain ⟨y, hy, hxy⟩ := (hc hL).2.2 x hxL hx0
        exact ⟨y, le_sSup hL hy, hxy⟩)
  obtain ⟨hFL, hLM, hLinv⟩ := hLmax.prop
  have hsurj : ∀ x : k, ∃ l ∈ L, Ideal.Quotient.mk I l = f x := by
    intro x
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (f x)
    have heM : e ∈ M := ⟨x, he.symm⟩
    have haL : e ^ p ∈ L := hFL ⟨e, heM, rfl⟩
    let : Field L := (subring_isField L hLinv).toField
    obtain ⟨L', hLL', heL', hmin, hinv⟩ :=
      adjoin_pth_root p hp L B L.subtype e ⟨e ^ p, haL⟩ rfl (by
        intro b hb
        have hb' : (b : B) ^ p = e ^ p := congrArg Subtype.val hb
        obtain ⟨y, hy⟩ := hLM b.2
        have h1 : (e - b) ^ p = 0 := by rw [sub_pow_char, hb', sub_self]
        have h2 : f ((x - y) ^ p) = 0 := by
          rw [map_pow, map_sub, hy, ← he, ← map_sub, ← map_pow, h1, map_zero]
        have h3 : x = y := sub_eq_zero.mp
          ((pow_eq_zero_iff hp.ne_zero).mp ((map_eq_zero_iff f hfinj).mp h2))
        exact hcon b b.2 (by rw [← hy, h3]))
    have hle : L ≤ L' := fun x hx ↦ hLL' ⟨⟨x, hx⟩, rfl⟩
    have hL'S : L' ∈ 𝒮 := ⟨hFL.trans hle,
      hmin M (by rintro _ ⟨x, rfl⟩; exact hLM x.2) heM, hinv⟩
    exact hcon e (hLmax.le_of_ge hL'S hle heL') he
  have hinjL : ∀ l ∈ L, Ideal.Quotient.mk I l = 0 → l = 0 := by
    intro l hl h0
    by_contra hne
    obtain ⟨y, _, hy⟩ := hLinv l hl hne
    have := congrArg (Ideal.Quotient.mk I) hy
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  choose g hgL hg using hsurj
  have huniq : ∀ (x : k) (l : B), l ∈ L → Ideal.Quotient.mk I l = f x → l = g x := by
    intro x l hl h
    exact sub_eq_zero.mp (hinjL _ (sub_mem hl (hgL x)) (by rw [map_sub, h, hg, sub_self]))
  exact ⟨{ toFun := g
           map_one' := (huniq 1 1 L.one_mem (by rw [map_one, map_one])).symm
           map_mul' := fun x y ↦ (huniq _ _ (mul_mem (hgL x) (hgL y))
             (by rw [map_mul, map_mul, hg, hg])).symm
           map_zero' := (huniq 0 0 L.zero_mem (by rw [map_zero, map_zero])).symm
           map_add' := fun x y ↦ (huniq _ _ (add_mem (hgL x) (hgL y))
             (by rw [map_add, map_add, hg, hg])).symm }, RingHom.ext hg⟩

/-- Every field of characteristic `p` is formally smooth over the prime field. -/
lemma formallySmooth_zmod_field (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra (ZMod p) k] :
    Algebra.FormallySmooth (ZMod p) k := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  by_cases hI1 : I = ⊤
  · have hB : Subsingleton B := by
      have h : (⊥ : Ideal B) = ⊤ := by rw [← hI, hI1, Ideal.top_pow]
      have h1 : (1 : B) ∈ (⊥ : Ideal B) := h ▸ Submodule.mem_top
      exact subsingleton_of_zero_eq_one (Ideal.mem_bot.mp h1).symm
    have hQ : Subsingleton (B ⧸ I) := ⟨fun x y ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Subsingleton.elim x y]⟩
    exact ⟨{ toFun := fun _ ↦ 0
             map_one' := Subsingleton.elim _ _
             map_mul' := fun _ _ ↦ Subsingleton.elim _ _
             map_zero' := rfl
             map_add' := fun _ _ ↦ Subsingleton.elim _ _
             commutes' := fun _ ↦ Subsingleton.elim _ _ }, AlgHom.ext fun x ↦ Subsingleton.elim _ _⟩
  · have hntB : Nontrivial B :=
      ⟨⟨0, 1, fun h ↦ hI1 ((Ideal.eq_top_iff_one I).mpr (h ▸ I.zero_mem))⟩⟩
    have : CharP B p := charP_of_injective_algebraMap (algebraMap (ZMod p) B).injective p
    obtain ⟨g, hg⟩ := field_lift_square_zero p k B I hI hI1 f.toRingHom
    refine ⟨{ g with commutes' := fun r ↦ ?_ }, AlgHom.ext fun x ↦ DFunLike.congr_fun hg x⟩
    exact DFunLike.congr_fun
      (Subsingleton.elim (g.comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) B)) r

end FieldSmooth


/-- Every equal characteristic `p` complete regular local ring is a power series ring
over a field: the residue field is formally smooth over the prime field. -/
lemma powerSeriesModel_of_charP [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (l : ℕ) [Fact l.Prime] [CharP R l] : HasPowerSeriesCodimensionModel R := by
  let : Algebra (ZMod l) R := ZMod.algebra R l
  let k := R ⧸ maximalIdeal R
  let : Field k := Ideal.Quotient.field _
  have := formallySmooth_zmod_field l k
  exact powerSeriesModel_of_formallySmooth_residue (ZMod l)

/-- A complete local ring of prime characteristic has a coefficient field,
for an arbitrary (possibly imperfect) residue field. -/
lemma coefficient_field_of_charP [IsLocalRing R] (l : ℕ) [Fact l.Prime] [CharP R l]
    [IsAdicComplete (maximalIdeal R) R] :
    ∃ f : ResidueField R →+* R, (residue R).comp f = RingHom.id _ := by
  let : Algebra (ZMod l) R := ZMod.algebra R l
  let k := R ⧸ maximalIdeal R
  let : Field k := Ideal.Quotient.field _
  have := formallySmooth_zmod_field l k
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal R) (AlgHom.id (ZMod l) k)
  exact ⟨g.toRingHom, RingHom.ext fun x ↦ DFunLike.congr_fun hg x⟩

/-- A complete regular local ring without a field power series model has mixed characteristic. -/
lemma mixed_of_not_model [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (hmodel : ¬ HasPowerSeriesCodimensionModel R) :
    ∃ l : ℕ, l.Prime ∧ (l : R) ∈ maximalIdeal R ∧ (l : R) ≠ 0 := by
  obtain ⟨c, hc⟩ := CharP.exists (ResidueField R)
  rcases CharP.char_is_prime_or_zero (ResidueField R) c with hprime | rfl
  · have hlm : (c : R) ∈ maximalIdeal R := by
      rw [← residue_eq_zero_iff, map_natCast]
      exact CharP.cast_eq_zero _ c
    refine ⟨c, hprime, hlm, fun h0 ↦ hmodel ?_⟩
    have : Fact c.Prime := ⟨hprime⟩
    have : IsDomain R := regularLocal_isDomain
    obtain ⟨d, hd⟩ := CharP.exists R
    have hdc : d ∣ c := (CharP.cast_eq_zero_iff R d c).mp h0
    rcases (Nat.dvd_prime hprime).mp hdc with rfl | rfl
    · exact False.elim ((one_ne_zero : (1 : R) ≠ 0) (by simpa only [Nat.cast_one] using CharP.cast_eq_zero R 1))
    · exact powerSeriesModel_of_charP d
  · have : CharZero (ResidueField R) := CharP.charP_to_charZero _
    obtain ⟨f,hf⟩ := coefficient_field_of_charZero_residue (R := R)
    exact absurd (powerSeriesModel_of_coefficient_field _ f
      (fun x ↦ ⟨x, DFunLike.congr_fun hf x⟩)) hmodel

/-- The inductive hypothesis: the closed-point inequality for every complete regular
local ring whose maximal ideal has fewer than `n` generators. -/
def SmallClosedPoint (n : ℕ) : Prop :=
  ∀ (D : Type) [CommRing D] [IsRegularLocalRing D] [IsAdicComplete (maximalIdeal D) D],
    (maximalIdeal D).spanFinrank < n → ClosedPointHeight D

/-- Localizing and completing at a component only lowers the dimension, so the
closed-point inequality in smaller complete rings gives every component. -/
lemma intersection_height_of_small (n : ℕ) (H : SmallClosedPoint n) [IsRegularLocalRing R]
    (hn : (maximalIdeal R).spanFinrank < n) (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes) : b.height ≤ a.height + p.height := by
  have := hb.isPrime
  apply intersection_height_atPrime a p hb
  dsimp only
  intro ha hp hr
  apply (show ClosedPointHeight (Localization.AtPrime b) from ?_) _ _ hr
  have : IsRegularLocalRing (Localization.AtPrime b) := regularLocal_atPrime b
  apply closedPointHeight_of_completion
  have := regular_completion (R := Localization.AtPrime b)
  apply H
  rw [AdicCompletion.spanFinrank_maximalIdeal_eq]
  have h1 : ((maximalIdeal (Localization.AtPrime b)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime b) := IsRegularLocalRing.spanFinrank_maximalIdeal
  have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height b (Localization.AtPrime b)
  have h3 : (b.height : WithBot ℕ∞) ≤ ringKrullDim R :=
    Ideal.height_le_ringKrullDim_of_ne_top hb.isPrime.ne_top
  have h4 : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have h5 : ((maximalIdeal (Localization.AtPrime b)).spanFinrank : WithBot ℕ∞) ≤
      ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by rw [h1, h2, h4]; exact h3
  exact lt_of_le_of_lt (by exact_mod_cast h5) hn

/-- A surjective image of a complete Noetherian local ring is complete. -/
lemma adicComplete_of_surjective [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsLocalRing S] (f : R →+* S)
    (hf : Function.Surjective f) : IsAdicComplete (maximalIdeal S) S := by
  have : IsNoetherianRing S := isNoetherianRing_of_surjective R S f hf
  let := f.toAlgebra
  have hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S :=
    map_maximalIdeal_of_surjective f hf
  have hpre : IsPrecomplete (maximalIdeal R) S := by
    rw [← AdicCompletion.of_surjective_iff]
    let g : R →ₗ[R] S := Algebra.linearMap R S
    intro y
    obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective (maximalIdeal R) (f := g) hf y
    obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) R x
    exact ⟨g r, (AdicCompletion.map_of (maximalIdeal R) g r).symm⟩
  have h2 : IsPrecomplete (maximalIdeal S) S := hm ▸ IsPrecomplete.map_algebraMap_iff.mpr hpre
  exact { }

lemma powerSeries_surjection_of_coefficients [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (k : Type) [CommRing k] (c : k →+* R)
    (hs : Function.Surjective ((residue R).comp c)) (s : Finset R)
    (hspan : Ideal.span (s : Set R) = maximalIdeal R) :
    ∃ F : MvPowerSeries (Fin s.card) k →+* R, Function.Surjective F := by
  obtain ⟨g,hg,_⟩ := variables_completion_surjection_of_generators c (maximalIdeal R) s hspan hs
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (Fin s.card) k
  let d := (AdicCompletion.ofAlgEquiv (maximalIdeal R)).symm
  exact ⟨d.toRingHom.comp (g.comp e.toRingHom), d.surjective.comp (hg.comp e.surjective)⟩

private lemma enat_vertical_arith {x y u v da dp : ℕ∞} {N n : ℕ} (e1 : x + da = N)
    (e2 : y + dp = N) (H : (N : ℕ∞) ≤ x + y) (e3 : u + da = n) (e4 : v + dp = n)
    (hN : N ≤ n) : (n : ℕ∞) ≤ u + v := by
  have hx : x ≠ ⊤ := fun h ↦ by simp [h] at e1
  have hda : da ≠ ⊤ := fun h ↦ by simp [h] at e1
  have hy : y ≠ ⊤ := fun h ↦ by simp [h] at e2
  have hdp : dp ≠ ⊤ := fun h ↦ by simp [h] at e2
  have hu : u ≠ ⊤ := fun h ↦ by simp [h] at e3
  have hv : v ≠ ⊤ := fun h ↦ by simp [h] at e4
  lift x to ℕ using hx
  lift y to ℕ using hy
  lift u to ℕ using hu
  lift v to ℕ using hv
  lift da to ℕ using hda
  lift dp to ℕ using hdp
  norm_cast at *
  omega

/-- Mixed characteristic, both primes vertical: the quotient by the residue
characteristic is a quotient of a field power series ring of the same dimension. -/
lemma closedPointHeight_vertical [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (l : ℕ) [Fact l.Prime] (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    (hla : (l : R) ∈ a) (hlp : (l : R) ∈ p) (hr : (a ⊔ p).radical = maximalIdeal R) :
    (maximalIdeal R).height ≤ a.height + p.height := by
  classical
  let I := Ideal.span {(l : R)}
  let Q := R ⧸ I
  let f : R →+* Q := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hIa : I ≤ a := (Ideal.span_singleton_le_iff_mem a).mpr hla
  have hIp : I ≤ p := (Ideal.span_singleton_le_iff_mem p).mpr hlp
  have hlm : (l : R) ∈ maximalIdeal R := le_maximalIdeal (Ideal.IsPrime.ne_top ‹a.IsPrime›) hla
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top ‹a.IsPrime›.ne_top hIa)
  have : IsLocalRing Q := .of_surjective' f hf
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  have : IsAdicComplete (maximalIdeal Q) Q := adicComplete_of_surjective f hf
  have : CharP Q l := CharP.quotient R l hlm
  let : Algebra (ZMod l) Q := ZMod.algebra Q l
  let κ := Q ⧸ maximalIdeal Q
  let : Field κ := Ideal.Quotient.field _
  have := formallySmooth_zmod_field l κ
  obtain ⟨c, hc⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal Q) (AlgHom.id (ZMod l) κ)
  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal R).fg_of_isNoetherianRing
  let t := s.image f
  have htspan : Ideal.span (t : Set Q) = maximalIdeal Q := by
    rw [Finset.coe_image, ← Ideal.map_span, ← map_maximalIdeal_of_surjective f hf]
    exact congrArg (Ideal.map f) hspan
  obtain ⟨G, hG⟩ := powerSeries_surjection_of_coefficients κ c.toRingHom
    (fun z ↦ ⟨z, DFunLike.congr_fun hc z⟩) t htspan
  have hN : t.card ≤ (maximalIdeal R).spanFinrank := hcard ▸ Finset.card_image_le
  let A := MvPowerSeries (Fin t.card) κ
  have : IsRegularLocalRing A := mvPowerSeries_regular t.card
  have : IsLocalHom G := IsLocalHom.of_surjective G hG
  let Φa : A →+* R ⧸ a := (Ideal.Quotient.factor hIa).comp G
  let Φp : A →+* R ⧸ p := (Ideal.Quotient.factor hIp).comp G
  have hΦa : Function.Surjective Φa := (Ideal.Quotient.factor_surjective hIa).comp hG
  have hΦp : Function.Surjective Φp := (Ideal.Quotient.factor_surjective hIp).comp hG
  have hfa (r : R) : Ideal.Quotient.factor hIa (f r) = Ideal.Quotient.mk a r :=
    Ideal.Quotient.factor_mk hIa r
  have hfp (r : R) : Ideal.Quotient.factor hIp (f r) = Ideal.Quotient.mk p r :=
    Ideal.Quotient.factor_mk hIp r
  let a' := RingHom.ker Φa
  let p' := RingHom.ker Φp
  have : a'.IsPrime := RingHom.ker_isPrime Φa
  have : p'.IsPrime := RingHom.ker_isPrime Φp
  have hrad : (a' ⊔ p').radical = maximalIdeal A := by
    refine le_antisymm ((maximalIdeal.isMaximal A).isPrime.radical_le_iff.mpr
      (sup_le (le_maximalIdeal (Ideal.IsPrime.ne_top ‹a'.IsPrime›))
        (le_maximalIdeal (Ideal.IsPrime.ne_top ‹p'.IsPrime›)))) ?_
    intro z hz
    obtain ⟨r, hr'⟩ := hf (G z)
    have hrm : r ∈ maximalIdeal R := by
      have hGz : G z ∈ maximalIdeal Q := map_nonunit G z hz
      rw [← hr'] at hGz
      rw [← maximalIdeal_comap f]
      exact hGz
    rw [← hr] at hrm
    obtain ⟨j, hj⟩ := hrm
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hj
    obtain ⟨u', hu'⟩ := hG (f u)
    refine ⟨j, Submodule.mem_sup.mpr ⟨u', ?_, z ^ j - u', ?_, by ring⟩⟩
    · change Ideal.Quotient.factor hIa (G u') = 0
      rw [hu', hfa]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hu
    · change Ideal.Quotient.factor hIp (G (z ^ j - u')) = 0
      rw [map_sub, map_pow, hu', ← hr', ← map_pow, ← map_sub, ← huv, add_sub_cancel_left, hfp]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hv
  have H := closedPointHeight_field_powerSeries κ t.card a' p' hrad
  have hA : ringKrullDim A = t.card := dim_powerSeries_field κ t.card
  have hR : ringKrullDim R = ((maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  have : IsLocalRing (R ⧸ a) := .of_surjective' _ (Ideal.Quotient.mk_surjective (I := a))
  have : IsLocalRing (R ⧸ p) := .of_surjective' _ (Ideal.Quotient.mk_surjective (I := p))
  have e1 := regularLocal_height_add_dim_quotient a'
  have e2 := regularLocal_height_add_dim_quotient p'
  have e3 := regularLocal_height_add_dim_quotient a
  have e4 := regularLocal_height_add_dim_quotient p
  rw [hA, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hΦa),
    ← maximalIdeal_height_eq_ringKrullDim (R := R ⧸ a)] at e1
  rw [hA, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hΦp),
    ← maximalIdeal_height_eq_ringKrullDim (R := R ⧸ p)] at e2
  rw [hR, ← maximalIdeal_height_eq_ringKrullDim (R := R ⧸ a)] at e3
  rw [hR, ← maximalIdeal_height_eq_ringKrullDim (R := R ⧸ p)] at e4
  have hmA : (maximalIdeal A).height = (t.card : ℕ∞) := by
    have h := maximalIdeal_height_eq_ringKrullDim (R := A)
    rw [hA] at h
    exact_mod_cast h
  have hmR : (maximalIdeal R).height = ((maximalIdeal R).spanFinrank : ℕ∞) := by
    have h := maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hR] at h
    exact_mod_cast h
  rw [hmA] at H
  rw [hmR]
  exact enat_vertical_arith (by exact_mod_cast e1) (by exact_mod_cast e2) H
    (by exact_mod_cast e3) (by exact_mod_cast e4) hN

/-- Quotienting a regular local ring by a parameter outside the square of the
maximal ideal gives a regular local ring with fewer generators. -/
lemma regular_quotient_parameter [IsRegularLocalRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ (_ : IsRegularLocalRing (R ⧸ Ideal.span {x})),
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank < (maximalIdeal R).spanFinrank := by
  classical
  let m := maximalIdeal R
  let κ := ResidueField R
  let V := CotangentSpace R
  let f := Ideal.Quotient.mk (Ideal.span {x})
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr
    (((Ideal.span_singleton_le_iff_mem _).mpr hx).trans_lt (maximalIdeal.isMaximal R).lt_top).ne
  have : IsLocalRing (R ⧸ Ideal.span {x}) := .of_surjective' f hf
  have : IsDomain R := regularLocal_isDomain
  have hx0 : x ≠ 0 := fun h ↦ hx2 (h ▸ Ideal.zero_mem _)
  let v : V := m.toCotangent ⟨x, hx⟩
  have hv : v ≠ 0 := fun h ↦ hx2 ((Ideal.toCotangent_eq_zero m ⟨x, hx⟩).mp h)
  let N : Submodule κ V := Submodule.span κ {v}
  have hrank : Module.finrank κ V = m.spanFinrank :=
    congrArg Cardinal.toNat (rank_cotangentSpace_eq_spanrank_maximalIdeal (R := R))
  have hN : Module.finrank κ N = 1 := finrank_span_singleton hv
  have hq : Module.finrank κ (V ⧸ N) + 1 = m.spanFinrank := by
    rw [← hrank, ← hN]
    exact Submodule.finrank_quotient_add_finrank N
  let bq := Module.finBasis κ (V ⧸ N)
  have hlift : ∀ i, ∃ y : m, N.mkQ (m.toCotangent y) = bq i := fun i ↦ by
    obtain ⟨w, hw⟩ := N.mkQ_surjective (bq i)
    obtain ⟨y, rfl⟩ := m.toCotangent_surjective w
    exact ⟨y, hw⟩
  choose y hy using hlift
  have hspanV : Submodule.span κ (m.toCotangent '' (Set.range y ∪ {⟨x, hx⟩})) = ⊤ := by
    rw [Set.image_union, Set.image_singleton, Submodule.span_union, sup_comm]
    rw [← Submodule.map_mkQ_eq_top]
    rw [Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    have : (N.mkQ ∘ m.toCotangent ∘ y) = bq := funext hy
    rw [this]
    exact bq.span_eq
  have hspanR : Submodule.span R (Set.range y ∪ {⟨x, hx⟩}) = ⊤ :=
    CotangentSpace.span_image_eq_top_iff.mp hspanV
  have hm : Ideal.span (Subtype.val '' (Set.range y ∪ {⟨x, hx⟩}) : Set R) = m := by
    have h := congrArg (Submodule.map m.subtype) hspanR
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
    exact h
  let T : Finset (R ⧸ Ideal.span {x}) := Finset.univ.image fun i ↦ f (y i)
  have hm' : maximalIdeal (R ⧸ Ideal.span {x}) = Ideal.span (T : Set (R ⧸ Ideal.span {x})) := by
    rw [← map_maximalIdeal_of_surjective f hf]
    change m.map f = _
    rw [← hm, Ideal.map_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨z, hz | hz, rfl⟩, rfl⟩
      · obtain ⟨i, rfl⟩ := hz
        exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      · rw [Set.mem_singleton_iff.mp hz]
        have : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
        change f x ∈ _
        rw [this]
        exact Ideal.zero_mem _
    · apply Ideal.span_mono
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      exact ⟨_, ⟨y i, Or.inl ⟨i, rfl⟩, rfl⟩, rfl⟩
  have hgen : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ Module.finrank κ (V ⧸ N) := by
    rw [hm']
    refine (Submodule.spanFinrank_span_le_ncard_of_finite T.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  have hlt : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank < m.spanFinrank := by omega
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, hlt⟩
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim (x := x)
    (IsRegular.of_ne_zero hx0).left.isSMulRegular hx
  have h1 : (m.spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hdim' : ((maximalIdeal (R ⧸ Ideal.span {x})).height : WithBot ℕ∞) + 1 =
      (m.spanFinrank : WithBot ℕ∞) := by
    rw [maximalIdeal_height_eq_ringKrullDim, hdim, h1]
  have hdim'' : (maximalIdeal (R ⧸ Ideal.span {x})).height + 1 = (m.spanFinrank : ℕ∞) := by
    exact_mod_cast hdim'
  rw [← maximalIdeal_height_eq_ringKrullDim]
  have h2 : ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : ℕ∞) + 1 ≤
      (maximalIdeal (R ⧸ Ideal.span {x})).height + 1 := by
    rw [hdim'']
    exact_mod_cast hlt
  exact_mod_cast (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h2

/-- The hypersurface reduction with an abstract component inequality on the quotient. -/
lemma intersection_height_of_hypersurface_general [IsRegularLocalRing R] (a p : Ideal R)
    [a.IsPrime] [p.IsPrime] {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes)
    (x : R) (hx : x ≠ 0) (hxa : x ∈ a)
    (H : ∀ (a' p' : Ideal (R ⧸ Ideal.span {x})) [a'.IsPrime] [p'.IsPrime]
      {b' : Ideal (R ⧸ Ideal.span {x})}, b' ∈ (a' ⊔ p').minimalPrimes →
        b'.height ≤ a'.height + p'.height) :
    b.height ≤ a.height + p.height := by
  let I := Ideal.span {x}
  let f := Ideal.Quotient.mk I
  have ha : I ≤ a := (Ideal.span_singleton_le_iff_mem a).mpr hxa
  have hab : a ≤ b := le_sup_left.trans hb.le
  have hIb := ha.trans hab
  have := hb.isPrime
  obtain ⟨q,hq,hqb⟩ := Ideal.exists_minimalPrimes_le (sup_le (le_sup_right.trans hb.le : p ≤ b) hIb)
  have := hq.isPrime
  have hIq : I ≤ q := le_sup_right.trans hq.le
  have hb' : b ∈ (a ⊔ q).minimalPrimes := ⟨⟨inferInstance,sup_le hab hqb⟩, fun t ht hle ↦
    hb.2 ⟨ht.1,(sup_le_sup_left (le_sup_left.trans hq.le : p ≤ q) a).trans ht.2⟩ hle⟩
  have hm : b.map f ∈ (a.map f ⊔ q.map f).minimalPrimes := by
    rw [← Ideal.map_sup, Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, sup_eq_left.mpr (ha.trans le_sup_left)]
    exact ⟨_,hb',rfl⟩
  have : (a.map f).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime ha
  have : (q.map f).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIq
  have hdown := H (a.map f) (q.map f) hm
  have hI : I.spanFinrank ≤ 1 := by
    simpa [I] using Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton x)
  have hI' : (I.spanFinrank : ℕ∞) ≤ 1 := by exact_mod_cast hI
  have : IsDomain R := regularLocal_isDomain
  have drop (t : Ideal R) [t.IsPrime] (hle : I ≤ t) : (t.map f).height + 1 ≤ t.height := by
    have := Ideal.isPrime_map_quotientMk_of_isPrime hle
    have he := height_drop_regular f Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero hx)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)) (t.map f)
    rwa [Ideal.comap_map_mk hle] at he
  have hcut : (q.map f).height ≤ p.height := (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    ((drop q hIq).trans ((height_component_le_add_equations p I hq).trans (add_le_add_right hI' _)))
  calc
    b.height ≤ (b.map f).height + I.spanFinrank := Ideal.height_le_height_add_spanFinrank_of_le hIb
    _ ≤ ((a.map f).height + (q.map f).height) + 1 := add_le_add hdown hI'
    _ = ((a.map f).height + 1) + (q.map f).height := by ac_rfl
    _ ≤ _ := add_le_add (drop a ha) hcut

/-- If one of the primes contains a regular parameter, cut by it and use the
inequality in the regular quotient of smaller dimension. -/
lemma intersection_height_of_parameter (n : ℕ) (H : SmallClosedPoint n) [IsRegularLocalRing R]
    (hn : (maximalIdeal R).spanFinrank ≤ n) (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes) (x : R) (hxa : x ∈ a)
    (hx2 : x ∉ maximalIdeal R ^ 2) : b.height ≤ a.height + p.height := by
  have hxm : x ∈ maximalIdeal R := le_maximalIdeal (Ideal.IsPrime.ne_top ‹a.IsPrime›) hxa
  obtain ⟨hreg, hgen⟩ := regular_quotient_parameter hxm hx2
  apply intersection_height_of_hypersurface_general a p hb x
    (fun h ↦ hx2 (h ▸ Ideal.zero_mem _)) hxa
  intro a' p' _ _ b' hb'
  exact intersection_height_of_small n H (lt_of_lt_of_le hgen hn) a' p' hb'

/-- A presentation by a power series ring over a discrete valuation ring. -/
def HasDVRSeriesModel (D : Type) [CommRing D] : Prop :=
  ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (d : ℕ),
    Nonempty (D ≃+* MvPowerSeries (Fin d) V)

lemma closedPointHeight_DVR_model [IsLocalRing R] (hm : HasDVRSeriesModel R) : ClosedPointHeight R := by
  obtain ⟨V, _, _, _, n, ⟨e⟩⟩ := hm
  apply closedPointHeight_of_equiv e
  intro a p _ _ hr
  apply intersection_height_DVR_series V n a p
  rw [← Ideal.radical_minimalPrimes, hr, Ideal.minimalPrimes_eq_subsingleton_self]
  rfl



private abbrev quotientPowerMap (f : R →+* S) (I : Ideal R) (n : ℕ) :=
  Ideal.quotientMap ((I.map f)^n) f (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow f I n).le)

private lemma flat_quotientPowerMap (f : R →+* S) (hf : f.Flat) (I : Ideal R) (n : ℕ) :
    (quotientPowerMap f I n).Flat := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  let L := I^n
  have h : (algebraMap (R ⧸ L) (S ⧸ L.map (algebraMap R S))).Flat :=
    RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S L).toLinearEquiv)
  let e := Ideal.quotEquivOfEq (Ideal.map_pow f I n)
  rw [show quotientPowerMap f I n = e.toRingHom.comp (algebraMap (R ⧸ L) (S ⧸ L.map (algebraMap R S))) from
    RingHom.ext fun x ↦ by obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x; rfl]
  exact h.comp (RingHom.Flat.of_bijective e.bijective)

private lemma square_zero_transition (I : Ideal R) (n : ℕ) :
    (RingHom.ker (Ideal.Quotient.factorPow I (Nat.le_succ (n+1))))^2 = ⊥ := by
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, ← pow_mul]
  exact eq_bot_mono (Ideal.map_mono (Ideal.pow_le_pow_right (by omega))) (Ideal.map_quotient_self _)

/-- Flatness and formal smoothness on the special fiber give formal smoothness at every
positive level of the adic filtration. -/
lemma formallySmooth_quotient_powers (f : R →+* S) (hf : f.Flat) (I : Ideal R)
    (hs : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).FormallySmooth) (n : ℕ) :
    (quotientPowerMap f I (n+1)).FormallySmooth := by
  induction n with
  | zero =>
    let e := Ideal.quotEquivOfEq (pow_one I)
    let d := Ideal.quotEquivOfEq (pow_one (I.map f))
    have he : quotientPowerMap f I 1 = d.symm.toRingHom.comp
        ((Ideal.quotientMap (I.map f) f Ideal.le_comap_map).comp e.toRingHom) :=
      RingHom.ext fun x ↦ by obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
    rw [he]
    exact ((RingHom.FormallySmooth.of_bijective e.bijective).comp hs).comp (.of_bijective d.symm.bijective)
  | succ n ih =>
    let F := quotientPowerMap f I (n+2)
    let u := Ideal.Quotient.factorPow I (Nat.le_succ (n+1))
    let v := Ideal.Quotient.factorPow (I.map f) (Nat.le_succ (n+1))
    apply RingHom.FormallySmooth.of_flat_of_ker_eq_map_of_square_zero F (flat_quotientPowerMap f hf I _)
      u v _ (Ideal.Quotient.factor_surjective _) (Ideal.Quotient.factor_surjective _) _ (square_zero_transition I n) _ ih
    · apply RingHom.ext
      intro x
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    · dsimp only [u,v,Ideal.Quotient.factorPow]
      rw [Ideal.Quotient.factor_ker, Ideal.Quotient.factor_ker, Ideal.map_map, ← Ideal.map_pow f I (n+1), Ideal.map_map]
      rfl

private lemma smooth_square_lift {A B C D : Type} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] (u : A →+* B) (h : u.FormallySmooth)
    (v : C →+* D) (hv : Function.Surjective v) (hn : IsNilpotent (RingHom.ker v))
    (a : A →+* C) (b : B →+* D) (hc : b.comp u = v.comp a) :
    ∃ c : B →+* C, c.comp u = a ∧ v.comp c = b := by
  let := u.toAlgebra
  let := a.toAlgebra
  let := (v.comp a).toAlgebra
  have : Algebra.FormallySmooth A B := h
  let b' : B →ₐ[A] D := { b with commutes' := DFunLike.congr_fun hc }
  let v' : C →ₐ[A] D := { v with commutes' := fun _ ↦ rfl }
  let c := Algebra.FormallySmooth.liftOfSurjective b' v' hv hn
  exact ⟨c.toRingHom, RingHom.ext c.commutes, RingHom.ext
    (Algebra.FormallySmooth.liftOfSurjective_apply b' v' hv hn)⟩

private lemma adic_lift_step {T : Type} [CommRing T] (f : R →+* S) (I : Ideal R)
    (u : R →+* T) (J : Ideal T) (hle : I.map u ≤ J) (n : ℕ)
    (hs : (quotientPowerMap f I (n+2)).FormallySmooth)
    (g : S →+* T ⧸ J^(n+1)) (hg : g.comp f = (Ideal.Quotient.mk _).comp u) :
    ∃ h : S →+* T ⧸ J^(n+2), h.comp f = (Ideal.Quotient.mk _).comp u ∧
      (Ideal.Quotient.factorPow J (Nat.le_succ (n+1))).comp h = g := by
  let a := Ideal.quotientMap (J^(n+2)) u (Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_pow]; exact pow_le_pow_left' hle _ : (I^(n+2)).map u ≤ _))
  have hk : (I.map f)^(n+2) ≤ RingHom.ker g := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap, RingHom.comap_ker, hg, ← RingHom.comap_ker]
    rw [Ideal.mk_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (pow_le_pow_left' hle _).trans (Ideal.pow_le_pow_right (Nat.le_succ _))
  let b := Ideal.Quotient.lift _ g hk
  let v := Ideal.Quotient.factorPow J (Nat.le_succ (n+1))
  obtain ⟨c,hc,hd⟩ := smooth_square_lift _ hs v (Ideal.Quotient.factor_surjective _)
    ⟨2,square_zero_transition J n⟩ a b (RingHom.ext fun x ↦ by
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact DFunLike.congr_fun hg r)
  exact ⟨c.comp (Ideal.Quotient.mk _), RingHom.ext fun r ↦ DFunLike.congr_fun hc (Ideal.Quotient.mk _ r),
    RingHom.ext fun s ↦ DFunLike.congr_fun hd (Ideal.Quotient.mk _ s)⟩

private lemma adic_lift_family {T : Type} [CommRing T] (f : R →+* S) (hf : f.Flat)
    (I : Ideal R) (hs : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).FormallySmooth)
    (u : R →+* T) (J : Ideal T) (hle : I.map u ≤ J)
    (g : S →+* T ⧸ J) (hg : g.comp f = (Ideal.Quotient.mk J).comp u) :
    ∃ F : (n : ℕ) → S →+* T ⧸ J^n,
      (∀ {m n} (hmn : m ≤ n), (Ideal.Quotient.factorPow J hmn).comp (F n) = F m) ∧
      (∀ n, (F n).comp f = (Ideal.Quotient.mk _).comp u) ∧
      (Ideal.Quotient.factor (show J^1 ≤ J by simp)).comp (F 1) = g := by
  let L (n : ℕ) := {v : S →+* T ⧸ J^n // v.comp f = (Ideal.Quotient.mk _).comp u}
  let e := Ideal.quotEquivOfEq (pow_one J)
  let first : L 1 := ⟨e.symm.toRingHom.comp g, RingHom.ext fun r ↦ congrArg e.symm (DFunLike.congr_fun hg r)⟩
  have step (n : ℕ) (v : L (n+1)) := adic_lift_step f I u J hle n
    (formallySmooth_quotient_powers f hf I hs (n+1)) v.val v.property
  let seq : (n : ℕ) → L (n+1) := Nat.rec first fun n v ↦ ⟨(step n v).choose,(step n v).choose_spec.1⟩
  let F : (n : ℕ) → S →+* T ⧸ J^n
    | 0 => (Ideal.Quotient.factorPow J (Nat.zero_le 1)).comp first.val
    | n+1 => (seq n).val
  have succ (n : ℕ) : (Ideal.Quotient.factorPow J n.le_succ).comp (F (n+1)) = F n := by
    cases n with
    | zero => rfl
    | succ n => exact (step n (seq n)).choose_spec.2
  have compat {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow J hmn).comp (F n) = F m := by
    induction n, hmn using Nat.le_induction with
    | base => simp [Ideal.Quotient.factorPow]
    | succ n h ih =>
      have he : Ideal.Quotient.factorPow J (Nat.le_succ_of_le h) =
          (Ideal.Quotient.factorPow J h).comp (Ideal.Quotient.factorPow J n.le_succ) :=
        (Ideal.Quotient.factor_comp _ _).symm
      rw [he, RingHom.comp_assoc, succ, ih]
  refine ⟨F,compat,?_,RingHom.ext fun x ↦ e.apply_symm_apply _⟩
  intro n
  cases n with
  | zero => exact RingHom.ext fun r ↦ congrArg (Ideal.Quotient.factorPow J (Nat.zero_le 1)) (DFunLike.congr_fun first.property r)
  | succ n => exact (seq n).property

lemma adic_lift_of_flat_smooth_fiber {T : Type} [CommRing T] (f : R →+* S) (hf : f.Flat)
    (I : Ideal R) (hs : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).FormallySmooth)
    (u : R →+* T) (J : Ideal T) [IsAdicComplete J T] (hle : I.map u ≤ J)
    (g : S →+* T ⧸ J) (hg : g.comp f = (Ideal.Quotient.mk J).comp u) :
    ∃ h : S →+* T, h.comp f = u ∧ (Ideal.Quotient.mk J).comp h = g := by
  obtain ⟨F,compat,hbase,hfirst⟩ := adic_lift_family f hf I hs u J hle g hg
  let G := AdicCompletion.liftRingHom J F compat
  let d := (AdicCompletion.ofAlgEquiv J).symm
  refine ⟨d.toRingHom.comp G, RingHom.ext fun r ↦ ?_, RingHom.ext fun s ↦ ?_⟩
  · apply d.symm.injective
    change d.symm (d _) = _
    rw [d.symm_apply_apply]
    apply AdicCompletion.ext_evalₐ
    intro n
    simp only [G, AdicCompletion.evalₐ_liftRingHom]
    exact DFunLike.congr_fun (hbase n) r
  · change Ideal.Quotient.mk J (d (G s)) = _
    rw [AdicCompletion.mk_ofAlgEquiv_symm_eq_evalOneₐ, ← AdicCompletion.factorₐ_evalₐ_one]
    simp only [G, AdicCompletion.evalₐ_liftRingHom]
    exact DFunLike.congr_fun hfirst s

/-- Lift a specified residue map from an unramified coefficient domain, including
the case of an imperfect residue field. -/
private lemma unramified_quotient_family [IsLocalRing R] [IsDomain R] [CharZero R]
    (p : ℕ) [Fact p.Prime] (hm : maximalIdeal R = Ideal.span {(p : R)})
    (J : Ideal S) (hp : (p : S) ∈ J) (i : ResidueField R →+* S ⧸ J) :
    ∃ F : (n : ℕ) → R →+* S ⧸ J^n,
      (∀ {m n} (h : m ≤ n),(Ideal.Quotient.factorPow J h).comp (F n) = F m) ∧
      (Ideal.Quotient.factor (show J^1 ≤ J by simp)).comp (F 1) = i.comp (residue R) := by
  let I := Ideal.span {(p : ℤ)}
  let f := algebraMap ℤ R
  let u := algebraMap ℤ S
  have he : I.map f = maximalIdeal R := by simp [I, f, Ideal.map_span, hm]
  let e := Int.quotientSpanNatEquivZMod p
  let d := Ideal.quotEquivOfEq he
  let F := Ideal.quotientMap (I.map f) f Ideal.le_comap_map
  let z : ZMod p →+* ResidueField R := d.toRingHom.comp (F.comp e.symm.toRingHom)
  let : Algebra (ZMod p) (ResidueField R) := z.toAlgebra
  have hz : z.FormallySmooth := formallySmooth_zmod_field p (ResidueField R)
  have heq : F = d.symm.toRingHom.comp (z.comp e.toRingHom) :=
    RingHom.ext fun x ↦ by change _ = d.symm (d (F (e.symm (e x)))); simp
  have hs : F.FormallySmooth := heq ▸ ((RingHom.FormallySmooth.of_bijective e.bijective).comp hz).comp
    (.of_bijective d.symm.bijective)
  have hle : I.map u ≤ J := by simpa [I,u,Ideal.map_span, Ideal.span_singleton_le_iff_mem] using hp
  obtain ⟨F,hF,_,h₁⟩ := adic_lift_family f (RingHom.flat_algebraMap_iff.mpr inferInstance)
    I hs u J hle (i.comp (residue R)) (Subsingleton.elim _ _)
  exact ⟨F,hF,h₁⟩

lemma lift_unramified_coefficients [IsLocalRing R] [IsDomain R] [CharZero R]
    (p : ℕ) [Fact p.Prime] (hm : maximalIdeal R = Ideal.span {(p : R)})
    (J : Ideal S) [IsAdicComplete J S] (hp : (p : S) ∈ J) (i : ResidueField R →+* S ⧸ J) :
    ∃ c : R →+* S, (Ideal.Quotient.mk J).comp c = i.comp (residue R) := by
  let I := Ideal.span {(p : ℤ)}
  let f := algebraMap ℤ R
  let u := algebraMap ℤ S
  have he : I.map f = maximalIdeal R := by simp [I, f, Ideal.map_span, hm]
  let e := Int.quotientSpanNatEquivZMod p
  let d := Ideal.quotEquivOfEq he
  let F := Ideal.quotientMap (I.map f) f Ideal.le_comap_map
  let z : ZMod p →+* ResidueField R := d.toRingHom.comp (F.comp e.symm.toRingHom)
  let : Algebra (ZMod p) (ResidueField R) := z.toAlgebra
  have hz : z.FormallySmooth := formallySmooth_zmod_field p (ResidueField R)
  have heq : F = d.symm.toRingHom.comp (z.comp e.toRingHom) :=
    RingHom.ext fun x ↦ by change _ = d.symm (d (F (e.symm (e x)))); simp
  have hs : F.FormallySmooth := heq ▸ ((RingHom.FormallySmooth.of_bijective e.bijective).comp hz).comp
    (.of_bijective d.symm.bijective)
  have hle : I.map u ≤ J := by simpa [I,u,Ideal.map_span, Ideal.span_singleton_le_iff_mem] using hp
  obtain ⟨c,_,hc⟩ := adic_lift_of_flat_smooth_fiber f (RingHom.flat_algebraMap_iff.mpr inferInstance)
    I hs u J hle (i.comp (residue R)) (Subsingleton.elim _ _)
  exact ⟨c,hc⟩

section CohenConstruction
variable {B L : Type} [CommRing B] [Field L]

private lemma inverse_in_field_range {k A : Type} [Field k] [CommRing A] [Nontrivial A]
    (g : k →+* A) {x y : A} (hx : x ∈ g.range) (h : x*y=1) : y ∈ g.range := by
  obtain ⟨z,rfl⟩ := hx
  have hz : z ≠ 0 := by intro e; simp [e] at h
  refine ⟨z⁻¹,?_⟩
  calc
    g z⁻¹ = g z⁻¹ * (g z * y) := by rw [h,mul_one]
    _ = y := by rw [← mul_assoc,← map_mul, inv_mul_cancel₀ hz,map_one,one_mul]

private structure CoefficientStage (p : ℕ) (v : B →+* L) (K : Subfield L) where
  ring : Subring B
  mem_field : ∀ x ∈ ring, v x ∈ K
  onto : ∀ t : K, ∃ x ∈ ring, v x = t
  inverse_mem : ∀ x ∈ ring, ∀ y, x*y=1 → y ∈ ring
  products : ∀ x ∈ ring, v x = 0 → ∀ y ∈ ring, v y = 0 →
    ∃ z ∈ ring, x*y = (p : B)*z

private lemma refine_coefficient_stage (p : ℕ) [Fact p.Prime] [CharP L p]
    (v : B →+* L) (K : Subfield L) (C : CoefficientStage p v K) :
    ∃ D : CoefficientStage p v K, D.ring ≤ C.ring ∧
      (∀ x ∈ C.ring, (p : B)*x ∈ D.ring) ∧
      ∀ x ∈ D.ring, v x = 0 → ∃ z ∈ C.ring, x = (p : B)*z := by
  let c : C.ring →+* K := (v.comp C.ring.subtype).codRestrict K fun x ↦ C.mem_field x x.2
  have hc : Function.Surjective c := fun t ↦ by
    obtain ⟨x,hx,ht⟩ := C.onto t
    exact ⟨⟨x,hx⟩,Subtype.ext ht⟩
  let I := Ideal.span {(p : C.ring)}
  let q := Ideal.Quotient.mk I
  have hp0 : c (p : C.ring) = 0 := by rw [map_natCast]; exact CharP.cast_eq_zero K p
  have hIc : I ≤ RingHom.ker c := (Ideal.span_singleton_le_iff_mem _).mpr hp0
  let u := Ideal.Quotient.lift I c hIc
  have hu : Function.Surjective u := fun t ↦ by obtain ⟨x,rfl⟩ := hc t; exact ⟨q x,rfl⟩
  have : Nontrivial (C.ring ⧸ I) := u.domain_nontrivial
  have : CharP (C.ring ⧸ I) p := by
    have H : (p : C.ring ⧸ I) = 0 := (map_natCast q p) ▸ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    obtain ⟨n,hn⟩ := CharP.exists (C.ring ⧸ I)
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp ((CharP.cast_eq_zero_iff _ n p).mp H) with e | e
    · exact False.elim (one_ne_zero (show (1 : C.ring ⧸ I) = 0 by simpa [e] using CharP.cast_eq_zero (C.ring ⧸ I) n))
    · exact e ▸ hn
  have hn : (RingHom.ker u)^2 = ⊥ := by
    rw [pow_two,eq_bot_iff]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : v a = 0 := congrArg Subtype.val (show c a = 0 from hx)
    have hb : v b = 0 := congrArg Subtype.val (show c b = 0 from hy)
    obtain ⟨z,hz,he⟩ := C.products a a.2 ha b b.2 hb
    apply Ideal.mem_bot.mpr
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨⟨z,hz⟩,Subtype.ext he⟩
  let e := RingHom.quotientKerEquivOfSurjective hu
  obtain ⟨g,hg⟩ := field_lift_square_zero p K _ _ hn (RingHom.ker_ne_top u) e.symm.toRingHom
  have hgu (t : K) : u (g t) = t := (congrArg e (DFunLike.congr_fun hg t)).trans (e.apply_symm_apply t)
  let A := g.range.comap q
  let D := A.map C.ring.subtype
  have hDC : D ≤ C.ring := fun x ⟨a,_,he⟩ ↦ he ▸ a.2
  have hpD (x : B) (hx : x ∈ C.ring) : (p : B)*x ∈ D := by
    refine ⟨(p : C.ring)*⟨x,hx⟩,?_,rfl⟩
    change q _ ∈ g.range
    rw [map_mul, show q (p : C.ring) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),zero_mul]
    exact g.range.zero_mem
  have hdiv (x : B) (hx : x ∈ D) (hv : v x = 0) : ∃ z ∈ C.ring, x = (p : B)*z := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨t,ht⟩ := (show q a ∈ g.range from ha)
    have heq : t = 0 := (hgu t).symm.trans (by rw [ht]; exact Subtype.ext hv)
    have hq : q a = 0 := ht.symm.trans (heq ▸ map_zero g)
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    exact ⟨z,z.2,congrArg Subtype.val hz⟩
  refine ⟨⟨D,fun x hx ↦ C.mem_field x (hDC hx),?_,?_,?_⟩,hDC,hpD,hdiv⟩
  · intro t
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (g t)
    exact ⟨x,⟨x,⟨t,hx.symm⟩,rfl⟩,congrArg Subtype.val ((congrArg u hx).trans (hgu t))⟩
  · intro x hx y he
    obtain ⟨a,ha,rfl⟩ := hx
    let b : C.ring := ⟨y,C.inverse_mem a a.2 y he⟩
    exact ⟨b,inverse_in_field_range g ha (show q a*q b=1 by rw [← map_mul,show a*b=1 from Subtype.ext he,map_one]),rfl⟩
  · intro x hx hv y hy hw
    obtain ⟨a,ha,rfl⟩ := hdiv x hx hv
    obtain ⟨b,hb,rfl⟩ := hdiv y hy hw
    exact ⟨p*(a*b),hpD _ (C.ring.mul_mem ha hb),by ring⟩

private lemma coefficient_intersection (p : ℕ) [Fact p.Prime] [CharP L p]
    (v : B →+* L) (hv : Function.Surjective v)
    (hk : RingHom.ker v = Ideal.span {(p : B)}) (K : Subfield L)
    [IsAdicComplete (Ideal.span {(p : B)}) B] [IsDomain B] (hp : (p : B) ≠ 0) :
    ∃ D : Subring B, (∀ x ∈ D, v x ∈ K) ∧ (∀ t : K, ∃ x ∈ D, v x = t) ∧
      (∀ x ∈ D, ∀ y, x*y=1 → y ∈ D) ∧ (∀ y : B, (p : B)*y ∈ D → y ∈ D) := by
  let I := Ideal.span {(p : B)}
  have hzero : v (p : B) = 0 := by rw [map_natCast,CharP.cast_eq_zero]
  let C₀ := K.toSubring.comap v
  have div {x : B} (h : v x = 0) : ∃ a : B, x = p*a :=
    Ideal.mem_span_singleton.mp (hk ▸ (show x ∈ RingHom.ker v from h))
  have p_mem (x : B) : (p : B)*x ∈ C₀ := by
    change v _ ∈ K
    rw [map_mul,hzero,zero_mul]; exact K.zero_mem
  let first : CoefficientStage p v K := {
    ring := C₀
    mem_field := fun _ h ↦ h
    onto := fun t ↦ by obtain ⟨x,hx⟩ := hv t; exact ⟨x,show v x ∈ K from hx ▸ t.2,hx⟩
    inverse_mem := fun x hx y h ↦ by
      change v y ∈ K
      have hh : v x * v y = 1 := by rw [← map_mul,h,map_one]
      have h0 : v x ≠ 0 := fun h ↦ by simp [h] at hh
      have he : v y = (v x)⁻¹ := by field_simp [h0]; simpa [mul_comm] using hh
      exact he ▸ K.inv_mem hx
    products := fun x _ hx y _ hy ↦ by
      obtain ⟨a,rfl⟩ := div hx
      obtain ⟨b,rfl⟩ := div hy
      exact ⟨p*(a*b),p_mem _,by ring⟩ }
  let step := refine_coefficient_stage p v K
  let C : ℕ → CoefficientStage p v K := Nat.rec first fun _ A ↦ (step A).choose
  have down (n : ℕ) : (C (n+1)).ring ≤ (C n).ring := (step (C n)).choose_spec.1
  have times (n : ℕ) := (step (C n)).choose_spec.2.1
  have divide (n : ℕ) := (step (C n)).choose_spec.2.2
  have thick (n : ℕ) : ∀ x : B, (p : B)^(n+1)*x ∈ (C n).ring := by
    induction n with
    | zero => simpa [C,first] using p_mem
    | succ n ih =>
      intro x
      rw [pow_succ',mul_assoc]
      exact times n _ (ih x)
  have near (n : ℕ) : ∀ x ∈ (C n).ring, ∃ y ∈ (C (n+1)).ring, x-y ∈ I^(n+1) := by
    induction n with
    | zero =>
      intro x hx
      obtain ⟨y,hy,he⟩ := (C 1).onto ⟨v x,(C 0).mem_field x hx⟩
      exact ⟨y,hy,by rw [pow_one,show I = RingHom.ker v from hk.symm]; change v (x-y)=0; rw [map_sub,he]; simp⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y,hy,he⟩ := (C (n+2)).onto ⟨v x,(C (n+1)).mem_field x hx⟩
      have hm := (C (n+1)).ring.sub_mem hx (down (n+1) hy)
      obtain ⟨a,ha,hd⟩ := divide n (x-y) hm (by rw [map_sub,he]; simp)
      obtain ⟨b,hb,hab⟩ := ih a ha
      refine ⟨y+p*b,(C (n+2)).ring.add_mem hy (times (n+1) _ hb),?_⟩
      have hh : x-(y+p*b) = p*(a-b) := by rw [mul_sub,← hd]; ring
      rw [hh,pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hab
  let D := ⨅ n, (C n).ring
  have memD {x : B} : x ∈ D ↔ ∀ n, x ∈ (C n).ring := Subring.mem_iInf
  refine ⟨D,fun x hx ↦ (C 0).mem_field x (memD.mp hx 0),?_,
    fun x hx y h ↦ memD.mpr fun n ↦ (C n).inverse_mem x (memD.mp hx n) y h,?_⟩
  · intro t
    obtain ⟨x,hx,ht⟩ := (C 0).onto t
    let a : (n : ℕ) → (C n).ring := Nat.rec (⟨x,hx⟩ : (C 0).ring) fun n z ↦
      ⟨(near n z z.2).choose,(near n z z.2).choose_spec.1⟩
    let f (n : ℕ) : B := (a n).val
    have hs (n : ℕ) : f n - f (n+1) ∈ I^(n+1) := (near n (a n).val (a n).2).choose_spec.2
    have hmn {m n : ℕ} (h : m ≤ n) : f m - f n ∈ I^m := by
      induction n,h using Nat.le_induction with
      | base => simp
      | succ n h ih =>
        rw [show f m - f (n+1) = (f m-f n)+(f n-f (n+1)) by abel]
        exact (I^m).add_mem ih (Ideal.pow_le_pow_right (Nat.le_succ_of_le h) (hs n))
    obtain ⟨z,hz⟩ := (inferInstance : IsPrecomplete I B).prec (f := f) fun h ↦ by
      simpa only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top] using hmn h
    have H (n : ℕ) : f n-z ∈ I^n := by simpa only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top] using hz n
    have hlim (n : ℕ) : f (n+1)-z ∈ (C n).ring := by
      obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (show f (n+1)-z ∈ Ideal.span {(p:B)^(n+1)} from
        (Ideal.span_singleton_pow (p:B) (n+1)) ▸ H (n+1))
      exact hw ▸ thick n w
    refine ⟨z,memD.mpr fun n ↦ ?_,?_⟩
    · have h := (C n).ring.sub_mem (down n (a (n+1)).2) (hlim n)
      simpa [f] using h
    · have h : f 0 - z ∈ I := by
        rw [show f 0-z = (f 0-f 1)+(f 1-z) by abel]
        exact I.add_mem (by simpa using hs 0) (by simpa using H 1)
      have : v (f 0-z) = 0 := (show f 0-z ∈ RingHom.ker v from hk.symm ▸ h)
      rw [map_sub,sub_eq_zero] at this
      exact this.symm.trans ht
  · intro y hy
    refine memD.mpr fun n ↦ ?_
    obtain ⟨z,hz,he⟩ := divide n _ (memD.mp hy (n+1)) (by rw [map_mul,hzero,zero_mul])
    exact (mul_left_cancel₀ hp he).symm ▸ hz

/-- Every field of characteristic p is the residue field of a mixed-characteristic
discrete valuation ring with uniformizer p. -/
lemma exists_coefficient_DVR (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (_ : CharZero V),
      maximalIdeal V = Ideal.span {(p : V)} ∧ Nonempty (ResidueField V ≃+* k) := by
  let L := AlgebraicClosure k
  let B := WittVector p L
  let i := algebraMap k L
  let K := i.fieldRange
  let v : B →+* L := WittVector.constantCoeff
  have hp : Irreducible (p : B) := WittVector.irreducible p
  obtain ⟨D,hK,honto,hinv,hsat⟩ := coefficient_intersection p v (WittVector.constantCoeff_surjective p)
    WittVector.ker_constantCoeff K hp.ne_zero
  have hlocal : IsLocalHom D.subtype := ⟨fun x hx ↦ by
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
    exact isUnit_iff_exists_inv.mpr ⟨⟨y,hinv x x.2 _ hy⟩,Subtype.ext hy⟩⟩
  have hirr : Irreducible (p : D) := ⟨fun h ↦ hp.not_isUnit (h.map D.subtype),
    fun y z he ↦ (hp.isUnit_or_isUnit (congrArg Subtype.val he)).imp
      ((isUnit_map_iff D.subtype y).mp) ((isUnit_map_iff D.subtype z).mp)⟩
  have hpow (n : ℕ) (y : B) (h : (p : B)^n*y ∈ D) : y ∈ D := by
    induction n with
    | zero => simpa using h
    | succ n ih => exact ih (hsat _ (by simpa only [pow_succ',mul_assoc] using h))
  have : IsDiscreteValuationRing D := by
    apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    refine ⟨(p : D),hirr,?_⟩
    intro x hx
    obtain ⟨n,b,hb⟩ := WittVector.exists_eq_pow_p_mul' (x : B) (fun h ↦ hx (Subtype.ext h))
    let y : D := ⟨b,hpow n b (hb ▸ x.2)⟩
    have hu : IsUnit y := (isUnit_map_iff D.subtype y).mp b.isUnit
    exact ⟨n,hu.unit,Subtype.ext (show (p : B)^n * (hu.unit : D).val = (x:B) by rw [hu.unit_spec]; exact hb.symm)⟩
  let g : D →+* K := (v.comp D.subtype).codRestrict K fun x ↦ hK x x.2
  have hsur : Function.Surjective g := fun t ↦ by
    obtain ⟨x,hx,he⟩ := honto t
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hker : RingHom.ker g = maximalIdeal D := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective g hsur)
  let e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsur)
  let d : k →+* K := i.codRestrict K fun x ↦ ⟨x,rfl⟩
  have hd : Function.Surjective d := fun x ↦ by obtain ⟨a,ha⟩ := x.property; exact ⟨a,Subtype.ext ha⟩
  have : CharZero D := by
    obtain ⟨n,hn⟩ := CharP.exists D
    rcases CharP.char_is_prime_or_zero D n with hn' | rfl
    · have h := congrArg (v.comp D.subtype) (CharP.cast_eq_zero D n)
      rw [map_natCast,map_zero,CharP.cast_eq_zero_iff L p] at h
      rcases (Nat.dvd_prime hn').mp h with h | h
      · exact False.elim ((Fact.out : p.Prime).ne_one h)
      · exact False.elim (hirr.ne_zero (h ▸ CharP.cast_eq_zero D n))
    · exact CharP.charP_to_charZero _
  exact ⟨D,_,inferInstance,inferInstance,inferInstance,hirr.maximalIdeal_eq,⟨e.trans (RingEquiv.ofBijective d ⟨d.injective,hd⟩).symm⟩⟩
end CohenConstruction

lemma complete_coefficient_DVR (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (_ : CharZero V)
      (_ : IsAdicComplete (maximalIdeal V) V),
      maximalIdeal V = Ideal.span {(p : V)} ∧ Nonempty (ResidueField V ≃+* k) := by
  obtain ⟨D,_,_,_,_,hm,⟨e⟩⟩ := exists_coefficient_DVR p k
  let V := AdicCompletion (maximalIdeal D) D
  let j := algebraMap D V
  have : IsRegularLocalRing V := regular_completion
  have : IsDomain V := regularLocal_isDomain
  have hj : Function.Injective j := AdicCompletion.of_injective _ _
  have : CharZero V := ⟨fun a b h ↦ Nat.cast_injective (R := D) (hj (by simpa only [map_natCast] using h))⟩
  have hV : maximalIdeal V = Ideal.span {(p : V)} := by
    exact AdicCompletion.maximalIdeal_eq_map.trans ((congrArg (Ideal.map j) hm).trans (by rw [Ideal.map_span,Set.image_singleton,map_natCast]))
  have hnf : ¬IsField V := fun H ↦ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : V) ≠ 0)
    (Ideal.mem_bot.mp ((isField_iff_maximalIdeal_eq.mp H) ▸ (hV ▸ Ideal.mem_span_singleton_self _ : (p : V) ∈ maximalIdeal V)))
  have : IsDiscreteValuationRing V := ((IsDiscreteValuationRing.TFAE V hnf).out 4 0).mp
    (show (maximalIdeal V).IsPrincipal from ⟨_,hV⟩)
  let d := RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective D)
  exact ⟨V,_,inferInstance,inferInstance,inferInstance,inferInstance,hV,⟨d.symm.trans e⟩⟩

lemma absolute_coefficient_map [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (_ : CharZero V)
      (_ : IsAdicComplete (maximalIdeal V) V) (c : V →+* R) (_ : IsLocalHom c),
      maximalIdeal V = Ideal.span {(p : V)} ∧ Function.Surjective ((residue R).comp c) := by
  obtain ⟨V,_,_,_,_,_,hm,⟨e⟩⟩ := complete_coefficient_DVR p (ResidueField R)
  have hpR : (p : R) ∈ maximalIdeal R := by rw [← residue_eq_zero_iff,map_natCast]; exact CharP.cast_eq_zero _ p
  obtain ⟨c,hc⟩ := lift_unramified_coefficients p hm _ hpR e.toRingHom
  have : IsLocalHom c := ((local_hom_TFAE c).out 2 0).mp (by
    rw [hm,Ideal.map_span,Set.image_singleton,map_natCast,Ideal.span_singleton_le_iff_mem]; exact hpR)
  exact ⟨V,_,inferInstance,inferInstance,inferInstance,inferInstance,c,inferInstance,hm,hc ▸ e.surjective.comp residue_surjective⟩

private lemma realize_quotient_family {A C : Type} [CommRing A] [CommRing C] (N : Ideal C)
    (F : (n : ℕ) → A →+* C ⧸ N^n)
    (hF : ∀ {m n} (h : m ≤ n),(Ideal.Quotient.factorPow N h).comp (F n) = F m)
    (J : Ideal R) [IsAdicComplete J R] (u : C →+* R) (hu : N.map u ≤ J) :
    ∃ h : A →+* R, ∀ n x z, Ideal.Quotient.mk (N^n) z = F n x →
      Ideal.Quotient.mk (J^n) (h x) = Ideal.Quotient.mk (J^n) (u z) := by
  let q (n : ℕ) := Ideal.quotientMap (J^n) u (Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_pow]; exact pow_le_pow_left' hu n : (N^n).map u ≤ J^n))
  let G (n : ℕ) := (q n).comp (F n)
  have compat {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow J hmn).comp (G n) = G m := by
    apply RingHom.ext
    intro x
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (F n x)
    have h := DFunLike.congr_fun (hF hmn) x
    change Ideal.Quotient.factorPow N hmn (F n x) = F m x at h
    change Ideal.Quotient.factorPow J hmn (q n (F n x)) = q m (F m x)
    rw [← h,← hz]
    rfl
  let d := (AdicCompletion.ofAlgEquiv J).symm
  refine ⟨d.toRingHom.comp (AdicCompletion.liftRingHom J G compat),?_⟩
  intro n x z hz
  change Ideal.Quotient.mk _ (d _) = _
  rw [AdicCompletion.mk_ofAlgEquiv_symm,AdicCompletion.evalₐ_liftRingHom]
  change q n (F n x) = _
  rw [← hz]; rfl

/-- A specified map from a complete unramified coefficient DVR lifts along a
surjection of complete local rings. The residue field extension can be inseparable. -/
lemma lift_coefficient_presentation {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CharZero V] [IsAdicComplete (maximalIdeal V) V]
    (p : ℕ) [Fact p.Prime] (hm : maximalIdeal V = Ideal.span {(p : V)})
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [IsNoetherianRing S] [IsLocalRing S]
    (u : R →+* S) (hu : Function.Surjective u) (i : V →+* S) [IsLocalHom i] :
    ∃ g : V →+* R, u.comp g = i := by
  let C : Subring (R × V) := {
    carrier := {z | u z.1 = i z.2}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := fun {a b} ha hb ↦ by change u (a.1+b.1) = i (a.2+b.2); rw [map_add,map_add,ha,hb]
    mul_mem' := fun {a b} ha hb ↦ by change u (a.1*b.1) = i (a.2*b.2); rw [map_mul,map_mul,ha,hb]
    neg_mem' := fun {a} ha ↦ by change u (-a.1) = i (-a.2); rw [map_neg,map_neg,ha] }
  let b := (RingHom.fst R V).comp C.subtype
  let c := (RingHom.snd R V).comp C.subtype
  have hc : Function.Surjective c := fun x ↦ by
    obtain ⟨z,hz⟩ := hu (i x)
    exact ⟨⟨(z,x),hz⟩,rfl⟩
  let N := (maximalIdeal V).comap c
  let r := (residue V).comp c
  have hN : RingHom.ker r = N := by ext x; exact residue_eq_zero_iff (c x)
  let e := (Ideal.quotEquivOfEq hN.symm).trans (RingHom.quotientKerEquivOfSurjective (residue_surjective.comp hc))
  have hpm : (p : V) ∈ maximalIdeal V := hm ▸ Ideal.mem_span_singleton_self _
  have hpN : (p : C) ∈ N := show c (p : C) ∈ maximalIdeal V by rwa [map_natCast]
  obtain ⟨F,hF,hfirst⟩ := unramified_quotient_family p hm N hpN e.symm.toRingHom
  have : IsLocalHom u := IsLocalHom.of_surjective u hu
  have hNb : N.map b ≤ maximalIdeal R := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change b z ∈ maximalIdeal R
    rw [← maximalIdeal_comap u]
    change u (b z) ∈ maximalIdeal S
    rw [show u (b z) = i (c z) from z.2]
    exact map_nonunit i _ hz
  obtain ⟨h,hh⟩ := realize_quotient_family N F hF _ b hNb
  obtain ⟨a,ha⟩ := realize_quotient_family N F hF _ c Ideal.map_comap_le
  have hra : (residue V).comp a = residue V := RingHom.ext fun x ↦ by
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (F 1 x)
    have h₁ := congrArg (Ideal.Quotient.factor (show (maximalIdeal V)^1 ≤ _ from (pow_one _).le)) (ha 1 x z hz)
    change residue V (a x) = residue V (c z) at h₁
    have h₂ := DFunLike.congr_fun hfirst x
    change Ideal.Quotient.factor (show N^1 ≤ N by simp) (F 1 x) = e.symm (residue V x) at h₂
    rw [← hz] at h₂
    exact h₁.trans ((congrArg e h₂).trans (e.apply_symm_apply _))
  have hma : (maximalIdeal V).map a = maximalIdeal V := by rw [hm,Ideal.map_span,Set.image_singleton,map_natCast]
  have hsur : Function.Surjective a := by
    have : IsHausdorff ((maximalIdeal V).map a) V := by rw [hma]; infer_instance
    apply surjective_of_mk_map_comp_surjective a (I := maximalIdeal V)
    rw [hma]; exact hra ▸ residue_surjective
  have hinj : Function.Injective a := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hn
    have hk := eq_maximalIdeal ((RingHom.ker_isPrime a).isMaximal hn)
    have H : a (p : V) = 0 := (show (p : V) ∈ RingHom.ker a from hk ▸ hpm)
    rw [map_natCast] at H
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) H
  have H : u.comp h = i.comp a := RingHom.ext fun x ↦ by
    apply (IsHausdorff.eq_iff_smodEq (I := maximalIdeal S)).mpr
    intro n
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (F n x)
    have mapdiff {D : Type} [CommRing D] [IsLocalRing D] (g : D →+* S) [IsLocalHom g] {x y : D}
        (H : Ideal.Quotient.mk ((maximalIdeal D)^n) x = Ideal.Quotient.mk _ y) :
        g x - g y ∈ (maximalIdeal S)^n := by
      rw [← map_sub]
      have h := Ideal.mem_map_of_mem g (Ideal.Quotient.eq.mp H)
      rw [Ideal.map_pow] at h
      exact pow_le_pow_left' (map_maximalIdeal_le g) n h
    have H1 := mapdiff u (hh n x z hz)
    have H2 := mapdiff i (ha n x z hz)
    rw [show i (c z) = u (b z) from z.2.symm] at H2
    simpa only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,RingHom.comp_apply,sub_sub_sub_cancel_right]
      using ((maximalIdeal S)^n).sub_mem H1 H2
  let E := RingEquiv.ofBijective a ⟨hinj,hsur⟩
  exact ⟨h.comp E.symm.toRingHom,RingHom.ext fun x ↦
    (DFunLike.congr_fun H (E.symm x)).trans (congrArg i (E.apply_symm_apply x))⟩

private lemma parameters_complement [IsRegularLocalRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ t : Finset R, Ideal.span (t : Set R) ⊔ Ideal.span {x} = maximalIdeal R ∧
      t.card < (maximalIdeal R).spanFinrank := by
  classical
  let m := maximalIdeal R
  let κ := ResidueField R
  let V := CotangentSpace R
  let v : V := m.toCotangent ⟨x, hx⟩
  have hv : v ≠ 0 := fun h ↦ hx2 ((Ideal.toCotangent_eq_zero m ⟨x, hx⟩).mp h)
  let N : Submodule κ V := Submodule.span κ {v}
  have hrank : Module.finrank κ V = m.spanFinrank :=
    congrArg Cardinal.toNat (rank_cotangentSpace_eq_spanrank_maximalIdeal (R := R))
  have hN : Module.finrank κ N = 1 := finrank_span_singleton hv
  have hq : Module.finrank κ (V ⧸ N) + 1 = m.spanFinrank := by
    rw [← hrank, ← hN]
    exact Submodule.finrank_quotient_add_finrank N
  let bq := Module.finBasis κ (V ⧸ N)
  have hlift : ∀ i, ∃ y : m, N.mkQ (m.toCotangent y) = bq i := fun i ↦ by
    obtain ⟨w, hw⟩ := N.mkQ_surjective (bq i)
    obtain ⟨y, rfl⟩ := m.toCotangent_surjective w
    exact ⟨y, hw⟩
  choose y hy using hlift
  have hspanV : Submodule.span κ (m.toCotangent '' (Set.range y ∪ {⟨x, hx⟩})) = ⊤ := by
    rw [Set.image_union, Set.image_singleton, Submodule.span_union, sup_comm]
    rw [← Submodule.map_mkQ_eq_top]
    rw [Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    have : (N.mkQ ∘ m.toCotangent ∘ y) = bq := funext hy
    rw [this]
    exact bq.span_eq
  have hspanR : Submodule.span R (Set.range y ∪ {⟨x, hx⟩}) = ⊤ :=
    CotangentSpace.span_image_eq_top_iff.mp hspanV
  have hm : Ideal.span (Subtype.val '' (Set.range y ∪ {⟨x, hx⟩}) : Set R) = m := by
    have h := congrArg (Submodule.map m.subtype) hspanR
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
    exact h
  let t : Finset R := Finset.univ.image (fun i ↦ (y i : R))
  refine ⟨t, ?_, ?_⟩
  · change _ = m
    rw [← Ideal.span_union, ← hm]
    congr 1
    rw [Set.image_union, Set.image_singleton, ← Set.range_comp]
    simp [t, Function.comp_def]
  · have hc : t.card ≤ Module.finrank κ (V ⧸ N) :=
      Finset.card_image_le.trans (by simp)
    change t.card < m.spanFinrank
    omega


private lemma dimension_series_regular (V : Type) [CommRing V] [IsRegularLocalRing V] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) V) = ringKrullDim V + n := by
  induction n with
  | zero => rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv]; simp
  | succ n ih =>
    let B := MvPowerSeries (Fin n) V
    have : IsRegularLocalRing B := mvPowerSeries_regular n
    let c := PowerSeries.constantCoeff (R := B)
    have hker : Ideal.span {(PowerSeries.X : PowerSeries B)} = RingHom.ker c := by
      ext x; exact Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff
    have hx : (PowerSeries.X : PowerSeries B) ∈ maximalIdeal _ :=
      fun h ↦ not_isUnit_zero (M₀ := B) (by simpa [c] using h.map c)
    have hd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
      (x := (PowerSeries.X : PowerSeries B)) PowerSeries.X_mul_injective hx
    rw [hker, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (f := c) PowerSeries.constantCoeff_surj)] at hd
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv V n).toRingEquiv, ← hd,
      show ringKrullDim B = _ from ih, Nat.cast_add_one, add_assoc]

/-- An unramified complete regular local ring is a power series ring over a DVR. -/
lemma unramified_DVR_presentation [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ maximalIdeal R)
    (hp2 : (p : R) ∉ maximalIdeal R ^ 2) : ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : CharZero V) (_ : IsAdicComplete (maximalIdeal V) V) (_ : maximalIdeal V = Ideal.span {(p:V)})
      (n : ℕ), Nonempty (R ≃+* MvPowerSeries (Fin n) V) := by
  classical
  let m := maximalIdeal R
  obtain ⟨t,ht,htc⟩ := parameters_complement hp hp2
  change t.card < m.spanFinrank at htc
  let J := Ideal.span (t : Set R)
  have hJ : J ≤ m := le_sup_left.trans ht.le
  obtain ⟨q,hq,hqm⟩ := Ideal.exists_minimalPrimes_le hJ
  have := hq.isPrime
  have hqht := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hq
  have hdim : (m.spanFinrank : WithBot ℕ∞) = ringKrullDim R := IsRegularLocalRing.spanFinrank_maximalIdeal
  have hdim' : m.height = (m.spanFinrank : ℕ∞) := by
    exact_mod_cast (maximalIdeal_height_eq_ringKrullDim.trans hdim.symm :
      (m.height : WithBot ℕ∞) = m.spanFinrank)
  have hpq : (p : R) ∉ q := by
    intro h
    have heq : m = q := hqm.antisymm' (ht.ge.trans (sup_le hq.le ((Ideal.span_singleton_le_iff_mem q).mpr h)))
    rw [← heq, hdim'] at hqht
    exact (Nat.not_le_of_lt htc) (by exact_mod_cast hqht)
  let V := R ⧸ q
  let j := Ideal.Quotient.mk q
  have hj : Function.Surjective j := Ideal.Quotient.mk_surjective
  have : IsLocalRing V := .of_surjective' j hj
  have : IsAdicComplete (maximalIdeal V) V := adicComplete_of_surjective j hj
  have : IsLocalHom j := IsLocalHom.of_surjective j hj
  have hprincipal {L : Ideal R} (hJL : J ≤ L) [Nontrivial (R ⧸ L)] [IsLocalRing (R ⧸ L)] :
      maximalIdeal (R ⧸ L) = Ideal.span {(p : R ⧸ L)} := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk L) Ideal.Quotient.mk_surjective, ← ht,
      Ideal.map_sup,
      show J.map (Ideal.Quotient.mk L) = ⊥ from eq_bot_iff.mpr (Ideal.map_le_iff_le_comap.mpr
        (by rwa [← RingHom.ker_eq_comap_bot, Ideal.mk_ker])), bot_sup_eq, Ideal.map_span, Set.image_singleton, map_natCast]
  have hmV := hprincipal hq.le
  have hp0 : (p : V) ≠ 0 := fun h ↦ hpq (Ideal.Quotient.eq_zero_iff_mem.mp
    (show j (p : R) = 0 by rwa [map_natCast]))
  have hpm : (p : V) ∈ maximalIdeal V := hmV ▸ Ideal.mem_span_singleton_self _
  have hnfield : ¬IsField V := fun H ↦ hp0 ((Ideal.mem_bot.mp ((isField_iff_maximalIdeal_eq.mp H) ▸ hpm)))
  have : IsDiscreteValuationRing V := ((IsDiscreteValuationRing.TFAE V hnfield).out 4 0).mp (show (maximalIdeal V).IsPrincipal from ⟨_,hmV⟩)
  have : CharZero V := by
    obtain ⟨d,hd⟩ := CharP.exists V
    rcases CharP.char_is_prime_or_zero V d with hd' | rfl
    · have : CharP (ResidueField V) d := CharP.of_ringHom_of_ne_zero (residue V) d hd'.ne_zero
      have h : residue V (p : V) = 0 := (residue_eq_zero_iff _).mpr hpm
      rw [map_natCast, CharP.cast_eq_zero_iff (ResidueField V) d] at h
      rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp h with h | h
      · exact False.elim (hd'.ne_one h)
      · exact False.elim (hp0 (h ▸ CharP.cast_eq_zero V d))
    · exact CharP.charP_to_charZero _
  let k := ResidueField.map j
  have hk : Function.Surjective k := by
    intro z
    obtain ⟨s,rfl⟩ := residue_surjective z
    obtain ⟨r,rfl⟩ := hj s
    exact ⟨residue R r, ResidueField.map_residue j r⟩
  let e := RingEquiv.ofBijective k ⟨k.injective,hk⟩
  obtain ⟨c,hc⟩ := lift_unramified_coefficients p hmV m hp e.symm.toRingHom
  have hsur : Function.Surjective ((residue R).comp c) := hc ▸ e.symm.surjective.comp residue_surjective
  let Q := R ⧸ J
  let z := Ideal.Quotient.mk J
  have hz : Function.Surjective z := Ideal.Quotient.mk_surjective
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (hJ.trans_lt (maximalIdeal.isMaximal R).lt_top).ne
  have : IsLocalRing Q := .of_surjective' z hz
  have : IsLocalHom z := IsLocalHom.of_surjective z hz
  let b := z.comp c
  have hb : (maximalIdeal V).map b = maximalIdeal Q := by
    rw [hmV, Ideal.map_span, Set.image_singleton, map_natCast, hprincipal (L := J) le_rfl]
  have : IsHausdorff ((maximalIdeal V).map b) Q := hb ▸ inferInstanceAs (IsHausdorff (maximalIdeal Q) Q)
  have hbS : Function.Surjective b := by
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal V)
    rw [hb]
    intro a
    obtain ⟨s,rfl⟩ := residue_surjective a
    obtain ⟨r,rfl⟩ := hz s
    obtain ⟨v,hv⟩ := hsur (residue R r)
    exact ⟨v, (ResidueField.map_residue z (c v)).symm.trans
      ((congrArg (ResidueField.map z) hv).trans (ResidueField.map_residue z r))⟩
  obtain ⟨g,hg,_⟩ := variables_completion_surjection_of_generators c J t rfl hbS
  obtain ⟨w,hw⟩ := completion_map_exists (RingHom.id R) J m (by rwa [Ideal.map_id])
  let D := (AdicCompletion.ofAlgEquiv m).symm
  let E := MvPowerSeries.toAdicCompletionAlgEquiv (Fin t.card) V
  let F := D.toRingHom.comp (w.comp (g.comp E.toRingHom))
  have hws : Function.Surjective (D.toRingHom.comp w) := fun r ↦
    ⟨algebraMap R _ r, (congrArg D (DFunLike.congr_fun hw r)).trans (D.apply_symm_apply r)⟩
  have hF : Function.Surjective F := hws.comp (hg.comp E.surjective)
  have hd := dimension_series_regular V t.card
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one V hnfield] at hd
  have hinj : Function.Injective F := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply eq_bot_iff.mpr
    intro x hx
    by_contra hn
    have hne : x ≠ 0 := hn
    have H := ringKrullDim_succ_le_of_surjective F hF (mem_nonZeroDivisors_of_ne_zero hne) hx
    rw [← hdim, hd] at H
    have H' : m.spanFinrank + 1 ≤ 1 + t.card := by exact_mod_cast H
    omega
  exact ⟨V,_,inferInstance,inferInstance,inferInstance,inferInstance,hmV,t.card,⟨(RingEquiv.ofBijective F ⟨hinj,hF⟩).symm⟩⟩

lemma unramified_DVR_model [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ maximalIdeal R)
    (hp2 : (p : R) ∉ maximalIdeal R ^ 2) : HasDVRSeriesModel R := by
  obtain ⟨V,_,_,_,_,_,_,n,e⟩ := unramified_DVR_presentation p hp hp2
  exact ⟨V,_,inferInstance,inferInstance,n,e⟩

/-- For a surjection between regular local rings whose dimensions differ by one,
the kernel is generated by a parameter. -/
lemma kernel_parameter_of_codimension_one [IsRegularLocalRing R] [IsRegularLocalRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (hd : ringKrullDim R = ringKrullDim S + 1) :
    ∃ x ∉ maximalIdeal R ^ 2, RingHom.ker f = Ideal.span {x} := by
  classical
  let m := maximalIdeal R
  let n := maximalIdeal S
  have hn : n.spanFinrank + 1 = m.spanFinrank := by
    exact_mod_cast (show (n.spanFinrank : WithBot ℕ∞) + 1 = m.spanFinrank by
      rw [IsRegularLocalRing.spanFinrank_maximalIdeal,IsRegularLocalRing.spanFinrank_maximalIdeal,hd])
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  have hm : n.comap f = m := maximalIdeal_comap f
  obtain ⟨x,hx,h2⟩ : ∃ x ∈ RingHom.ker f, x ∉ m^2 := by
    by_contra! h
    obtain ⟨t,ht,hts⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank n.fg_of_isNoetherianRing
    let u := Function.surjInv hf
    let L := Ideal.span (u '' (t : Set S))
    have hL : L.map f = n := by
      rw [show L = _ from rfl,Ideal.map_span,← Set.image_comp,
        (Function.rightInverse_surjInv hf).comp_eq_id, Set.image_id]
      exact hts
    have he := congrArg (Ideal.comap f) hL
    rw [Ideal.comap_map_of_surjective f hf,← RingHom.ker_eq_comap_bot,hm] at he
    have H : m ≤ L ⊔ m • m := by
      rw [smul_eq_mul,← pow_two]
      exact he.ge.trans (sup_le_sup_left (show RingHom.ker f ≤ m^2 from h) L)
    have hle := Submodule.le_of_le_smul_of_le_jacobson_bot m.fg_of_isNoetherianRing
      (maximalIdeal_le_jacobson (R := R) _) H
    have heq : m = L := hle.antisymm (le_sup_left.trans he.le)
    have hcard : m.spanFinrank ≤ t.card := by
      rw [heq]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (t.finite_toSet.image u)).trans
        ((Set.ncard_image_le t.finite_toSet).trans_eq (Set.ncard_coe_finset t))
    omega
  have hxm : x ∈ m := le_maximalIdeal (RingHom.ker_ne_top f) hx
  obtain ⟨reg,_⟩ := regular_quotient_parameter hxm h2
  let I := Ideal.span {x}
  let g := Ideal.Quotient.lift I f ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  have hg : Function.Surjective g := fun y ↦ by
    obtain ⟨r,rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk _ r,rfl⟩
  have : IsDomain R := regularLocal_isDomain
  have hx0 : x ≠ 0 := fun h ↦ h2 (h ▸ Ideal.zero_mem _)
  have drop := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim (x := x)
    (IsRegular.of_ne_zero hx0).left.isSMulRegular hxm
  have : IsDomain (R ⧸ I) := regularLocal_isDomain
  have hinj : Function.Injective g := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply eq_bot_iff.mpr
    intro z hz
    by_contra h0
    have hne : z ≠ 0 := h0
    have hh := ringKrullDim_succ_le_of_surjective g hg (mem_nonZeroDivisors_of_ne_zero hne) hz
    change ringKrullDim S + 1 ≤ ringKrullDim (R ⧸ Ideal.span {x}) at hh
    have H : ringKrullDim S + 1 + 1 ≤ ringKrullDim S + 1 := by
      exact (add_le_add_left hh 1).trans_eq (drop.trans hd)
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)] at H
    have : n.spanFinrank + 1 + 1 ≤ n.spanFinrank + 1 := by exact_mod_cast H
    omega
  exact ⟨x,h2,le_antisymm (fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mp
    (hinj (show g (Ideal.Quotient.mk _ r) = g 0 by rw [map_zero]; exact hr)))
    ((Ideal.span_singleton_le_iff_mem _).mpr hx)⟩

lemma cohen_hypersurface_presentation [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (_ : CharZero V)
      (_ : IsAdicComplete (maximalIdeal V) V) (_ : maximalIdeal V = Ideal.span {(p : V)}) (n : ℕ) (g : MvPowerSeries (Fin n) V →+* R), Function.Surjective g ∧
      ∃ (x : MvPowerSeries (Fin n) V), x ∉ maximalIdeal (MvPowerSeries (Fin n) V) ^ 2 ∧
        RingHom.ker g = Ideal.span {x} := by
  obtain ⟨V,_,_,_,_,_,c,_,hmV,hc⟩ := absolute_coefficient_map (R := R) p
  obtain ⟨s,hs,hm⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  obtain ⟨g,hg⟩ := powerSeries_surjection_of_coefficients V c hc s hm
  have : IsRegularLocalRing (MvPowerSeries (Fin s.card) V) := mvPowerSeries_regular s.card
  refine ⟨V,_,inferInstance,inferInstance,inferInstance,inferInstance,hmV,s.card,g,hg,kernel_parameter_of_codimension_one g hg ?_⟩
  rw [dimension_series_regular, IsPrincipalIdealRing.ringKrullDim_eq_one V (IsDiscreteValuationRing.not_isField V),
    hs, IsRegularLocalRing.spanFinrank_maximalIdeal,add_comm]

lemma height_comap_principal_kernel {D : Type} [CommRing D] [IsNoetherianRing D] [IsDomain D] [IsNoetherianRing R]
    (g : D →+* R) (hg : Function.Surjective g) (x : D) (hx : x ≠ 0)
    (hk : RingHom.ker g = Ideal.span {x}) (t : Ideal R) [t.IsPrime] :
    (t.comap g).height = t.height+1 := by
  let K := RingHom.ker g
  have hc : K ≤ t.comap g := Ideal.ker_le_comap _
  let j := Ideal.Quotient.mk K
  let e := RingHom.quotientKerEquivOfSurjective hg
  have hmap : ((t.comap g).map j).map e = t := by
    change ((t.comap g).map j).map e.toRingHom = t
    rw [Ideal.map_map,show e.toRingHom.comp j = g from rfl, Ideal.map_comap_of_surjective _ hg]
  have hht : ((t.comap g).map j).height = t.height := (RingEquiv.height_map e _).symm.trans (congrArg Ideal.height hmap)
  have hk1 : K.spanFinrank ≤ 1 := by
    rw [show K = _ from hk]
    simpa using Submodule.spanFinrank_span_le_ncard_of_finite (R := D) (Set.finite_singleton x)
  refine le_antisymm ?_ (height_drop_regular g hg (mem_nonZeroDivisors_of_ne_zero hx)
    (show x ∈ RingHom.ker g from hk ▸ Ideal.mem_span_singleton_self _) t)
  exact (Ideal.height_le_height_add_spanFinrank_of_le hc).trans
    (add_le_add hht.le (by exact_mod_cast hk1))

lemma intersection_height_of_one_set_theoretic_CI [IsRegularLocalRing R] (a p : Ideal R)
    [a.IsPrime] [p.IsPrime] {b : Ideal R} (hb : b ∈ (a⊔p).minimalPrimes)
    (hp : HasHeightManyEquations p) : b.height ≤ a.height+p.height := by
  obtain ⟨s,hs,hn⟩ := hp
  let I := Ideal.span (s : Set R)
  have he : (a⊔I).radical = (a⊔p).radical := by
    rw [Ideal.radical_sup a I,show I.radical = p from hs,‹a.IsPrime›.isRadical.radical]
  have hb' : b ∈ (a⊔I).minimalPrimes := by
    rwa [← Ideal.radical_minimalPrimes,he,Ideal.radical_minimalPrimes]
  have hI : I.spanFinrank ≤ s.card := by
    simpa [I] using Submodule.spanFinrank_span_le_ncard_of_finite (R:=R) s.finite_toSet
  exact (height_component_le_add_equations a I hb').trans
    (add_le_add_right ((show (I.spanFinrank : ℕ∞) ≤ s.card by exact_mod_cast hI).trans hn) _)

/-- A hypersurface presentation exposing a complementary-dimensional intersection
in the unramified ambient ring, with a common parameter in both primes. -/
def ComplementaryCohenPresentation [IsLocalRing R] (l : ℕ) (a p : Ideal R) : Prop :=
  ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (_ : CharZero V)
    (_ : IsAdicComplete (maximalIdeal V) V) (_ : maximalIdeal V = Ideal.span {(l:V)})
    (n : ℕ) (g : MvPowerSeries (Fin n) V →+* R) (_ : Function.Surjective g)
    (x : MvPowerSeries (Fin n) V), RingHom.ker g = Ideal.span {x} ∧
      x ∈ a.comap g ∧ x ∈ p.comap g ∧ x ∉ maximalIdeal (MvPowerSeries (Fin n) V)^2 ∧
      (a.comap g ⊔ p.comap g).radical = maximalIdeal (MvPowerSeries (Fin n) V) ∧
      (maximalIdeal (MvPowerSeries (Fin n) V)).height = (a.comap g).height + (p.comap g).height

lemma complementary_presentation_of_excess [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (l : ℕ) [Fact l.Prime] [CharP (ResidueField R) l] (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    (hr : (a⊔p).radical = maximalIdeal R) (hex : (maximalIdeal R).height = a.height+p.height+1) :
    ComplementaryCohenPresentation l a p := by
  obtain ⟨V,_,_,_,_,_,hm,n,g,hg,x,hx,hk⟩ := cohen_hypersurface_presentation (R:=R) l
  let A := MvPowerSeries (Fin n) V
  have : IsRegularLocalRing A := mvPowerSeries_regular n
  have : IsDomain A := regularLocal_isDomain
  have : IsLocalHom g := IsLocalHom.of_surjective g hg
  have hmem : x ∈ RingHom.ker g := hk ▸ Ideal.mem_span_singleton_self _
  refine ⟨V,_,inferInstance,inferInstance,inferInstance,inferInstance,hm,n,g,hg,x,hk,
    Ideal.ker_le_comap (K:=a) g hmem,Ideal.ker_le_comap (K:=p) g hmem,hx,?_,?_⟩
  · let J := a.comap g ⊔ p.comap g
    have H : J.map g = a⊔p := by simp [J,Ideal.map_sup,Ideal.map_comap_of_surjective g hg]
    have h := congrArg (Ideal.comap g) (show (J.map g).radical = maximalIdeal R by rw [H,hr])
    rwa [Ideal.comap_radical,Ideal.comap_map_of_surjective g hg,← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr ((Ideal.ker_le_comap (K:=a) g).trans le_sup_left),maximalIdeal_comap] at h
  · have H := height_comap_principal_kernel g hg x (fun e ↦ hx (e ▸ Ideal.zero_mem _)) hk
    rw [← maximalIdeal_comap g,H (maximalIdeal R),H a,H p,hex]; ac_rfl

/-- A containing radical of an extended prime of no greater height. -/
def HasDimensionLift {D : Type} [CommRing D] (g : D →+* R) (p : Ideal R) : Prop :=
  ∃ (Q : Ideal D) (_ : Q.IsPrime), p ≤ (Q.map g).radical ∧ Q.height ≤ p.height

lemma closedPointHeight_of_DVR_lift [IsRegularLocalRing R] (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (n : ℕ) (g : MvPowerSeries (Fin n) V →+* R) (hg : Function.Surjective g)
    (x : MvPowerSeries (Fin n) V) (hx : x ≠ 0) (hk : RingHom.ker g = Ideal.span {x})
    (a p : Ideal R) [a.IsPrime] [p.IsPrime] (hr : (a⊔p).radical = maximalIdeal R)
    (hl : HasDimensionLift g p) : (maximalIdeal R).height ≤ a.height+p.height := by
  obtain ⟨Q,_,hQ,hd⟩ := hl
  let A := MvPowerSeries (Fin n) V
  have : IsRegularLocalRing A := mvPowerSeries_regular n
  have : IsDomain A := regularLocal_isDomain
  have : IsLocalHom g := IsLocalHom.of_surjective g hg
  let J := a.comap g ⊔ Q
  have he : J.map g = a ⊔ Q.map g := by rw [show J = _ from rfl,Ideal.map_sup,Ideal.map_comap_of_surjective g hg]
  have hK : RingHom.ker g ≤ J := (Ideal.ker_le_comap (K := a) g).trans le_sup_left
  have h1 : (J.map g).radical = maximalIdeal R := by
    rw [he]
    apply le_antisymm
    · exact (maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr (sup_le (le_maximalIdeal ‹a.IsPrime›.ne_top)
        ((Ideal.map_mono (le_maximalIdeal ‹Q.IsPrime›.ne_top)).trans (map_maximalIdeal_le g)))
    · rw [← hr,Ideal.radical_sup a (Q.map g)]
      exact Ideal.radical_mono (sup_le_sup a.le_radical hQ)
  have he' := congrArg (Ideal.comap g) h1
  rw [Ideal.comap_radical, Ideal.comap_map_of_surjective g hg, ← RingHom.ker_eq_comap_bot,
    sup_eq_left.mpr hK, maximalIdeal_comap] at he'
  have hm : maximalIdeal A ∈ J.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes,he',Ideal.minimalPrimes_eq_subsingleton_self]; rfl
  have hres := intersection_height_DVR_series V n (a.comap g) Q hm
  rw [← maximalIdeal_comap g, height_comap_principal_kernel g hg x hx hk, height_comap_principal_kernel g hg x hx hk] at hres
  apply (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
  calc
    (maximalIdeal R).height+1 ≤ a.height+1+Q.height := hres
    _ ≤ a.height+1+p.height := add_le_add_right hd _
    _ = _ := by ac_rfl

/-- A DVR power series presentation in which either prime has a dimension lift. -/
def HasDVRIntersectionLift (a p : Ideal R) : Prop :=
  ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (n : ℕ)
    (g : MvPowerSeries (Fin n) V →+* R) (_ : Function.Surjective g)
    (x : MvPowerSeries (Fin n) V) (_ : x ≠ 0) (_ : RingHom.ker g = Ideal.span {x}),
    HasDimensionLift g a ∨ HasDimensionLift g p

/-- The DVR intersection inequality upstairs loses at most one unit after
passing to a hypersurface. This holds at every minimal component. -/
lemma intersection_height_hypersurface_upper (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (n : ℕ) (g : MvPowerSeries (Fin n) V →+* R)
    (hg : Function.Surjective g) (x : MvPowerSeries (Fin n) V) (hx : x ≠ 0)
    (hk : RingHom.ker g = Ideal.span {x}) (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    b.height ≤ a.height + p.height + 1 := by
  let A := MvPowerSeries (Fin n) V
  have : IsRegularLocalRing A := mvPowerSeries_regular n
  have : IsDomain A := regularLocal_isDomain
  have : IsNoetherianRing R := isNoetherianRing_of_surjective A R g hg
  have := hb.isPrime
  have H (t : Ideal R) [t.IsPrime] := height_comap_principal_kernel g hg x hx hk t
  have hm : b.comap g ∈ (a.comap g ⊔ p.comap g).minimalPrimes := by
    let J := a.comap g ⊔ p.comap g
    have hJ : J.map g = a ⊔ p := by simp [J,Ideal.map_sup,Ideal.map_comap_of_surjective g hg]
    have h := Ideal.minimalPrimes_comap_of_surjective hg (hJ ▸ hb : b ∈ (J.map g).minimalPrimes)
    rwa [Ideal.comap_map_of_surjective g hg,← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr ((Ideal.ker_le_comap (K := a) g).trans le_sup_left)] at h
  have h := intersection_height_DVR_series V n (a.comap g) (p.comap g) hm
  rw [H a,H p,H b] at h
  apply (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
  convert h using 1; ac_rfl

lemma intersection_height_positive_residue_upper [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (l : ℕ) [Fact l.Prime] [CharP (ResidueField R) l]
    (a p : Ideal R) [a.IsPrime] [p.IsPrime] {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    b.height ≤ a.height + p.height + 1 := by
  obtain ⟨V,_,_,_,_,_,_,n,g,hg,x,hx,hk⟩ := cohen_hypersurface_presentation (R := R) l
  exact intersection_height_hypersurface_upper V n g hg x (fun e ↦ hx (e ▸ Ideal.zero_mem _)) hk a p hb

private lemma module_regular_parameter [IsLocalRing R] [IsNoetherianRing R] (hf : ¬ IsField R)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : ∃ t ∈ maximalIdeal R, IsSMulRegular M t) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ IsSMulRegular M x := by
  classical
  let m := maximalIdeal R
  let s := insert (m ^ 2) (associatedPrimes R M)
  have hs : s.Finite := (associatedPrimes.finite R M).insert _
  have hn : ¬ (m : Set R) ⊆ ⋃ j ∈ s, (j : Set R) := by
    intro he
    obtain ⟨j,hj,hle⟩ := (Ideal.subset_union_prime_finite hs (f := id) (m^2) (m^2)
      (fun j hj hj' _ ↦ ((Set.mem_insert_iff.mp hj).resolve_left hj').isPrime)).mp he
    rcases Set.mem_insert_iff.mp hj with rfl | hj
    · exact ((maximalIdeal_sq_lt_maximalIdeal R).mpr hf).not_ge hle
    · obtain ⟨t,ht,hr⟩ := h
      have hh : t ∈ ⋃ j ∈ associatedPrimes R M, (j : Set R) :=
        Set.mem_iUnion₂.mpr ⟨_,hj,hle ht⟩
      rw [biUnion_associatedPrimes_eq_compl_regular] at hh
      exact hh hr
  obtain ⟨x,hx,hxs⟩ := Set.not_subset.mp hn
  refine ⟨x,hx,fun hx2 ↦ hxs (Set.mem_iUnion₂.mpr ⟨_,Set.mem_insert _ _,hx2⟩),?_⟩
  by_contra hxr
  have hh : x ∈ ⋃ j ∈ associatedPrimes R M, (j : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular]; exact hxr
  obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hh
  exact hxs (Set.mem_iUnion₂.mpr ⟨_,Set.mem_insert_of_mem _ hj,hxj⟩)
section DepthIntersection
open RingTheory.Sequence CategoryTheory Abelian Limits ModuleCat
open scoped Pointwise

/-- A regular sequence on a finite module saves its length in the projective dimension bound. -/
lemma pd_bound_of_regular_sequence [IsRegularLocalRing R] (n k : ℕ)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    {rs : List R} (len : rs.length = n) (reg : IsRegular M rs) (mem : ∀ x ∈ rs, x ∈ maximalIdeal R)
    (hk : (maximalIdeal R).spanFinrank ≤ n + k) : HasProjectiveDimensionLE (ModuleCat.of R M) k := by
  induction n generalizing R M with
  | zero =>
    have h := regularLocal_pd_bound (R := R) M
    exact ⟨fun i hi ↦ h.subsingleton' i (by omega)⟩
  | succ n ih =>
    match rs with
    | [] => simp at len
    | y :: rs =>
      have hy := ((isRegular_cons_iff M y rs).mp reg).1
      have hym := mem y List.mem_cons_self
      have hf : ¬ IsField R := fun h ↦ by
        have hy0 : y = 0 := Ideal.mem_bot.mp ((isField_iff_maximalIdeal_eq.mp h) ▸ hym)
        have h1 := hy.right_eq_zero_of_smul (x := (Classical.choose (exists_ne (0:M)))) (by simp [hy0])
        exact (Classical.choose_spec (exists_ne (0:M))) h1
      obtain ⟨x,hx,hx2,hxM⟩ := module_regular_parameter hf M ⟨y,hym,hy⟩
      have : IsDomain R := regularLocal_isDomain
      have h0 : x ≠ 0 := fun h ↦ hx2 (h ▸ Ideal.zero_mem _)
      let B := R ⧸ Ideal.span {x}
      let Q := QuotSMulTop x M
      let g := Ideal.Quotient.mk (Ideal.span {x})
      obtain ⟨rB,hd⟩ := regular_quotient_parameter hx hx2
      have : Nontrivial Q := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
      have : Module.Finite B Q := Module.Finite.of_restrictScalars_finite R B Q
      obtain ⟨t,ht,htm,htreg⟩ := regular_length_mod_module n len reg mem hxM hx
      have hreg : IsRegular Q (t.map g) := (AddEquiv.refl Q).isRegular_congr
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ _ ↦ (algebraMap_smul B r _).symm)) |>.mp htreg
      have : IsLocalHom g := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      have hz := ih (R := B) Q (by simpa using ht : (t.map g).length = n) hreg
        (fun z hz ↦ by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz; exact map_nonunit g a (htm a ha))
        (by change (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ n+k; omega)
      exact (pd_quot_regular_iff k hx (IsRegular.of_ne_zero h0).left.isSMulRegular M hxM).mp hz

private lemma regular_inside_primary [IsLocalRing R] [IsNoetherianRing R]
    (a p : Ideal R) [a.IsPrime] (hr : (a ⊔ p).radical = maximalIdeal R)
    (n : ℕ) {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (hkill : p ≤ Module.annihilator R M) {rs : List R} (len : rs.length = n)
    (reg : IsRegular M rs) (mem : ∀ x ∈ rs, x ∈ maximalIdeal R) :
    ∃ t : List R, t.length = n ∧ IsRegular M t ∧ ∀ x ∈ t, x ∈ a := by
  induction n generalizing M rs with
  | zero => exact ⟨[],rfl,IsRegular.nil R M,by simp⟩
  | succ n ih =>
    match rs with
    | [] => simp at len
    | y :: rs =>
      have hy := ((isRegular_cons_iff M y rs).mp reg).1
      obtain ⟨x,hxa,hx⟩ : ∃ x ∈ a, IsSMulRegular M x := by
        by_contra hn
        have hnot : ¬ Subsingleton ((R ⧸ a) →ₗ[R] M) := by
          rwa [IsSMulRegular.subsingleton_linearMap_iff,Ideal.annihilator_quotient]
        have := not_subsingleton_iff_nontrivial.mp hnot
        obtain ⟨v,hv⟩ := exists_ne (0 : (R ⧸ a) →ₗ[R] M)
        obtain ⟨z,hz⟩ : ∃ z, v z ≠ 0 := by by_contra! h; exact hv (LinearMap.ext h)
        have hle : a ⊔ p ≤ (⊥ : Submodule R M).colon {v z} := by
          apply sup_le
          · intro r hr
            rw [Submodule.mem_colon_singleton,← v.map_smul]
            rw [Module.mem_annihilator.mp (show r ∈ Module.annihilator R (R ⧸ a) by rwa [Ideal.annihilator_quotient]) z,map_zero]
            exact zero_mem _
          · intro r hr
            rw [Submodule.mem_colon_singleton,Module.mem_annihilator.mp (hkill hr)]; exact zero_mem _
        obtain ⟨e,he⟩ := (show y ∈ (a⊔p).radical from hr ▸ mem y List.mem_cons_self)
        exact hz ((hy.pow e).right_eq_zero_of_smul (show y^e • v z = 0 from Submodule.mem_colon_singleton.mp (hle he)))
      have hxm := le_maximalIdeal ‹a.IsPrime›.ne_top hxa
      obtain ⟨s,hs,hsm,hsreg⟩ := regular_length_mod_module n len reg mem hx hxm
      have := nontrivial_quotSMulTop_of_mem_maximalIdeal M hxm
      have hkill' : p ≤ Module.annihilator R (QuotSMulTop x M) := by
        intro r hr
        apply Module.mem_annihilator.mpr
        intro z
        obtain ⟨w,rfl⟩ := (x • (⊤ : Submodule R M)).mkQ_surjective z
        rw [← map_smul,Module.mem_annihilator.mp (hkill hr),map_zero]
      obtain ⟨t,ht,htr,htm⟩ := ih hkill' hs hsreg hsm
      exact ⟨x::t,by simp [ht],IsRegular.cons hx htr,by simpa using And.intro hxa htm⟩

lemma closedPoint_module_depth_sum_le [IsRegularLocalRing R] (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    (hr : (a ⊔ p).radical = maximalIdeal R)
    (M N : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N]
    (ha : Module.annihilator R M = a) (hp : p ≤ Module.annihilator R N) (s t : List R)
    (hs : IsRegular M s) (hsm : ∀ x ∈ s, x ∈ maximalIdeal R)
    (ht : IsRegular N t) (htm : ∀ x ∈ t, x ∈ maximalIdeal R) :
    s.length + t.length ≤ (maximalIdeal R).spanFinrank := by
  let d := (maximalIdeal R).spanFinrank
  have bound (T : Type) [AddCommGroup T] [Module R T] [Module.Finite R T] [Nontrivial T]
      (q : Ideal R) [q.IsPrime] (hq : q ≤ Module.annihilator R T)
      (l : List R) (hl : IsRegular T l) (hm : ∀ x ∈ l, x ∈ maximalIdeal R) : l.length ≤ d := by
    obtain ⟨z,hz⟩ := exists_ne (0:T)
    have H := length_le_dim_of_killed l hl hm q ⟨z,hz,fun x hx ↦ Module.mem_annihilator.mp (hq hx) z⟩
    have Hd := H.trans (ringKrullDim_le_of_surjective (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective)
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at Hd
    exact_mod_cast Hd
  let k := d-s.length
  have hsle := bound M a ha.ge s hs hsm
  have hpd := pd_bound_of_regular_sequence s.length k M rfl hs hsm (by change d ≤ s.length+(d-s.length); omega)
  obtain ⟨u,hu,huR,hum⟩ := regular_inside_primary a p hr t.length hp rfl ht htm
  by_contra! hn
  have htk : k < u.length := by dsimp [k]; omega
  let A := ModuleCat.of R M
  let P := ModuleCat.of R N
  have hsup : Module.support R A = PrimeSpectrum.zeroLocus a := by
    rw [Module.support_eq_zeroLocus]; change PrimeSpectrum.zeroLocus (R := R) (Module.annihilator R M) = _; rw [ha]
  have hproper : a • (⊤ : Submodule R P) < ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      ((le_maximalIdeal ‹a.IsPrime›.ne_top).trans (maximalIdeal_le_jacobson _))).symm.lt_top
  have vanish := ModuleCat.subsingleton_ext_of_exists_isRegular a A hsup.subset P hproper u hum huR
  obtain ⟨v,hv,hvm,hvr⟩ := ModuleCat.exists_isRegular_of_exists_subsingleton_ext a (d+1) P hproper A hsup
    (fun i _ ↦ by
      by_cases hi : i < u.length
      · exact vanish i hi
      · exact HasProjectiveDimensionLT.subsingleton A (k+1) i (by omega) P)
  have := bound N p hp v hvr (fun x hx ↦ le_maximalIdeal ‹a.IsPrime›.ne_top (hvm x hx))
  omega

lemma closedPoint_depth_sum_le [IsRegularLocalRing R] (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    (hr : (a ⊔ p).radical = maximalIdeal R) (s t : List R)
    (hs : IsRegular (R ⧸ a) s) (hsm : ∀ x ∈ s, x ∈ maximalIdeal R)
    (ht : IsRegular (R ⧸ p) t) (htm : ∀ x ∈ t, x ∈ maximalIdeal R) :
    s.length + t.length ≤ (maximalIdeal R).spanFinrank := by
  exact closedPoint_module_depth_sum_le a p hr (R ⧸ a) (R ⧸ p) a.annihilator_quotient
    p.annihilator_quotient.ge s t hs hsm ht htm

/-- A prime quotient admits a maximal-ideal regular sequence of its full dimension. -/
def FullDepthQuotient [IsLocalRing R] (p : Ideal R) : Prop :=
  ∃ t : List R, IsRegular (R ⧸ p) t ∧ (∀ x ∈ t, x ∈ maximalIdeal R) ∧
    (t.length : WithBot ℕ∞) = ringKrullDim (R ⧸ p)

/-- A nonzero finite faithful module on the prime quotient having full depth. -/
def HasFiniteCohenMacaulayModule [IsLocalRing R] (p : Ideal R) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Finite R M) (_ : Nontrivial M),
    Module.annihilator R M = p ∧ ∃ t : List R, IsRegular M t ∧ (∀ x ∈ t, x ∈ maximalIdeal R) ∧
      (t.length : WithBot ℕ∞) = ringKrullDim (R ⧸ p)

lemma FullDepthQuotient.finiteModule [IsLocalRing R] (p : Ideal R) [p.IsPrime]
    (hp : FullDepthQuotient p) : HasFiniteCohenMacaulayModule p :=
  ⟨R ⧸ p,inferInstance,inferInstance,inferInstance,inferInstance,p.annihilator_quotient,hp⟩

lemma closedPointHeight_finiteCM [IsRegularLocalRing R] (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    (ha : HasFiniteCohenMacaulayModule a) (hp : HasFiniteCohenMacaulayModule p) (hr : (a ⊔ p).radical = maximalIdeal R) :
    (maximalIdeal R).height ≤ a.height + p.height := by
  obtain ⟨M,_,_,_,_,hM,s,hs,hsm,hsd⟩ := ha
  obtain ⟨N,_,_,_,_,hN,t,ht,htm,htd⟩ := hp
  have H := closedPoint_module_depth_sum_le a p hr M N hM hN.ge s t hs hsm ht htm
  have A := regularLocal_height_add_dim_quotient a
  have P := regularLocal_height_add_dim_quotient p
  rw [← hsd,← IsRegularLocalRing.spanFinrank_maximalIdeal] at A
  rw [← htd,← IsRegularLocalRing.spanFinrank_maximalIdeal] at P
  obtain ⟨u,hu⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I:=a))
  obtain ⟨v,hv⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I:=p))
  rw [← hu] at A; rw [← hv] at P
  have hA : u+s.length = (maximalIdeal R).spanFinrank := by exact_mod_cast A
  have hP : v+t.length = (maximalIdeal R).spanFinrank := by exact_mod_cast P
  rw [← hu,← hv,← WithBot.coe_le_coe, maximalIdeal_height_eq_ringKrullDim,← IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact_mod_cast (show (maximalIdeal R).spanFinrank ≤ u+v by omega)

lemma closedPointHeight_fullDepth [IsRegularLocalRing R] (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    (ha : FullDepthQuotient a) (hp : FullDepthQuotient p) (hr : (a ⊔ p).radical = maximalIdeal R) :
    (maximalIdeal R).height ≤ a.height + p.height := by
  exact closedPointHeight_finiteCM a p (ha.finiteModule a) (hp.finiteModule p) hr

end DepthIntersection

section SmallCM
open RingTheory.Sequence Submodule
open scoped Pointwise

private lemma regular_length_mod_list [IsLocalRing R] [IsNoetherianRing R]
    (e : ℕ) {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (t s : List R) (len : s.length = t.length + e) (ht : IsRegular M t) (hs : IsRegular M s)
    (htm : ∀ x ∈ t, x ∈ maximalIdeal R) (hsm : ∀ x ∈ s, x ∈ maximalIdeal R) :
    ∃ v : List R, v.length = e ∧ (∀ x ∈ v, x ∈ maximalIdeal R) ∧
      IsRegular (M ⧸ (Ideal.ofList t • ⊤ : Submodule R M)) v := by
  induction t generalizing M s with
  | nil =>
    let F := (Ideal.ofList ([] : List R) • ⊤ : Submodule R M).quotEquivOfEqBot (by simp)
    exact ⟨s,by simpa using len,hsm,(F.isRegular_congr s).mpr hs⟩
  | cons x t ih =>
    obtain ⟨hx,ht'⟩ := (isRegular_cons_iff M x t).mp ht
    have hxm := htm x List.mem_cons_self
    obtain ⟨s',hl,hmem,hreg⟩ := regular_length_mod_module (t.length+e) (by simpa [Nat.add_right_comm,Nat.add_assoc] using len) hs hsm hx hxm
    have := nontrivial_quotSMulTop_of_mem_maximalIdeal M hxm
    obtain ⟨v,hv,hm,hr⟩ := ih s' hl ht' hreg (fun z hz ↦ htm z (List.mem_cons_of_mem _ hz)) hmem
    let F := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x t
    exact ⟨v,hv,hm,(F.isRegular_congr _).mpr hr⟩

private def killedSubmodule (p : Ideal R) (M : Type) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {z | ∀ r ∈ p, r • z = 0}
  zero_mem' := by simp
  add_mem' := fun hx hy r hr ↦ by rw [smul_add,hx r hr,hy r hr,add_zero]
  smul_mem' := fun r _ hx a ha ↦ by rw [smul_comm,hx a ha,smul_zero]

private lemma regular_on_killed_submodule [IsLocalRing R] [IsNoetherianRing R] (p : Ideal R)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial (killedSubmodule p M)]
    (s : List R) (hs : IsRegular M s) (hm : ∀ x ∈ s, x ∈ maximalIdeal R) (hlen : s.length ≤ 2) :
    IsRegular (killedSubmodule p M) s := by
  let N := killedSubmodule p M
  apply IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal N hm
  have H := hs.toIsWeaklyRegular
  match s with
  | [] => exact IsWeaklyRegular.nil R N
  | [u] =>
    exact (isWeaklyRegular_singleton_iff N u).mpr (IsSMulRegular.submodule N u ((isWeaklyRegular_singleton_iff M u).mp H))
  | [u,v] =>
    rw [isWeaklyRegular_cons_iff,isWeaklyRegular_singleton_iff] at H ⊢
    let j := QuotSMulTop.map u N.subtype
    have hi : Function.Injective j := by
      rw [← LinearMap.ker_eq_bot]
      apply eq_bot_iff.mpr
      intro z hz
      obtain ⟨n,rfl⟩ := (u • (⊤ : Submodule R N)).mkQ_surjective z
      have h : Submodule.Quotient.mk (p := u • (⊤ : Submodule R M)) (n : M) = 0 := hz
      obtain ⟨b,_,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
      change u • b = (n : M) at hb
      have hbn : b ∈ N := fun r hr ↦ H.1.right_eq_zero_of_smul (by rw [smul_comm,hb]; exact n.2 r hr)
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨⟨b,hbn⟩,trivial,Subtype.ext hb⟩
    exact ⟨IsSMulRegular.submodule N u H.1,H.2.of_injective j hi⟩
  | _::_::_::_ => simp at hlen

/-- Prime quotients of dimension at most two admit finite faithful modules of full depth. -/
lemma finiteCM_of_quotient_dim_le_two [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime]
    (e : ℕ) (he : ringKrullDim (R ⧸ p) = (e : WithBot ℕ∞)) (he2 : e ≤ 2) :
    HasFiniteCohenMacaulayModule p := by
  classical
  obtain ⟨s,hs,hm⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  let u := s.toList
  have hu : Ideal.ofList u = maximalIdeal R := by simpa [u,Ideal.ofList] using hm
  have hdim : (u.length : WithBot ℕ∞) = ringKrullDim R := by simp [u,hs,IsRegularLocalRing.spanFinrank_maximalIdeal]
  have hum : ∀ x ∈ u, x ∈ maximalIdeal R := fun _ hx ↦ hu ▸ Ideal.subset_span hx
  have hur := regular_generators_of_length _ rfl hu hdim
  obtain ⟨t,ht,htp,hN⟩ := regular_inside_prime _ rfl hur hum p
  let I := Ideal.ofList t
  let B := R ⧸ I
  have htbound (q : Ideal R) [q.IsPrime] (hq : I ≤ q) : (t.length : ℕ∞) ≤ q.height := by
    let L := Localization.AtPrime q
    let l := t.map (algebraMap R L)
    obtain ⟨hl,hlm⟩ := localize_regular_sequence q ht (fun x hx ↦ hq (Ideal.subset_span hx))
    have hn : Ideal.ofList l ≠ ⊤ := ((Ideal.span_le.mpr hlm).trans_lt (maximalIdeal.isMaximal L).lt_top).ne
    have := Ideal.Quotient.nontrivial_iff.mpr hn
    have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l hl
    have H := add_le_add_left (ringKrullDim_nonneg_of_nontrivial (R := L ⧸ Ideal.ofList l)) (l.length : WithBot ℕ∞)
    rw [h,zero_add,IsLocalization.AtPrime.ringKrullDim_eq_height q,show l.length = t.length from List.length_map _] at H
    exact_mod_cast H
  have hip : I ≤ p := Ideal.span_le.mpr htp
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I:=p))
  have hslen := regularLocal_height_add_dim_quotient p
  rw [←hd,he,←hdim] at hslen
  have hslen' : d+e = u.length := by exact_mod_cast hslen
  rw [he] at hN
  have hN' : u.length ≤ t.length+e := by exact_mod_cast hN
  have hle := htbound p hip
  rw [← hd] at hle
  have heq : t.length = d := by
    have : t.length ≤ d := by exact_mod_cast hle
    omega
  have hmin : p ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance,hip⟩,fun q hq hqp ↦ ?_⟩
    have := hq.1
    by_contra hn
    have hlt : q < p := lt_of_le_of_ne hqp (by rintro rfl; exact hn le_rfl)
    have H := (add_le_add_left (htbound q hq.2) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
    rw [← hd,heq] at H
    exact Nat.not_succ_le_self d (by exact_mod_cast H)
  have assoc : p ∈ associatedPrimes R B := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R B
    (by change p ∈ (Module.annihilator R (R ⧸ I)).minimalPrimes; rwa [Ideal.annihilator_quotient])
  obtain ⟨z,hz⟩ := (isAssociatedPrime_iff.mp assoc).2
  let N := killedSubmodule p B
  have hzN : z ∈ N := fun r hr ↦ by simpa only [hz,mem_colon_singleton,mem_bot] using hr
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply ‹p.IsPrime›.ne_top
    rw [hz,Ideal.eq_top_iff_one]; simp [mem_colon_singleton]
  have : Nontrivial N := ⟨⟨⟨z,hzN⟩,0,fun h ↦ hz0 (congrArg Subtype.val h)⟩⟩
  have hann : Module.annihilator R N = p := le_antisymm (fun r hr ↦ by
    rw [hz,mem_colon_singleton,mem_bot]; exact congrArg Subtype.val (Module.mem_annihilator.mp hr (⟨z,hzN⟩ : N)))
    (fun r hr ↦ Module.mem_annihilator.mpr fun w ↦ Subtype.ext (w.2 r hr))
  obtain ⟨v,hv,hvm,hvr⟩ := regular_length_mod_list e t u (by omega) ht hur (fun x hx ↦ le_maximalIdeal ‹p.IsPrime›.ne_top (htp x hx)) hum
  let F : (R ⧸ (Ideal.ofList t • (⊤ : Submodule R R))) ≃ₗ[R] B := Submodule.quotEquivOfEq _ _ (by simp [I,smul_eq_mul])
  have hr := regular_on_killed_submodule p B v ((F.isRegular_congr _).mp hvr) hvm (by omega)
  exact ⟨N,_,_,inferInstance,inferInstance,hann,v,hr,hvm,by rw [hv,he]⟩

lemma closedPointHeight_le_three [IsRegularLocalRing R] (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    (hr : (a⊔p).radical = maximalIdeal R) (h3 : (maximalIdeal R).height ≤ 3) :
    (maximalIdeal R).height ≤ a.height+p.height := by
  have : IsDomain R := regularLocal_isDomain
  by_cases ha : a = ⊥
  · subst a
    rw [bot_sup_eq,‹p.IsPrime›.isRadical.radical] at hr
    rw [← hr]; exact le_add_self
  by_cases hp : p = ⊥
  · subst p
    rw [sup_bot_eq,‹a.IsPrime›.isRadical.radical] at hr
    rw [← hr]; exact le_self_add
  have H (q : Ideal R) [q.IsPrime] (hq : q ≠ ⊥) : HasFiniteCohenMacaulayModule q := by
    let T := R ⧸ q
    have : IsLocalRing T := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I:=q))
    obtain ⟨e,he⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I:=maximalIdeal T))
    have hd : ringKrullDim T = (e : WithBot ℕ∞) := by rw [← maximalIdeal_height_eq_ringKrullDim,← he]; rfl
    apply finiteCM_of_quotient_dim_le_two q e hd
    have h1 := Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hq)
    have h := regularLocal_height_add_dim_quotient q
    rw [show ringKrullDim (R ⧸ q) = _ from hd,← maximalIdeal_height_eq_ringKrullDim] at h
    have h' : q.height + e = (maximalIdeal R).height := by exact_mod_cast h
    have H : (1:ℕ∞)+e ≤ 3 := (add_le_add_left h1 e).trans (h'.le.trans h3)
    have : 1+e ≤ 3 := by exact_mod_cast H
    omega
  exact closedPointHeight_finiteCM a p (H a ha) (H p hp) hr

end SmallCM

section CoordinateResolution
open CategoryTheory

/-- Finite free coordinates for an augmented bounded resolution. Vanishing
ranks beyond b make it usable in alternating length sums. -/
def HasCoordinateResolution (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (b : ℕ) : Prop :=
  ∃ (r : ℕ → ℕ) (d : ∀ i, (Fin (r (i+1)) → R) →ₗ[R] (Fin (r i) → R))
      (a : (Fin (r 0) → R) →ₗ[R] M),
    Function.Surjective a ∧ Function.Exact (d 0) a ∧
    (∀ i, Function.Exact (d (i+1)) (d i)) ∧ ∀ i, b < i → r i = 0

lemma coordinateResolution_of_pd [IsLocalRing R] [IsNoetherianRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (b : ℕ)
    (hp : HasProjectiveDimensionLE (ModuleCat.of R M) b) : HasCoordinateResolution R M b := by
  classical
  induction b generalizing M with
  | zero =>
    have := projective_iff_hasProjectiveDimensionLT_one.mpr hp
    have := (IsProjective.iff_projective (R:=R) (P:=M)).mpr this
    have := Module.finitePresentation_of_finite R M
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    let e := (Module.finBasis R M).equivFun.symm
    let r : ℕ → ℕ | 0 => Module.finrank R M | _+1 => 0
    refine ⟨r,fun _ ↦ 0,e.toLinearMap,e.surjective,?_,?_,?_⟩
    · intro z
      change e z = 0 ↔ z ∈ Set.range (0 : (Fin 0 → R) →ₗ[R] (Fin (Module.finrank R M) → R))
      simp
      exact eq_comm
    · intro i z
      have hz : z = 0 := Subsingleton.elim _ _
      exact ⟨fun _ ↦ ⟨0,hz.symm⟩,fun _ ↦ rfl⟩
    · rintro (_|i) hi
      · omega
      · rfl
  | succ b ih =>
    obtain ⟨P,_,_,_,_,f,hf⟩ := Module.exists_finite_presentation R M
    let e := (Module.finBasis R P).equivFun.symm
    let π := f.comp e.toLinearMap
    have hπ : Function.Surjective π := hf.comp e.surjective
    let K := LinearMap.ker π
    have hpdK := ((LinearMap.shortExact_shortComplexKer hπ).hasProjectiveDimensionLT_X₃_iff b inferInstance).mp hp
    obtain ⟨r,d,a,ha,he,hd,hb⟩ := ih K hpdK
    let r' : ℕ → ℕ | 0 => Module.finrank R P | i+1 => r i
    let d' : ∀ i, (Fin (r' (i+1)) → R) →ₗ[R] (Fin (r' i) → R)
      | 0 => K.subtype.comp a
      | i+1 => d i
    refine ⟨r',d',π,hπ,?_,?_,?_⟩
    · intro z
      constructor
      · intro hz
        obtain ⟨v,hv⟩ := ha (⟨z,hz⟩ : K)
        exact ⟨v,congrArg Subtype.val hv⟩
      · rintro ⟨v,rfl⟩
        exact (a v).property
    · intro i
      cases i with
      | zero =>
        intro z
        change (a z).val = 0 ↔ _
        rw [← he z]
        exact ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩
      | succ i => exact hd i
    · rintro (_|i) hi
      · omega
      · exact hb i (by omega)

open scoped Pointwise

private noncomputable def quotientCoordinates [Algebra R S] (x : R)
    (hs : Function.Surjective (algebraMap R S)) (hk : RingHom.ker (algebraMap R S) = Ideal.span {x})
    (m : ℕ) : QuotSMulTop x (Fin m → R) ≃ₗ[R] (Fin m → S) := by
  let f : (Fin m → R) →ₗ[R] (Fin m → S) := LinearMap.pi fun i ↦ (Algebra.linearMap R S).comp (LinearMap.proj i)
  have he : x • (⊤ : Submodule R (Fin m → R)) = LinearMap.ker f := by
    ext z
    constructor
    · rintro ⟨u,_,rfl⟩
      change f (x • u) = 0
      ext i
      change algebraMap R S (x * u i) = 0
      rw [map_mul,show algebraMap R S x = 0 from (show x ∈ RingHom.ker (algebraMap R S) from hk ▸ Ideal.mem_span_singleton_self _),zero_mul]
    · intro hz
      have hh (i : Fin m) : ∃ t, z i = x*t := by
        apply Ideal.mem_span_singleton.mp
        rw [← hk]
        exact congrFun (show f z = 0 from hz) i
      choose t ht using hh
      exact ⟨t,trivial,funext fun i ↦ (ht i).symm⟩
  have hf : Function.Surjective f := fun z ↦ ⟨fun i ↦ (hs (z i)).choose,funext fun i ↦ (hs (z i)).choose_spec⟩
  exact (Submodule.quotEquivOfEq _ _ he).trans (LinearMap.quotKerEquivOfSurjective f hf)

/-- Pull a bounded coordinate resolution back from the regular quotient to
the reductions of ambient free modules. -/
lemma coordinate_resolution_on_hypersurface [Algebra R S] (x : R)
    (hs : Function.Surjective (algebraMap R S)) (hk : RingHom.ker (algebraMap R S) = Ideal.span {x})
    (M : Type) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    (b : ℕ) (H : HasCoordinateResolution S M b) :
    ∃ (r : ℕ → ℕ) (d : ∀ i, QuotSMulTop x (Fin (r (i+1)) → R) →ₗ[R] QuotSMulTop x (Fin (r i) → R))
      (a : QuotSMulTop x (Fin (r 0) → R) →ₗ[R] M), Function.Surjective a ∧ Function.Exact (d 0) a ∧
      (∀ i, Function.Exact (d (i+1)) (d i)) ∧ ∀ i, b < i → r i = 0 := by
  obtain ⟨r,d,a,ha,he,hd,hb⟩ := H
  let e (i : ℕ) := quotientCoordinates x hs hk (r i)
  let d' (i : ℕ) := (e i).symm.toLinearMap.comp (((d i).restrictScalars R).comp (e (i+1)).toLinearMap)
  let a' := (a.restrictScalars R).comp (e 0).toLinearMap
  refine ⟨r,d',a',ha.comp (e 0).surjective,?_,?_,hb⟩
  · intro z
    change a (e 0 z) = 0 ↔ _
    rw [he]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨(e 1).symm w,by simpa [d'] using congrArg (e 0).symm hw⟩
    · rintro ⟨w,rfl⟩
      exact ⟨e 1 w,by simp [d']⟩
  · intro i z
    change (e i).symm (d i (e (i+1) z)) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff,hd i]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨(e (i+2)).symm w,by simpa [d'] using congrArg (e (i+1)).symm hw⟩
    · rintro ⟨w,rfl⟩
      exact ⟨e (i+2) w,by simp [d']⟩

lemma regularLocal_coordinateResolution [IsRegularLocalRing R] (M : Type) [AddCommGroup M]
    [Module R M] [Module.Finite R M] : HasCoordinateResolution R M (maximalIdeal R).spanFinrank :=
  coordinateResolution_of_pd M _ (regularLocal_pd_bound M)

end CoordinateResolution

section HomologyLength
open CategoryTheory HomologicalComplex ShortComplex.ShortExact

noncomputable def intLength (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : ℤ :=
  (Module.length R M).toNat

private lemma intLength_of_exact {U M N : Type} [AddCommGroup U] [AddCommGroup M] [AddCommGroup N]
    [Module R U] [Module R M] [Module R N] (f : U →ₗ[R] M) (g : M →ₗ[R] N)
    (h : Function.Exact f g) (hM : IsFiniteLength R M) :
    intLength R M = intLength R (LinearMap.range f) + intLength R (LinearMap.range g) := by
  let G := g.rangeRestrict
  have he : Function.Exact f G := by
    intro m
    rw [← h m]
    exact Subtype.ext_iff
  have hG : Function.Surjective G := by
    rintro ⟨y,z,rfl⟩
    exact ⟨z,rfl⟩
  have H := Module.length_eq_add_of_exact (LinearMap.range f).subtype G
    (Submodule.subtype_injective _) hG (by
      intro m
      rw [he m]
      exact ⟨fun hm ↦ ⟨⟨m,hm⟩,rfl⟩,fun ⟨y,hy⟩ ↦ hy ▸ y.property⟩)
  have ha := IsFiniteLength.of_injective hM (Submodule.subtype_injective (LinearMap.range f))
  have hb := IsFiniteLength.of_surjective hM hG
  simp only [intLength,H,ENat.toNat_add (Module.length_ne_top_iff.mpr ha) (Module.length_ne_top_iff.mpr hb),Nat.cast_add]

/-- Additivity of the alternating sum of finite homology lengths, over a
finite interval of an integer-graded short exact sequence of chain complexes.
The connecting homomorphisms at the two ends are assumed zero. -/
lemma homology_length_euler_add (S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℤ)) (h : S.ShortExact)
    (b : ℤ) (n : ℕ)
    (hfin : ∀ i : ℤ, IsFiniteLength R (S.X₁.homology i) ∧ IsFiniteLength R (S.X₂.homology i) ∧
      IsFiniteLength R (S.X₃.homology i))
    (hlo : h.δ b (b-1) (by change b-1+1=b; omega) = 0)
    (hhi : h.δ (b+n) (b+n-1) (by change b+n-1+1=b+n; omega) = 0) :
    ∑ k ∈ Finset.range n, (-1:ℤ)^k * (intLength R (S.X₂.homology (b+k)) -
      intLength R (S.X₁.homology (b+k)) - intLength R (S.X₃.homology (b+k))) = 0 := by
  let D (i : ℤ) := (h.δ i (i-1) (by change i-1+1=i; omega)).hom
  let L (i : ℤ) := intLength R (LinearMap.range (D i))
  let v (i : ℤ) := intLength R (S.X₂.homology i) - intLength R (S.X₁.homology i) -
    intLength R (S.X₃.homology i)
  have balance (i : ℤ) : v i = -L (i+1)-L i := by
    let f := (homologyMap S.f i).hom
    let g := (homologyMap S.g i).hom
    have H₁ := intLength_of_exact (h.δ (i+1) i (by rfl)).hom f
      ((moduleCat_exact_iff_function_exact _).mp (h.homology_exact₁ (i+1) i (by rfl))) (hfin i).1
    have H₂ := intLength_of_exact f g
      ((moduleCat_exact_iff_function_exact _).mp (h.homology_exact₂ i)) (hfin i).2.1
    have H₃ := intLength_of_exact g (D i)
      ((moduleCat_exact_iff_function_exact _).mp (h.homology_exact₃ i (i-1) (by change i-1+1=i; omega))) (hfin i).2.2
    have hL : L (i+1) = intLength R (LinearMap.range (h.δ (i+1) i (by rfl)).hom) := by
      have congrLen (j k : ℤ) (eq : j = k) (hj : (ComplexShape.down ℤ).Rel (i+1) j)
          (hk : (ComplexShape.down ℤ).Rel (i+1) k) :
          intLength R (LinearMap.range (h.δ (i+1) j hj).hom) =
            intLength R (LinearMap.range (h.δ (i+1) k hk).hom) := by subst k; rfl
      exact congrLen _ _ (by omega) _ _
    change intLength R (S.X₃.homology i) = _ + L i at H₃
    dsimp only [v]
    rw [hL,H₁,H₂,H₃]
    ring
  have sum_eq (m : ℕ) : ∑ k ∈ Finset.range m, (-1:ℤ)^k * v (b+k) =
      (-1:ℤ)^m * L (b+m) - L b := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,balance,pow_succ,Nat.cast_succ,← add_assoc]
      ring
  have zeroLen (i : ℤ) (hi : D i = 0) : L i = 0 := by
    change intLength R (LinearMap.range (D i)) = 0
    rw [hi,LinearMap.range_zero]
    simp [intLength]
  have z₁ := zeroLen b (by dsimp only [D]; rw [hlo]; rfl)
  have z₂ := zeroLen (b+n) (by dsimp only [D]; rw [hhi]; rfl)
  simpa only [z₁,z₂,mul_zero,sub_zero] using sum_eq n

/-- If the left term's homology is the right term's homology shifted by one
degree, the middle term has Euler characteristic zero over its full support.
No splitting of homology is required. -/
lemma homology_length_euler_cancel_shift (S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℤ))
    (h : S.ShortExact) (b : ℤ) (n : ℕ)
    (hfin : ∀ i : ℤ, IsFiniteLength R (S.X₁.homology i) ∧ IsFiniteLength R (S.X₂.homology i) ∧
      IsFiniteLength R (S.X₃.homology i))
    (hshift : ∀ i : ℤ, intLength R (S.X₃.homology i) = intLength R (S.X₁.homology (i+1)))
    (hz : intLength R (S.X₁.homology b) = 0)
    (hend : intLength R (S.X₁.homology (b+n)) = 0)
    (hlo : h.δ b (b-1) (by change b-1+1=b; omega) = 0)
    (hhi : h.δ (b+n) (b+n-1) (by change b+n-1+1=b+n; omega) = 0) :
    ∑ k ∈ Finset.range n, (-1:ℤ)^k * intLength R (S.X₂.homology (b+k)) = 0 := by
  let L (i : ℤ) := intLength R (S.X₁.homology i)
  have tel (m : ℕ) : ∑ k ∈ Finset.range m, (-1:ℤ)^k * (L (b+k) + L (b+k+1)) =
      L b - (-1:ℤ)^m * L (b+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,pow_succ,Nat.cast_succ,← add_assoc]
      ring
  have T := tel n
  change L b = 0 at hz
  change L (b+_) = 0 at hend
  rw [hz,hend,mul_zero,sub_zero] at T
  -- The two outer sums cancel. Group their summands before using additivity.
  have heq : ∑ k ∈ Finset.range n, (-1:ℤ)^k * intLength R (S.X₂.homology (b+k)) =
      (∑ k ∈ Finset.range n, (-1:ℤ)^k * (intLength R (S.X₂.homology (b+k)) -
        intLength R (S.X₁.homology (b+k)) - intLength R (S.X₃.homology (b+k)))) +
      ∑ k ∈ Finset.range n, (-1:ℤ)^k * (L (b+k) + L (b+k+1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hshift]
    dsimp [L]
    ring
  rw [heq, T, add_zero]
  exact homology_length_euler_add S h b n hfin hlo hhi

end HomologyLength

section HypersurfaceResolution
variable {F₀ F₁ F₂ F₃ : Type} [AddCommGroup F₀] [AddCommGroup F₁] [AddCommGroup F₂] [AddCommGroup F₃]
  [Module R F₀] [Module R F₁] [Module R F₂] [Module R F₃]

/-- Divide a lifted composite by the hypersurface equation. The division is
linear because multiplication by the equation is injective on the target. -/
lemma divide_linear_map (x : R) (hx : IsSMulRegular F₀ x) (f : F₁ →ₗ[R] F₀)
    (hf : ∀ z, ∃ u, x • u = f z) : ∃ h : F₁ →ₗ[R] F₀, ∀ z, x • h z = f z := by
  choose h hh using hf
  refine ⟨{ toFun := h, map_add' := ?_, map_smul' := ?_ }, hh⟩
  · intro a b
    apply hx
    change x • h (a + b) = x • (h a + h b)
    rw [smul_add,hh,hh,hh,map_add]
  · intro r a
    apply hx
    change x • h (r • a) = x • (r • h a)
    rw [smul_comm x r,hh,hh,map_smul]

/-- Consecutive maps in the two-row free resolution over the ambient ring.
The composite of the two indicated lifts is multiplication by x times h. -/
def hypersurfaceBlock (x : R) (d₀ : F₁ →ₗ[R] F₀) (d₁ : F₂ →ₗ[R] F₁)
    (h : F₂ →ₗ[R] F₀) : F₂ × F₁ →ₗ[R] F₁ × F₀ :=
  (d₁.coprod (x • LinearMap.id)).prod ((-h).coprod (-d₀))

/-- Exactness of a lifted resolution modulo x gives exactness of its two-row
ambient resolution. The second component of a preimage follows by cancellation
of x. This argument also applies if either end of the sequence is zero. -/
lemma hypersurfaceBlock_exact (x : R) (hx₀ : IsSMulRegular F₀ x) (hx₁ : IsSMulRegular F₁ x)
    (d₀ : F₁ →ₗ[R] F₀) (d₁ : F₂ →ₗ[R] F₁) (d₂ : F₃ →ₗ[R] F₂)
    (h₁ : F₂ →ₗ[R] F₀) (h₂ : F₃ →ₗ[R] F₁)
    (hh₁ : ∀ z, x • h₁ z = d₀ (d₁ z)) (hh₂ : ∀ z, x • h₂ z = d₁ (d₂ z))
    (hex : ∀ u v, d₁ u = x • v → ∃ w t, u = d₂ w + x • t) :
    Function.Exact (hypersurfaceBlock x d₁ d₂ h₂) (hypersurfaceBlock x d₀ d₁ h₁) := by
  rintro ⟨u,v⟩
  constructor
  · intro hz
    have hz' : d₁ u + x • v = 0 := congrArg Prod.fst hz
    obtain ⟨w,t,rfl⟩ := hex u (-v) (by simpa only [smul_neg,eq_neg_iff_add_eq_zero] using hz')
    refine ⟨(w,t), Prod.ext rfl (hx₁ ?_)⟩
    change x • (-h₂ w + -d₁ t) = x • v
    rw [smul_add,smul_neg,smul_neg,hh₂]
    rw [map_add,map_smul] at hz'
    calc
      _ = -(d₁ (d₂ w) + x • d₁ t) := by abel
      _ = _ := by rw [eq_neg_of_add_eq_zero_left hz',neg_neg]
  · rintro ⟨⟨w,t⟩,h⟩
    have hu : d₂ w + x • t = u := congrArg Prod.fst h
    have hv : -h₂ w + -d₁ t = v := congrArg Prod.snd h
    have hc : h₁ (d₂ w) = d₀ (h₂ w) := hx₀ (by
      change x • h₁ (d₂ w) = x • d₀ (h₂ w)
      rw [hh₁,← map_smul,hh₂])
    apply Prod.ext
    · change d₁ u + x • v = 0
      rw [← hu,← hv,map_add,map_smul,smul_add,smul_neg,smul_neg,hh₂]
      abel
    · change -h₁ u + -d₀ v = 0
      rw [← hu,← hv,map_add,map_add,map_neg,map_neg,map_smul,hh₁,hc]
      abel

open scoped Pointwise

private lemma divide_composite_mod (x : R) (hx : IsSMulRegular F₀ x)
    (f : F₂ →ₗ[R] F₁) (g : F₁ →ₗ[R] F₀)
    (hz : ∀ z, QuotSMulTop.map x g (QuotSMulTop.map x f z) = 0) :
    ∃ h : F₂ →ₗ[R] F₀, ∀ z, x • h z = g (f z) := by
  apply divide_linear_map x hx (g.comp f)
  intro z
  have H := Submodule.Quotient.mk_eq_zero _ |>.mp (hz (Submodule.Quotient.mk z))
  obtain ⟨y,_,hy⟩ := (show g (f z) ∈ x • (⊤ : Submodule R F₀) from H)
  exact ⟨y,hy⟩

/-- Two consecutive exactness assertions over the hypersurface produce adjacent
ambient differentials and an exact sequence between them. -/
lemma exact_blocks_of_quotient_resolution (x : R) (hx₀ : IsSMulRegular F₀ x)
    (hx₁ : IsSMulRegular F₁ x) (d₀ : F₁ →ₗ[R] F₀) (d₁ : F₂ →ₗ[R] F₁) (d₂ : F₃ →ₗ[R] F₂)
    (h₀ : Function.Exact (QuotSMulTop.map x d₁) (QuotSMulTop.map x d₀))
    (h₁ : Function.Exact (QuotSMulTop.map x d₂) (QuotSMulTop.map x d₁)) :
    ∃ (e₁ : F₂ →ₗ[R] F₀) (e₂ : F₃ →ₗ[R] F₁),
      (∀ z, x • e₁ z = d₀ (d₁ z)) ∧ (∀ z, x • e₂ z = d₁ (d₂ z)) ∧
      Function.Exact (hypersurfaceBlock x d₁ d₂ e₂) (hypersurfaceBlock x d₀ d₁ e₁) := by
  obtain ⟨e₁,he₁⟩ := divide_composite_mod x hx₀ d₁ d₀ h₀.apply_apply_eq_zero
  obtain ⟨e₂,he₂⟩ := divide_composite_mod x hx₁ d₂ d₁ h₁.apply_apply_eq_zero
  refine ⟨e₁,e₂,he₁,he₂,hypersurfaceBlock_exact x hx₀ hx₁ d₀ d₁ d₂ e₁ e₂ he₁ he₂ ?_⟩
  intro u v huv
  have hzero : QuotSMulTop.map x d₁ (Submodule.Quotient.mk u) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (huv ▸ ⟨v,trivial,rfl⟩)
  obtain ⟨z,hz⟩ := (h₁ _).mp hzero
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hm : u-d₂ w ∈ x • (⊤ : Submodule R F₂) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (x • (⊤ : Submodule R F₂)).mkQ (u-d₂ w) = 0
    rw [map_sub,sub_eq_zero]
    exact hz.symm
  obtain ⟨t,_,ht⟩ := hm
  change x • t = u - d₂ w at ht
  exact ⟨w,t,by rw [ht]; abel⟩

/-- Lift a differential between reductions of projective modules. -/
lemma lift_mod_smul_linear (x : R) [Module.Projective R F₁]
    (f : QuotSMulTop x F₁ →ₗ[R] QuotSMulTop x F₀) :
    ∃ d : F₁ →ₗ[R] F₀, QuotSMulTop.map x d = f := by
  let q₀ := (x • (⊤ : Submodule R F₀)).mkQ
  let q₁ := (x • (⊤ : Submodule R F₁)).mkQ
  obtain ⟨d,hd⟩ := Module.projective_lifting_property q₀ (f.comp q₁) (Submodule.mkQ_surjective _)
  refine ⟨d,LinearMap.ext fun z ↦ ?_⟩
  obtain ⟨t,rfl⟩ := (x • (⊤ : Submodule R F₁)).mkQ_surjective z
  exact DFunLike.congr_fun hd t

/-- A projective resolution of an x-annihilated module, written using reductions
of ambient projectives, lifts to an exact augmented complex over the ambient
ring. The adjacent block differentials all use the same divided composites. -/
lemma hypersurface_lift_resolution {M : Type} [AddCommGroup M] [Module R M]
    (x : R) (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    [∀ i, Module.Projective R (F i)] (hx : ∀ i, IsSMulRegular (F i) x)
    (d : ∀ i, QuotSMulTop x (F (i+1)) →ₗ[R] QuotSMulTop x (F i))
    (aug : QuotSMulTop x (F 0) →ₗ[R] M) (hs : Function.Surjective aug)
    (he : Function.Exact (d 0) aug) (hd : ∀ i, Function.Exact (d (i+1)) (d i)) :
    ∃ (D : ∀ i, F (i+1) →ₗ[R] F i) (E : ∀ i, F (i+2) →ₗ[R] F i),
      (∀ i, QuotSMulTop.map x (D i) = d i) ∧ (∀ i z, x • E i z = D i (D (i+1) z)) ∧
      let q := (x • (⊤ : Submodule R (F 0))).mkQ
      let B := (D 0).coprod (x • LinearMap.id)
      Function.Surjective (aug.comp q) ∧ Function.Exact B (aug.comp q) ∧
      Function.Exact (hypersurfaceBlock x (D 0) (D 1) (E 0)) B ∧
      ∀ i, Function.Exact (hypersurfaceBlock x (D (i+1)) (D (i+2)) (E (i+1)))
        (hypersurfaceBlock x (D i) (D (i+1)) (E i)) := by
  choose D hD using fun i ↦ lift_mod_smul_linear x (d i)
  choose E hE using fun i ↦ divide_composite_mod x (hx i) (D (i+1)) (D i)
    (by rw [hD,hD]; exact (hd i).apply_apply_eq_zero)
  have liftPreimage (i : ℕ) (u : F (i+1)) (v : F i) (hu : D i u = x • v) :
      ∃ w t, u = D (i+1) w + x • t := by
    have hz : d i (Submodule.Quotient.mk u) = 0 := by
      rw [← hD i]; exact (Submodule.Quotient.mk_eq_zero _).mpr (hu ▸ ⟨v,trivial,rfl⟩)
    obtain ⟨z,hz'⟩ := (hd i _).mp hz
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [← hD (i+1)] at hz'
    have hm : u-D (i+1) w ∈ x • (⊤ : Submodule R (F (i+1))) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (x • (⊤ : Submodule R (F (i+1)))).mkQ (u-D (i+1) w) = 0
      rw [map_sub,sub_eq_zero]; exact hz'.symm
    obtain ⟨t,_,ht⟩ := hm
    change x • t = u - D (i+1) w at ht
    exact ⟨w,t,by rw [ht]; abel⟩
  refine ⟨D,E,hD,hE,hs.comp (Submodule.mkQ_surjective _),?_,?_,fun i ↦
    hypersurfaceBlock_exact x (hx i) (hx (i+1)) _ _ _ _ _ (hE i) (hE (i+1)) (liftPreimage (i+1))⟩
  · intro u
    let q := (x • (⊤ : Submodule R (F 0))).mkQ
    constructor
    · intro hu
      obtain ⟨z,hz⟩ := (he _).mp hu
      obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [← hD 0] at hz
      have hm : u-D 0 w ∈ x • (⊤ : Submodule R (F 0)) := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change q (u-D 0 w) = 0
        rw [map_sub,sub_eq_zero]; exact hz.symm
      obtain ⟨t,_,ht⟩ := hm
      change x • t = u-D 0 w at ht
      exact ⟨(w,t),show D 0 w+x • t = u by rw [ht]; abel⟩
    · rintro ⟨⟨w,t⟩,rfl⟩
      change aug (q (D 0 w+x • t)) = 0
      have ht : q (x • t) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨t,trivial,rfl⟩
      rw [map_add,ht,add_zero]
      have h := he.apply_apply_eq_zero (Submodule.Quotient.mk w)
      rwa [← hD 0] at h
  · rintro ⟨u,v⟩
    constructor
    · intro h
      have hz : D 0 u + x • v = 0 := h
      obtain ⟨w,t,rfl⟩ := liftPreimage 0 u (-v) (by simpa only [smul_neg,eq_neg_iff_add_eq_zero] using hz)
      refine ⟨(w,t),Prod.ext rfl (hx 0 ?_)⟩
      change x • (-E 0 w + -D 0 t) = x • v
      rw [smul_add,smul_neg,smul_neg,hE]
      rw [map_add,map_smul] at hz
      calc
        _ = -(D 0 (D 1 w) + x • D 0 t) := by abel
        _ = _ := by rw [eq_neg_of_add_eq_zero_left hz,neg_neg]
    · rintro ⟨⟨w,t⟩,h⟩
      have hu : D 1 w + x • t = u := congrArg Prod.fst h
      have hv : -E 0 w + -D 0 t = v := congrArg Prod.snd h
      change D 0 u + x • v = 0
      rw [← hu,← hv,map_add,map_smul,smul_add,smul_neg,smul_neg,hE]
      abel

end HypersurfaceResolution

section AmbientResolution
open IsLocalRing
open scoped Pointwise

/-- A finite module over a regular hypersurface has a bounded free resolution
over the ambient domain whose differentials have the two-row form. -/
lemma regular_quotient_block_resolution [IsDomain R] [IsRegularLocalRing S] [Algebra R S]
    (x : R) (hx : x ≠ 0) (hg : Function.Surjective (algebraMap R S))
    (hk : RingHom.ker (algebraMap R S) = Ideal.span {x})
    (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M] [Module R M] [IsScalarTower R S M] :
    ∃ r : ℕ → ℕ, (∀ i, (maximalIdeal S).spanFinrank < i → r i = 0) ∧
    let F (i : ℕ) := Fin (r i) → R
    ∃ (D : ∀ i, F (i+1) →ₗ[R] F i) (E : ∀ i, F (i+2) →ₗ[R] F i) (ε : F 0 →ₗ[R] M),
      (∀ i z, x • E i z = D i (D (i+1) z)) ∧ Function.Surjective ε ∧
      (∃ a : QuotSMulTop x (F 0) →ₗ[R] M, Function.Surjective a ∧ Function.Exact (QuotSMulTop.map x (D 0)) a ∧
        ∀ i, Function.Exact (QuotSMulTop.map x (D (i+1))) (QuotSMulTop.map x (D i))) ∧
      let B := (D 0).coprod (x • (LinearMap.id : F 0 →ₗ[R] F 0))
      Function.Exact B ε ∧ Function.Exact (hypersurfaceBlock x (D 0) (D 1) (E 0)) B ∧
      ∀ i, Function.Exact (hypersurfaceBlock x (D (i+1)) (D (i+2)) (E (i+1)))
        (hypersurfaceBlock x (D i) (D (i+1)) (E i)) := by
  obtain ⟨r,d,a,ha,he,hd,hr⟩ := coordinate_resolution_on_hypersurface x hg hk M _
    (regularLocal_coordinateResolution M)
  let F (i : ℕ) := Fin (r i) → R
  have hxF (i : ℕ) : IsSMulRegular (F i) x := by
    intro u v huv
    exact funext fun j ↦ mul_left_cancel₀ hx (congrFun huv j)
  obtain ⟨D,E,hD,hE,hs,h₀,h₁,hall⟩ := hypersurface_lift_resolution x F hxF d a ha he hd
  exact ⟨r,hr,D,E,a.comp ((x • (⊤ : Submodule R (F 0))).mkQ),hE,hs,
    ⟨a,ha,by rw [hD]; exact he,fun i ↦ by rw [hD,hD]; exact hd i⟩,h₀,h₁,hall⟩

end AmbientResolution

section BlockComplex
variable (F : ℕ → Type)

/-- The degree-zero and positive terms of the two-row ambient resolution. -/
def hypersurfaceTerm : ℕ → Type
  | 0 => F 0
  | i+1 => F (i+1) × F i

instance [∀ i, AddCommGroup (F i)] (i : ℕ) : AddCommGroup (hypersurfaceTerm F i) := by
  cases i <;> unfold hypersurfaceTerm <;> infer_instance
instance [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] (i : ℕ) : Module R (hypersurfaceTerm F i) := by
  cases i <;> unfold hypersurfaceTerm <;> infer_instance
instance [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] [∀ i, Module.Free R (F i)] (i : ℕ) :
    Module.Free R (hypersurfaceTerm F i) := by
  cases i <;> unfold hypersurfaceTerm <;> infer_instance
instance [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] [∀ i, Module.Finite R (F i)] (i : ℕ) :
    Module.Finite R (hypersurfaceTerm F i) := by
  cases i <;> unfold hypersurfaceTerm <;> infer_instance

lemma hypersurfaceTerm_bounded (b : ℕ) (hb : ∀ i, b < i → Subsingleton (F i)) (i : ℕ) (hi : b+1 < i) :
    Subsingleton (hypersurfaceTerm F i) := by
  cases i with
  | zero => omega
  | succ i =>
    have := hb i (by omega)
    have := hb (i+1) (by omega)
    change Subsingleton (F (i+1) × F i)
    infer_instance

variable [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]

/-- A single differential family including the first differential and its
exceptional target. -/
def hypersurfaceDifferential (x : R) (D : ∀ i, F (i+1) →ₗ[R] F i) (E : ∀ i, F (i+2) →ₗ[R] F i) :
    ∀ i, hypersurfaceTerm F (i+1) →ₗ[R] hypersurfaceTerm F i
  | 0 => (D 0).coprod (x • (LinearMap.id : F 0 →ₗ[R] F 0))
  | i+1 => hypersurfaceBlock x (D i) (D (i+1)) (E i)

lemma hypersurfaceDifferential_exact (x : R) (D : ∀ i, F (i+1) →ₗ[R] F i)
    (E : ∀ i, F (i+2) →ₗ[R] F i)
    (h₀ : Function.Exact (hypersurfaceBlock x (D 0) (D 1) (E 0))
      ((D 0).coprod (x • (LinearMap.id : F 0 →ₗ[R] F 0))))
    (h : ∀ i, Function.Exact (hypersurfaceBlock x (D (i+1)) (D (i+2)) (E (i+1)))
      (hypersurfaceBlock x (D i) (D (i+1)) (E i))) :
    ∀ i, Function.Exact (hypersurfaceDifferential F x D E (i+1)) (hypersurfaceDifferential F x D E i)
  | 0 => h₀
  | i+1 => h i

end BlockComplex

section LengthGrowth
open IsLocalRing
open scoped Pointwise

private noncomputable def truncationLength (I a : Ideal R) (t : ℕ) : ℕ∞ :=
  Module.length R (R ⧸ (a ⊔ I^t))

private lemma truncationLength_mono (I a : Ideal R) : Monotone (truncationLength I a) := by
  intro t u h
  have H := sup_le_sup_left (Ideal.pow_le_pow_right h : I^u ≤ I^t) a
  let f := Ideal.Quotient.factorₐ R H
  exact Module.length_le_of_surjective f.toLinearMap (Ideal.Quotient.factor_surjective H)

/-- Artin-Rees separates successive layers along a strict inclusion of primes. -/
private lemma truncationLength_step [IsNoetherianRing R] (I a p : Ideal R) [a.IsPrime]
    (hap : a < p) : ∃ c : ℕ, ∀ t,
    truncationLength I a t + truncationLength I p (t+c) ≤ truncationLength I a (t+c) := by
  obtain ⟨x,hxp,hxa⟩ := SetLike.exists_of_lt hap
  let q := Ideal.Quotient.mk a
  let J := I.map q
  have hx : q x ≠ 0 := fun h ↦ hxa (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨c,hc⟩ := correct_row J (fun _ : Fin 1 ↦ q x)
  refine ⟨c,fun t ↦ ?_⟩
  let K := a ⊔ I^(t+c)
  let P := p ⊔ I^(t+c)
  have hKP : K ≤ P := sup_le_sup_right hap.le _
  let f := (Ideal.Quotient.factorₐ R hKP).toLinearMap
  let μ : R →ₗ[R] R ⧸ K := (Ideal.Quotient.mkₐ R K).toLinearMap.comp (LinearMap.mulLeft R x)
  have hμ : LinearMap.ker μ ≤ a ⊔ I^t := by
    intro r hr
    have H := Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk K (x*r) = 0 from hr)
    have hmap (s : ℕ) : (a ⊔ I^s).map q = J^s := by
      rw [Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,Ideal.map_pow]
    have hprod := Ideal.mem_map_of_mem q H
    change q (x*r) ∈ (a⊔I^(t+c)).map q at hprod
    rw [hmap,map_mul] at hprod
    obtain ⟨b,hb,hb'⟩ := hc t (fun _ ↦ q r) (by simpa using hprod)
    have hb0 : b 0 = 0 := (mul_eq_zero.mp (by simpa using hb : q x * b 0 = 0)).resolve_left hx
    have hqr : q r ∈ J^t := by simpa [hb0] using hb' 0
    rw [← hmap] at hqr
    have hr' : r ∈ ((a⊔I^t).map q).comap q := hqr
    rwa [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker,sup_eq_left.mpr le_sup_left] at hr'
  have he : LinearMap.range μ ≤ LinearMap.ker f := by
    rintro z ⟨r,rfl⟩
    change Ideal.Quotient.mk P (x*r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show p ≤ P from le_sup_left) (p.mul_mem_right _ hxp))
  have hl : truncationLength I a t ≤ Module.length R (LinearMap.range μ) := by
    rw [← μ.quotKerEquivRange.length_eq]
    exact Module.length_le_of_surjective (Ideal.Quotient.factorₐ R hμ).toLinearMap (Ideal.Quotient.factor_surjective hμ)
  have hle := Module.length_le_of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)
  have hh := Module.length_eq_add_of_exact (LinearMap.ker f).subtype f (Submodule.subtype_injective _)
    (Ideal.Quotient.factor_surjective hKP) (LinearMap.exact_subtype_ker_map f)
  exact (add_le_add_left (hl.trans hle) _).trans_eq hh.symm

/-- A prime chain of length d forces at least t^d composition factors
at a linearly stretched order of truncation. -/
private lemma truncationLength_chain [IsNoetherianRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I ≤ maximalIdeal R) (s : LTSeries (PrimeSpectrum R)) (n : ℕ) (hlen : s.length = n) :
    ∃ C : ℕ, ∀ t : ℕ, 0 < t → (t^n : ℕ) ≤ truncationLength I s.head.asIdeal (C*t) := by
  induction n generalizing s with
  | zero =>
    refine ⟨1,fun t ht ↦ ?_⟩
    rw [one_mul,pow_zero]
    have hprop := (sup_le (le_maximalIdeal s.head.isPrime.ne_top)
      ((Ideal.pow_le_self (by omega : t ≠ 0)).trans hI)).trans_lt (maximalIdeal.isMaximal R).lt_top
    have : Nontrivial (R ⧸ (s.head.asIdeal ⊔ I^t)) := Ideal.Quotient.nontrivial_iff.mpr hprop.ne
    exact Order.one_le_iff_ne_zero.mpr Module.length_pos.ne'
  | succ n ih =>
    have hpos : 0 < s.length := by omega
    let tail := s.tail (by omega)
    have htlen : tail.length = n := by change s.length - 1 = n; omega
    obtain ⟨B,hB⟩ := ih tail htlen
    have hlt : s.head.asIdeal < tail.head.asIdeal := s.step ⟨0,hpos⟩
    obtain ⟨c,hc⟩ := truncationLength_step I _ _ hlt
    refine ⟨B+c,fun t ht ↦ ?_⟩
    have block (i : ℕ) : (i*t^n : ℕ) ≤ truncationLength I s.head.asIdeal (B*t+c*i) := by
      induction i with
      | zero => simp
      | succ i hi =>
        have hb := (hB t ht).trans (truncationLength_mono I tail.head.asIdeal (Nat.le_add_right (B*t) (c*i+c)))
        have h := (add_le_add hi hb).trans (by simpa only [add_assoc] using hc (B*t+c*i))
        simpa [Nat.succ_mul,Nat.mul_succ, Nat.cast_add,add_assoc] using h
    rw [Nat.add_mul,pow_succ, Nat.mul_comm (t^n) t]
    exact block t

/-- The lengths along powers of a primary ideal grow at least as the
dimension-th power along a fixed linear rescaling. -/
lemma primary_length_growth [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R)
    (hr : I.radical = maximalIdeal R) (n : ℕ) (hd : ringKrullDim R = n) :
    ∃ C : ℕ, 0 < C ∧ ∀ t : ℕ, 0 < t →
      (t^n : ℕ) ≤ Module.length R (R ⧸ I^(C*t)) ∧ Module.length R (R ⧸ I^(C*t)) < ⊤ := by
  obtain ⟨s,_,hs⟩ := (maximalIdeal R).exists_ltSeries_length_eq_height
  have he := maximalIdeal_height_eq_ringKrullDim (R:=R)
  rw [← hs,hd] at he
  have hl : s.length = n := by exact_mod_cast he
  obtain ⟨C,hC⟩ := truncationLength_chain I (I.le_radical.trans_eq hr) s n hl
  refine ⟨C+1,by omega,fun t ht ↦ ⟨?_,?_⟩⟩
  · have H := (hC t ht).trans (truncationLength_mono _ _ (Nat.mul_le_mul_right t (Nat.le_succ C)))
    exact H.trans (Module.length_le_of_surjective (Ideal.Quotient.factorₐ R
      (le_sup_right : I^((C+1)*t) ≤ s.head.asIdeal ⊔ I^((C+1)*t))).toLinearMap (Ideal.Quotient.factor_surjective le_sup_right))
  · let J := I^((C+1)*t)
    have hJ : (maximalIdeal R) ∈ J.minimalPrimes := by
      rw [← Ideal.radical_minimalPrimes,show J.radical = _ from Ideal.radical_pow _ (by positivity),hr,
        Ideal.minimalPrimes_eq_subsingleton_self]; rfl
    have := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J hJ
    change Module.length R (R ⧸ J) < ⊤
    rw [Module.length_eq_of_surjective (R:=R ⧸ J) (M:=R ⧸ J) (S:=R) Ideal.Quotient.mk_surjective]
    exact Module.length_ne_top.lt_top

end LengthGrowth

section ArtinReesLengths
open scoped Pointwise
variable {M : Type} [AddCommGroup M] [Module R M]

/-- Length of the image of V in M/U. -/
noncomputable def imageLength (U V : Submodule R M) := Module.length R (V.map U.mkQ)

lemma imageLength_smul_le (U V : Submodule R M) (s : Finset R) :
    let I := Ideal.span (s : Set R)
    imageLength (I • U) (I • V) ≤ s.card * imageLength U V := by
  classical
  let I := Ideal.span (s : Set R)
  let q := (I • U).mkQ
  let P := V.map U.mkQ
  let W := (I • V).map q
  have hI (i : s) : (i : R) ∈ I := Ideal.subset_span i.property
  let f (i : s) : (M ⧸ U) →ₗ[R] (M ⧸ (I • U)) :=
    U.mapQ (I • U) ((i : R) • LinearMap.id) (fun u hu ↦ by
      change (i:R) • u ∈ I • U
      exact Submodule.smul_mem_smul (hI i) hu)
  let g (i : s) : P →ₗ[R] W := ((f i).comp P.subtype).codRestrict W (by
    rintro ⟨z,u,hu,rfl⟩
    exact ⟨(i:R) • u,Submodule.smul_mem_smul (hI i) hu,rfl⟩)
  let F : (s → P) →ₗ[R] W := ∑ i, (g i).comp (LinearMap.proj i)
  have gen (i : s) (z : M) (hz : z ∈ V) :
      ∃ w, (F w : M ⧸ (I • U)) = q ((i:R) • z) := by
    let u : P := ⟨U.mkQ z,Submodule.mem_map_of_mem hz⟩
    refine ⟨Pi.single i u,?_⟩
    have H : F (Pi.single i u) = g i u := by
      change (∑ j, (g j).comp (LinearMap.proj j)) (Pi.single i u) = _
      rw [LinearMap.sum_apply,Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · simp
    rw [H]; rfl
  have sur : Function.Surjective F := by
    rintro ⟨y,z,hz,rfl⟩
    suffices ∃ w, (F w : M ⧸ (I • U)) = q z by
      obtain ⟨w,hw⟩ := this; exact ⟨w,Subtype.ext hw⟩
    refine Submodule.smul_induction_on hz (fun r hr v hv ↦ ?_) (fun u v ⟨w,hw⟩ ⟨z,hz⟩ ↦ ?_)
    · induction hr using Submodule.span_induction with
      | mem r hr => exact gen ⟨r,hr⟩ v hv
      | zero => exact ⟨0,by simp⟩
      | add r t _ _ hr ht =>
        obtain ⟨w,hw⟩ := hr
        obtain ⟨z,hz⟩ := ht
        exact ⟨w+z,by simp [add_smul,hw,hz]⟩
      | smul k r _ hr =>
        obtain ⟨w,hw⟩ := hr
        exact ⟨k • w,by simp [mul_smul,hw]⟩
    · exact ⟨w+z,by simp [hw,hz]⟩
  have H := Module.length_le_of_surjective F sur
  change Module.length R W ≤ (s.card : ℕ∞) * Module.length R P
  simpa only [Module.length_pi_of_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    nsmul_eq_mul] using H

/-- Artin-Rees bounds the error of reducing an inclusion modulo powers of I
by the number of generators of a power times one fixed error length. -/
lemma artinRees_defect_length [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R) (N : Submodule R M) :
    let D (t : ℕ) := imageLength (I^t • N) (I^t • (⊤ : Submodule R M) ⊓ N)
    ∃ c : ℕ, ∀ k : ℕ, D (k+c) ≤ ((I^k).spanFinrank : ℕ∞) * D c := by
  dsimp only
  obtain ⟨c,hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I N
  refine ⟨c,fun k ↦ ?_⟩
  rw [hc _ (by omega),Nat.add_sub_cancel,pow_add,Submodule.mul_smul]
  obtain ⟨s,hs,hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (I^k).fg_of_isNoetherianRing
  have H := imageLength_smul_le (I^c • N) (I^c • (⊤ : Submodule R M) ⊓ N) s
  change imageLength (Ideal.span (s : Set R) • _) (Ideal.span (s : Set R) • _) ≤ _ at H
  rwa [show Ideal.span (s : Set R) = I^k from hspan,hs] at H

/-- The degree-k monomials in any generating set generate the kth ideal
power. Counting unordered products saves one degree in the error estimate. -/
lemma spanFinrank_power_le_multichoose (s : Finset R) (k : ℕ) :
    ((Ideal.span (s : Set R))^k).spanFinrank ≤ s.card.multichoose k := by
  classical
  let I := Ideal.span (s : Set R)
  let m (k : ℕ) (u : Sym s k) := ((u : Multiset s).map Subtype.val).prod
  have hc {k : ℕ} (a : s) (u : Sym s k) : m (k+1) (Sym.cons a u) = a.val * m k u := by
    simp [m,Sym.coe_cons]
  have span (j : ℕ) : I^j = Ideal.span (Set.range (m j)) := by
    induction j with
    | zero =>
      have he : Set.range (m 0) = {1} := by
        ext r
        constructor
        · rintro ⟨u,rfl⟩
          rw [Sym.eq_nil_of_card_zero u]
          rfl
        · rintro rfl
          exact ⟨Sym.nil,rfl⟩
      simp [he]
    | succ j ih =>
      rw [pow_succ',ih,show I = _ from rfl,Ideal.span_mul_span']
      congr 1
      ext r
      constructor
      · rintro ⟨a,ha,_,⟨u,rfl⟩,rfl⟩
        exact ⟨Sym.cons ⟨a,ha⟩ u,hc _ _⟩
      · rintro ⟨u,rfl⟩
        obtain ⟨a,t,rfl⟩ := Sym.exists_eq_cons_of_succ u
        exact ⟨_,a.property,_,⟨t,rfl⟩,(hc _ _).symm⟩
  change (I^k).spanFinrank ≤ _
  rw [span k]
  apply (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range (m k))).trans
  have H := Set.ncard_image_le (f:=m k) (s:=Set.univ) (Set.finite_univ)
  simpa only [Set.image_univ,Set.ncard_univ,Nat.card_eq_fintype_card,Sym.card_sym_eq_multichoose,Fintype.card_coe] using H

open CategoryTheory

/-- The homology created by reducing an exact pair modulo I is the
Artin-Rees error for the inclusion of the outgoing image. -/
lemma reduced_homology_length {U N : Type} [AddCommGroup U] [Module R U]
    [AddCommGroup N] [Module R N] (f : U →ₗ[R] M) (g : M →ₗ[R] N)
    (h : Function.Exact f g) (I : Ideal R) :
    let f' := (f.reduceModIdeal I).restrictScalars R
    let g' := (g.reduceModIdeal I).restrictScalars R
    ∃ H : g'.comp f' = 0, Module.length R (ShortComplex.moduleCatMk f' g' H).homology =
      imageLength (I • LinearMap.range g) (I • (⊤ : Submodule R N) ⊓ LinearMap.range g) := by
  let f' := (f.reduceModIdeal I).restrictScalars R
  let g' := (g.reduceModIdeal I).restrictScalars R
  let PU := I • (⊤ : Submodule R U)
  let PM := I • (⊤ : Submodule R M)
  let PN := I • (⊤ : Submodule R N)
  have H : g'.comp f' = 0 := by
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := PU.mkQ_surjective z
    change PN.mkQ (g (f u)) = 0
    rw [h.apply_apply_eq_zero,map_zero]
  let S := ShortComplex.moduleCatMk f' g' H
  refine ⟨H,?_⟩
  let J := I • LinearMap.range g
  let W := (PN ⊓ LinearMap.range g).map J.mkQ
  have mapPM : PM.map g = J := by rw [show PM = _ from rfl,Submodule.map_smul'',Submodule.map_top]
  let G := PM.mapQ J g (Submodule.map_le_iff_le_comap.mp mapPM.le)
  let b : LinearMap.ker S.g.hom →ₗ[R] W := (G.comp (LinearMap.ker S.g.hom).subtype).codRestrict W (by
    rintro ⟨m,hm⟩
    obtain ⟨v,rfl⟩ := PM.mkQ_surjective m
    exact ⟨g v,⟨(Submodule.Quotient.mk_eq_zero _).mp hm,⟨v,rfl⟩⟩,rfl⟩)
  have hb : Function.Surjective b := by
    rintro ⟨z,v,⟨hv,t,rfl⟩,rfl⟩
    exact ⟨⟨PM.mkQ t,(Submodule.Quotient.mk_eq_zero _).mpr hv⟩,rfl⟩
  have hk : LinearMap.range S.moduleCatToCycles = LinearMap.ker b := by
    apply le_antisymm
    · rintro z ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := PU.mkQ_surjective u
      apply Subtype.ext
      change J.mkQ (g (f v)) = 0
      rw [h.apply_apply_eq_zero,map_zero]
    · rintro ⟨z,hz⟩ hbz
      obtain ⟨v,rfl⟩ := PM.mkQ_surjective z
      have hv : g v ∈ PM.map g := mapPM ▸ (Submodule.Quotient.mk_eq_zero _).mp
        (show J.mkQ (g v) = 0 from congrArg Subtype.val hbz)
      obtain ⟨t,ht,he⟩ := hv
      have hzero : g (v-t) = 0 := by rw [map_sub,he,sub_self]
      obtain ⟨w,hw⟩ := (h _).mp hzero
      refine ⟨PU.mkQ w,Subtype.ext ?_⟩
      change PM.mkQ (f w) = PM.mkQ v
      rw [hw,map_sub,show PM.mkQ t = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ht,sub_zero]
  have e := (Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivOfSurjective b hb)
  exact (S.moduleCatHomologyIso.toLinearEquiv.length_eq).trans e.length_eq

/-- If all the errors have finite length, their growth degree is strictly
smaller than the cardinality of a nonempty generating set. -/
lemma artinRees_defect_polynomial_bound [IsNoetherianRing R] [Module.Finite R M]
    (s : Finset R) (r : ℕ) (hs : s.card = r+1) (N : Submodule R M) :
    let I := Ideal.span (s : Set R)
    let D (t : ℕ) := imageLength (I^t • N) (I^t • (⊤ : Submodule R M) ⊓ N)
    (∀ t, D t ≠ ⊤) → ∃ B : ℕ, ∀ t : ℕ, D t ≤ (((t+1)^r * B : ℕ) : ℕ∞) := by
  classical
  intro I D hfin
  obtain ⟨c,hc⟩ := artinRees_defect_length I N
  let B := ∑ i ∈ Finset.range (c+1), (D i).toNat
  have hb (j : ℕ) (hj : j ≤ c) : D j ≤ (B : ℕ∞) := by
    rw [← ENat.natCast_toNat (hfin j)]
    exact_mod_cast (Finset.single_le_sum (f:=fun i ↦ (D i).toNat) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : j < c+1)))
  refine ⟨B,fun t ↦ ?_⟩
  by_cases ht : t ≤ c
  · apply (hb t ht).trans
    exact_mod_cast (Nat.le_mul_of_pos_left B (pow_pos (by omega) r))
  · let k := t-c
    have eq : t = k+c := by dsimp [k]; omega
    have H : D t ≤ ((I^k).spanFinrank : ℕ∞) * D c := eq ▸ hc k
    have hgen : (I^k).spanFinrank ≤ (t+1)^r := by
      apply (spanFinrank_power_le_multichoose s k).trans
      rw [hs,Nat.multichoose_eq,show r+1+k-1 = r+k by omega,add_comm r k,Nat.choose_symm_add]
      exact (Nat.choose_add_le_add_one_pow k r).trans (Nat.pow_le_pow_left (by omega) _)
    exact H.trans (by simpa only [Nat.cast_mul] using mul_le_mul' (Nat.cast_le.mpr hgen : ((I^k).spanFinrank : ℕ∞) ≤ ((t+1)^r : ℕ)) (hb c le_rfl))

/-- The closed-point length on a d-dimensional diagonal quotient eventually
exceeds the sum of any fixed finite family of Artin-Rees errors for d-generated
ideals, provided all those errors have finite length. -/
lemma diagonal_growth_exceeds_defects {D : Type} [CommRing D] [IsNoetherianRing D] [IsLocalRing D]
    [IsNoetherianRing R] (J : Ideal D) (hJ : J.radical = IsLocalRing.maximalIdeal D)
    (s : Finset R) (r : ℕ) (hs : s.card = r+1) (hd : ringKrullDim D = (r+1 : ℕ))
    (m : ℕ) (F : Fin m → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    [∀ i, Module.Finite R (F i)] (N : ∀ i, Submodule R (F i)) :
    let I := Ideal.span (s : Set R)
    let E (i : Fin m) (t : ℕ) := imageLength (I^t • N i) (I^t • (⊤ : Submodule R (F i)) ⊓ N i)
    (∀ i t, E i t ≠ ⊤) →
    ∃ t : ℕ, (∑ i, E i t) < Module.length D (D ⧸ J^t) := by
  intro I E hfin
  choose B hB using fun i ↦ artinRees_defect_polynomial_bound s r hs (N i) (hfin i)
  obtain ⟨C,hC,h⟩ := primary_length_growth J hJ (r+1) hd
  let b := ∑ i, B i
  let u := (C+1)^r * b + 1
  have hu : 0 < u := Nat.succ_pos _
  have bound : (∑ i, E i (C*u)) ≤ (((C*u+1)^r*b : ℕ) : ℕ∞) := by
    calc
      _ ≤ ∑ i, ((((C*u+1)^r * B i : ℕ)) : ℕ∞) := Finset.sum_le_sum fun i _ ↦ hB i _
      _ = _ := by simp [b,Finset.mul_sum]
  have lt : (C*u+1)^r*b < u^(r+1) := by
    have hle : C*u+1 ≤ (C+1)*u := by rw [Nat.add_mul,one_mul]; omega
    calc
      _ ≤ ((C+1)*u)^r*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle r)
      _ = u^r*((C+1)^r*b) := by rw [mul_pow]; ac_rfl
      _ < u^(r+1) := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (pow_pos hu _)
  exact ⟨C*u,(bound.trans_lt (Nat.cast_lt.mpr lt)).trans_le (h u hu).1⟩

end ArtinReesLengths

section ResolutionSupport
open IsLocalRing
open scoped Pointwise

/-- On each cycle module, multiplication by a scalar killing the augmentation
is the restriction of a boundary through a linear map on the whole free term. -/
lemma resolution_cycle_lift {M : Type} [AddCommGroup M] [Module R M]
    (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] [∀ i, Module.Projective R (F i)]
    (d : ∀ i, F (i+1) →ₗ[R] F i) (a : F 0 →ₗ[R] M)
    (he : Function.Exact (d 0) a) (hd : ∀ i, Function.Exact (d (i+1)) (d i))
    (x : R) (hx : x ∈ Module.annihilator R M) (i : ℕ) :
    ∃ h : F i →ₗ[R] F (i+1), ∀ z ∈ LinearMap.range (d i), d i (h z) = x • z := by
  have lift (k : ℕ) (g : F k →ₗ[R] F k) (hg : ∀ z, g z ∈ LinearMap.range (d k)) :
      ∃ h : F k →ₗ[R] F (k+1), ∀ z, d k (h z) = g z := by
    obtain ⟨h,hh⟩ := Module.projective_lifting_property (d k).rangeRestrict
      (g.codRestrict _ hg) (LinearMap.surjective_rangeRestrict _)
    exact ⟨h,fun z ↦ congrArg Subtype.val (DFunLike.congr_fun hh z)⟩
  induction i with
  | zero =>
    obtain ⟨h,hh⟩ := lift 0 (x • LinearMap.id) (fun z ↦ (he _).mp (by
      change a (x • z) = 0
      rw [map_smul,Module.mem_annihilator.mp hx]))
    exact ⟨h,fun z _ ↦ hh z⟩
  | succ i ih =>
    obtain ⟨s,hs⟩ := ih
    let g : F (i+1) →ₗ[R] F (i+1) := x • LinearMap.id - s.comp (d i)
    obtain ⟨h,hh⟩ := lift (i+1) g (fun z ↦ (hd i _).mp (by
      change d i (x • z - s (d i z)) = 0
      rw [map_sub,map_smul,hs _ ⟨z,rfl⟩,sub_self]))
    refine ⟨h,fun z hz ↦ ?_⟩
    rw [hh]
    change x • z - s (d i z) = _
    rw [(hd i z).mpr hz,map_zero,sub_zero]

/-- A finite module annihilated by an ideal primary to the closed point has
finite composition length. The module may be zero. -/
lemma length_ne_top_of_primary_annihilator [IsLocalRing R] [IsNoetherianRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (Q : Ideal R) (hq : Q.radical = maximalIdeal R) (ha : Q ≤ Module.annihilator R M) :
    Module.length R M ≠ ⊤ := by
  have hm : maximalIdeal R ∈ Q.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes,hq,Ideal.minimalPrimes_eq_subsingleton_self]; rfl
  have := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing Q hm
  have ht : Module.IsTorsionBySet R M Q := by
    rw [Module.isTorsionBySet_iff_subset_annihilator]
    exact ha
  let := ht.module
  have : Module.Finite (R ⧸ Q) M := (ht.semilinearMap.finite_iff_of_bijective Function.bijective_id).mp inferInstance
  apply Module.length_ne_top_iff.mpr
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨inferInstance,(ht.semilinearMap.isArtinian_iff_of_bijective Function.bijective_id).mpr inferInstance⟩

/-- All the Artin-Rees errors of a projective resolution of an isolated
intersection have finite length, including at the augmentation end. -/
lemma resolution_defect_finite [IsLocalRing R] [IsNoetherianRing R]
    {M : Type} [AddCommGroup M] [Module R M]
    (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    [∀ i, Module.Projective R (F i)] [∀ i, Module.Finite R (F i)]
    (d : ∀ i, F (i+1) →ₗ[R] F i) (a : F 0 →ₗ[R] M)
    (he : Function.Exact (d 0) a) (hd : ∀ i, Function.Exact (d (i+1)) (d i))
    (I J : Ideal R) (hr : (I ⊔ J).radical = maximalIdeal R)
    (hj : J ≤ Module.annihilator R M) (i t : ℕ) :
    let N := LinearMap.range (d i)
    imageLength (I^t • N) (I^t • (⊤ : Submodule R (F i)) ⊓ N) ≠ ⊤ := by
  intro N
  let U := I^t • N
  let P := I^t • (⊤ : Submodule R (F i))
  let W := (P ⊓ N).map U.mkQ
  change Module.length R W ≠ ⊤
  have hrad : (I^(t+1) ⊔ J).radical = maximalIdeal R := by
    rw [Ideal.radical_sup,Ideal.radical_pow _ (Nat.succ_ne_zero t),← Ideal.radical_sup,hr]
  apply length_ne_top_of_primary_annihilator W _ hrad
  apply sup_le
  · intro x hx
    apply Module.mem_annihilator.mpr
    rintro ⟨_,z,hz,rfl⟩
    apply Subtype.ext
    exact (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.smul_mem_smul (Ideal.pow_le_pow_right (Nat.le_succ t) hx) hz.2)
  · intro x hx
    obtain ⟨h,hh⟩ := resolution_cycle_lift F d a he hd x (hj hx) i
    apply Module.mem_annihilator.mpr
    rintro ⟨_,z,hz,rfl⟩
    apply Subtype.ext
    apply (Submodule.Quotient.mk_eq_zero U).mpr
    change x • z ∈ U
    rw [← hh z hz.2]
    have hmem := Submodule.mem_map_of_mem (f:=(d i).comp h) hz.1
    change ((d i).comp h) z ∈ P.map ((d i).comp h) at hmem
    rw [show P = _ from rfl,Submodule.map_smul'',Submodule.map_top] at hmem
    exact smul_mono_right _ (LinearMap.range_comp_le_range _ _) hmem

end ResolutionSupport

section HomologySupport
open CategoryTheory IsLocalRing
open scoped TensorProduct

/-- Two consecutive components of a homotopy for scalar multiplication. This
identity remains valid after tensoring with a nonflat coefficient module. -/
lemma resolution_scalar_homotopy {M : Type} [AddCommGroup M] [Module R M]
    (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] [∀ i, Module.Projective R (F i)]
    (d : ∀ i, F (i+1) →ₗ[R] F i) (a : F 0 →ₗ[R] M)
    (he : Function.Exact (d 0) a) (hd : ∀ i, Function.Exact (d (i+1)) (d i))
    (x : R) (hx : x ∈ Module.annihilator R M) (i : ℕ) :
    ∃ (s : F i →ₗ[R] F (i+1)) (h : F (i+1) →ₗ[R] F (i+2)),
      ∀ z, d (i+1) (h z) + s (d i z) = x • z := by
  obtain ⟨s,hs⟩ := resolution_cycle_lift F d a he hd x hx i
  let g : F (i+1) →ₗ[R] F (i+1) := x • LinearMap.id - s.comp (d i)
  have hg (z) : g z ∈ LinearMap.range (d (i+1)) := (hd i _).mp (by
    change d i (x • z - s (d i z)) = 0
    rw [map_sub,map_smul,hs _ ⟨z,rfl⟩,sub_self])
  obtain ⟨h,hh⟩ := Module.projective_lifting_property (d (i+1)).rangeRestrict
    (g.codRestrict _ hg) (LinearMap.surjective_rangeRestrict _)
  refine ⟨s,h,fun z ↦ ?_⟩
  have eq : d (i+1) (h z) = x • z - s (d i z) := congrArg Subtype.val (DFunLike.congr_fun hh z)
  rw [eq,sub_add_cancel]

/-- Passing to arbitrary tensor coefficients preserves the scalar homotopy on
cycles, even when the tensor sequence ceases to be exact. -/
lemma tensor_boundary_of_homotopy {U M N : Type} [AddCommGroup U] [Module R U]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (T : Type) [AddCommGroup T] [Module R T] (f : U →ₗ[R] M) (g : M →ₗ[R] N)
    (s : N →ₗ[R] M) (h : M →ₗ[R] U) (x : R) (hh : ∀ z, f (h z) + s (g z) = x • z)
    (z : T ⊗[R] M) (hz : g.lTensor T z = 0) :
    x • z ∈ LinearMap.range (f.lTensor T) := by
  have H (w : T ⊗[R] M) : f.lTensor T (h.lTensor T w) + s.lTensor T (g.lTensor T w) = x • w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul t m =>
      simp only [LinearMap.lTensor_tmul,← TensorProduct.tmul_add,hh,TensorProduct.tmul_smul]
    | add a b ha hb =>
      simp only [map_add,smul_add]
      rw [← ha,← hb]
      abel
  exact ⟨h.lTensor T z,by simpa only [hz,map_zero,add_zero] using H z⟩

/-- A scalar taking every cycle into the boundaries annihilates the categorical
homology object. -/
lemma homology_scalar_annihilator {U M N : Type} [AddCommGroup U] [Module R U]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : U →ₗ[R] M) (g : M →ₗ[R] N) (hg : g.comp f = 0) (x : R)
    (hx : ∀ z, g z = 0 → x • z ∈ LinearMap.range f) :
    x ∈ Module.annihilator R (ShortComplex.moduleCatMk f g hg).homology := by
  let S := ShortComplex.moduleCatMk f g hg
  let e := S.moduleCatHomologyIso.toLinearEquiv
  apply Module.mem_annihilator.mpr
  intro z
  apply e.injective
  rw [map_smul,map_zero]
  obtain ⟨y,hy⟩ := (LinearMap.range S.moduleCatToCycles).mkQ_surjective (e z)
  rw [← hy]
  change x • ((LinearMap.range S.moduleCatToCycles).mkQ y) = (0 : LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
  rw [← (LinearMap.range S.moduleCatToCycles).mkQ.map_smul x y]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  obtain ⟨u,hu⟩ := hx y.val y.property
  exact ⟨u,Subtype.ext hu⟩

end HomologySupport

section TensorResolutionSupport
open IsLocalRing CategoryTheory
open scoped TensorProduct

/-- On an isolated intersection, the positive homology of a finite free
resolution with finite tensor coefficients is of finite length. -/
lemma tensor_resolution_closed_point [IsNoetherianRing R] [IsLocalRing R]
    {M : Type} [AddCommGroup M] [Module R M] (T : Type) [AddCommGroup T] [Module R T] [Module.Finite R T]
    (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] [∀ i, Module.Projective R (F i)]
    [∀ i, Module.Finite R (F i)] (d : ∀ i, F (i+1) →ₗ[R] F i) (a : F 0 →ₗ[R] M)
    (he : Function.Exact (d 0) a) (hex : ∀ i, Function.Exact (d (i+1)) (d i))
    (I J : Ideal R) (hi : I ≤ Module.annihilator R T) (hj : J ≤ Module.annihilator R M)
    (hr : (I ⊔ J).radical = maximalIdeal R) (i : ℕ) :
    let f := (d (i+1)).lTensor T
    let g := (d i).lTensor T
    ∃ h : g.comp f = 0, IsFiniteLength R (ShortComplex.moduleCatMk f g h).homology := by
  intro f g
  have H : g.comp f = 0 := by
    ext t z
    simp [f,g,(hex i).apply_apply_eq_zero]
  let S := ShortComplex.moduleCatMk f g H
  refine ⟨H,Module.length_ne_top_iff.mp ?_⟩
  have : Module.Finite R (LinearMap.ker S.g.hom) := by
    change Module.Finite R (LinearMap.ker g)
    infer_instance
  have : Module.Finite R S.moduleCatLeftHomologyData.H := by
    change Module.Finite R (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  have : Module.Finite R S.homology :=
    Module.Finite.of_surjective S.moduleCatHomologyIso.toLinearEquiv.symm.toLinearMap
      S.moduleCatHomologyIso.toLinearEquiv.symm.surjective
  apply length_ne_top_of_primary_annihilator S.homology _ hr
  apply sup_le
  · intro x hx
    apply homology_scalar_annihilator f g H x
    intro z _
    have zero (w : T ⊗[R] F (i+1)) : x • w = 0 := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul t v => rw [TensorProduct.smul_tmul',Module.mem_annihilator.mp (hi hx),TensorProduct.zero_tmul]
      | add u v hu hv => rw [smul_add,hu,hv,add_zero]
    rw [zero]; exact Submodule.zero_mem _
  · intro x hx
    obtain ⟨s,h,hh⟩ := resolution_scalar_homotopy F d a he hex x (hj hx) i
    exact homology_scalar_annihilator f g H x (tensor_boundary_of_homotopy T (d (i+1)) (d i) s h x hh)

end TensorResolutionSupport

section ColengthEuler
open IsLocalRing

/-- A zero finite-length Euler sum bounds its degree-zero term by the sum of
the positive degrees. The primary quotient has finite length at every order. -/
lemma primary_colength_le_of_euler [IsNoetherianRing R] [IsLocalRing R]
    (Q : Ideal R) (hQ : Q.radical = maximalIdeal R) (t m : ℕ) (v : Fin m → ℕ∞)
    (he : (((Module.length R (R ⧸ Q^t)).toNat : ℤ) +
      ∑ i, (-1 : ℤ)^(i.val+1) * ((v i).toNat : ℤ)) = 0) :
    Module.length R (R ⧸ Q^t) ≤ ∑ i, v i := by
  let a := Module.length R (R ⧸ Q^t)
  have ha : a ≠ ⊤ := length_ne_top_of_primary_annihilator (R ⧸ Q^t) (Q^(t+1))
    (by rw [Ideal.radical_pow _ (Nat.succ_ne_zero t),hQ])
    (by rw [Ideal.annihilator_quotient]; exact Ideal.pow_le_pow_right (Nat.le_succ t))
  have he' : (a.toNat : ℤ) = ∑ i, -((-1 : ℤ)^(i.val+1) * ((v i).toNat : ℤ)) := by
    rw [Finset.sum_neg_distrib]
    change (a.toNat : ℤ) + _ = 0 at he
    omega
  have hn : a.toNat ≤ ∑ i, (v i).toNat := by
    exact_mod_cast (show (a.toNat : ℤ) ≤ ∑ i, ((v i).toNat : ℤ) by
      rw [he']
      apply Finset.sum_le_sum
      intro i _
      rcases Nat.even_or_odd (i.val+1) with hi|hi
      · rw [hi.neg_one_pow,one_mul]; omega
      · rw [hi.neg_one_pow,neg_one_mul,neg_neg])
  change a ≤ _
  rw [← ENat.natCast_toNat ha]
  exact (Nat.cast_le.mpr hn).trans (by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ ↦ ENat.natCast_toNat_le_self _)

end ColengthEuler

section ComplementaryDiagonal
open MvPowerSeries

private lemma finite_local_dimension (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] :
    ∃ d : ℕ, ringKrullDim B = d := by
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I:=maximalIdeal B))
  exact ⟨d, by rw [← maximalIdeal_height_eq_ringKrullDim, ← hd]; rfl⟩

private lemma product_dimension_of_flat_hom {A T B : Type} [CommRing A] [CommRing T] [CommRing B]
    [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing T] [IsNoetherianRing T] [Nontrivial B]
    (φ : A →+* T) (hφ : φ.Flat) (g : T →+* B) (hg : Function.Surjective g)
    (hk : (maximalIdeal A).map φ ≤ RingHom.ker g) (p : Ideal A) [p.IsPrime] :
    ringKrullDim (A ⧸ p) + ringKrullDim B ≤ ringKrullDim (T ⧸ p.map φ) := by
  let := φ.toAlgebra
  have : Module.Flat A T := hφ
  exact product_dimension_lower_bound g hg hk p

set_option maxHeartbeats 1800000 in
/-- In a complementary isolated intersection over a DVR the double series quotient
has dimension exactly the number of diagonal variables. Only the first factor
needs to be horizontal. -/
lemma complementary_diagonal_dimension (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (l n : ℕ) (hm : maximalIdeal V = Ideal.span {(l:V)})
    (a p : Ideal (MvPowerSeries (Fin n) V)) [a.IsPrime] [p.IsPrime]
    (ha : (l : MvPowerSeries (Fin n) V) ∉ a)
    (hr : (a⊔p).radical = maximalIdeal _)
    (hd : (maximalIdeal (MvPowerSeries (Fin n) V)).height = a.height+p.height) :
    ringKrullDim (MvPowerSeries (Fin n) (MvPowerSeries (Fin n) V) ⧸
      (a.map C ⊔ p.map (map (C : V →+* MvPowerSeries (Fin n) V)))) = n := by
  let A := MvPowerSeries (Fin n) V
  let T := MvPowerSeries (Fin n) A
  let B := A ⧸ a
  let L := MvPowerSeries (Fin n) B
  let J := a.map (C : A →+* T) ⊔ p.map (map (C : V →+* A))
  have : IsRegularLocalRing A := mvPowerSeries_regular n
  let qa := Ideal.Quotient.mk a
  have : IsLocalRing B := .of_surjective' qa Ideal.Quotient.mk_surjective
  let z : B := l
  let Z := Ideal.span {z}
  have hz0 : z ≠ 0 := fun h ↦ ha (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [qa] using h : qa (l:A) = 0))
  have hlV : (l:V) ∈ maximalIdeal V := hm ▸ Ideal.mem_span_singleton_self _
  have hlA : (l:A) ∈ maximalIdeal A := fun h ↦ hlV (by
    simpa using h.map (constantCoeff (σ:=Fin n) (R:=V)))
  have : IsLocalHom qa := .of_surjective qa Ideal.Quotient.mk_surjective
  have hzm : z ∈ maximalIdeal B := by simpa [z] using map_nonunit qa _ hlA
  have : Nontrivial (B ⧸ Z) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hzm))
  have : IsLocalRing (B ⧸ Z) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let j := algebraMap V B
  have hj : Function.Injective j := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra H
    have H' := IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime j).isMaximal H)
    have h : (l:V) ∈ RingHom.ker j := H' ▸ hlV
    exact hz0 (by simpa [z,j] using (RingHom.mem_ker.mp h))
  have : Module.IsTorsionFree V B := Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  let φ : A →+* L := map j
  have hflat : φ.Flat := flat_series_coeff_local (R:=V) (S:=B) n
  let cc := constantCoeff (R:=B) (σ:=Fin n)
  let c := constantCoeff (R:=V) (σ:=Fin n)
  let q := Ideal.Quotient.mk Z
  let G := q.comp cc
  have hcc : Function.Surjective cc := fun b ↦ ⟨C b, constantCoeff_C b⟩
  have hG : Function.Surjective G := Ideal.Quotient.mk_surjective.comp hcc
  have hmax : (maximalIdeal A).map φ ≤ RingHom.ker G := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have : IsLocalHom c := .of_surjective _ (fun b ↦ ⟨C b, constantCoeff_C b⟩)
    have H := map_nonunit c x hx
    rw [hm,Ideal.mem_span_singleton] at H
    change q (j (c x)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr (by simpa [z,j] using map_dvd j H)
  have low := @product_dimension_of_flat_hom A L (B ⧸ Z)
    (inferInstanceAs (CommRing A)) (inferInstanceAs (CommRing L)) (inferInstanceAs (CommRing (B ⧸ Z)))
    (inferInstanceAs (IsLocalRing A)) (inferInstanceAs (IsNoetherianRing A)) (inferInstanceAs (IsLocalRing L))
    (inferInstanceAs (IsNoetherianRing L)) (inferInstanceAs (Nontrivial (B ⧸ Z))) φ hflat G hG hmax p ‹p.IsPrime›
  obtain ⟨F,hF,hFk,hFj⟩ := quotient_one_factor V n a
  have hJ : J.map F = p.map φ := by
    rw [show J = _ from rfl, Ideal.map_sup, ← hFk, (Ideal.map_eq_bot_iff_le_ker F).mpr le_rfl, bot_sup_eq, Ideal.map_map,hFj]
  let f : T ⧸ J →+* L ⧸ p.map φ := Ideal.quotientMap _ F (Ideal.map_le_iff_le_comap.mp hJ.le)
  have hf : Function.Surjective f := Ideal.quotientMap_surjective hF
  have low' := ringKrullDim_le_of_surjective (R:=T ⧸ J) (S:=L ⧸ p.map φ) f hf
  obtain ⟨g,hi,hj',hk⟩ := formal_diagonal_map V n
  have hg : Function.Surjective g := fun x ↦ ⟨C x,DFunLike.congr_fun hi x⟩
  have hgJ : (J.map g).radical = maximalIdeal A := by
    rw [show J = _ from rfl,Ideal.map_sup,Ideal.map_map,Ideal.map_map,hi,hj',Ideal.map_id,Ideal.map_id,hr]
  apply le_antisymm ((quotient_dim_le_diagonal g hg J hgJ).trans (by exact_mod_cast hk))
  apply le_trans _ (low.trans low')
  have : IsLocalRing (A ⧸ p) := .of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨da,ea⟩ := finite_local_dimension B
  obtain ⟨dp,ep⟩ := finite_local_dimension (A ⧸ p)
  obtain ⟨dz,ez⟩ := finite_local_dimension (B ⧸ Z)
  obtain ⟨u,eu⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I:=a))
  obtain ⟨v,ev⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I:=p))
  have dimA : ringKrullDim A = 1+n := by
    rw [show ringKrullDim A = _ from dimension_series_regular V n,
      IsPrincipalIdealRing.ringKrullDim_eq_one V (IsDiscreteValuationRing.not_isField V)]
  have ha' := regularLocal_height_add_dim_quotient a
  have hp' := regularLocal_height_add_dim_quotient p
  have he := maximalIdeal_height_eq_ringKrullDim (R:=A)
  rw [hd,← eu,← ev,dimA] at he
  rw [← eu,show ringKrullDim (A ⧸ a) = _ from ea,dimA] at ha'
  rw [← ev,ep,dimA] at hp'
  have hz := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim (x:=z) (IsRegular.of_ne_zero hz0).left hzm
  rw [show ringKrullDim (B ⧸ Ideal.span {z}) = _ from ez,ea] at hz
  have h1 : u+v=1+n := by exact_mod_cast he
  have h2 : u+da=1+n := by exact_mod_cast ha'
  have h3 : v+dp=1+n := by exact_mod_cast hp'
  have h4 : dz+1=da := by exact_mod_cast hz
  rw [ep,ez]
  exact_mod_cast (show n ≤ dp+dz by omega)

/-- The diagonal on the completed product of the two prime quotients. The
cardinality and radical conditions exhibit a system of parameters. -/
def DiagonalParameters (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (n : ℕ) (a p : Ideal (MvPowerSeries (Fin n) V)) : Prop :=
  let A := MvPowerSeries (Fin n) V
  let T := MvPowerSeries (Fin n) A
  let J := a.map (C : A →+* T) ⊔ p.map (map (C : V →+* A))
  let D := T ⧸ J
  ∃ (g : T →+* A) (s : Finset D),
    g.comp C = RingHom.id A ∧ g.comp (map (C : V →+* A)) = RingHom.id A ∧
    ringKrullDim D = n ∧ s.card = n ∧
    Ideal.span (s : Set D) = (RingHom.ker g).map (Ideal.Quotient.mk J) ∧
    IsArtinianRing (D ⧸ Ideal.span (s : Set D)) ∧
    ∃ C : ℕ, 0 < C ∧ ∀ t : ℕ, 0 < t →
      (t^n : ℕ) ≤ Module.length D (D ⧸ (Ideal.span (s : Set D))^(C*t)) ∧
      Module.length D (D ⧸ (Ideal.span (s : Set D))^(C*t)) < ⊤

lemma diagonalParameters_of_complementary (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (l n : ℕ) (hm : maximalIdeal V = Ideal.span {(l:V)})
    (a p : Ideal (MvPowerSeries (Fin n) V)) [a.IsPrime] [p.IsPrime]
    (ha : (l : MvPowerSeries (Fin n) V) ∉ a)
    (hr : (a⊔p).radical = maximalIdeal _)
    (hd : (maximalIdeal (MvPowerSeries (Fin n) V)).height = a.height+p.height) :
    DiagonalParameters V n a p := by
  let A := MvPowerSeries (Fin n) V
  let T := MvPowerSeries (Fin n) A
  let J := a.map (C : A →+* T) ⊔ p.map (map (C : V →+* A))
  let D := T ⧸ J
  let q := Ideal.Quotient.mk J
  have dimD : ringKrullDim D = n := complementary_diagonal_dimension V l n hm a p ha hr hd
  obtain ⟨g,hi,hj,hk⟩ := formal_diagonal_map V n
  have hg : Function.Surjective g := fun x ↦ ⟨C x,DFunLike.congr_fun hi x⟩
  have : IsLocalHom g := .of_surjective g hg
  have hJ : (J.map g).radical = maximalIdeal A := by
    rw [show J = _ from rfl,Ideal.map_sup,Ideal.map_map,Ideal.map_map,hi,hj,Ideal.map_id,Ideal.map_id,hr]
  have hproper : J ≠ ⊤ := by
    rintro h
    rw [h,Ideal.map_top,Ideal.radical_top] at hJ
    exact (maximalIdeal.isMaximal A).ne_top hJ.symm
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hproper
  have : IsLocalRing D := .of_surjective' q Ideal.Quotient.mk_surjective
  let K := (RingHom.ker g).map q
  have hrad : (RingHom.ker g ⊔ J).radical = maximalIdeal T := by
    rw [RingHom.ker_eq_comap_bot,sup_comm,← Ideal.comap_map_of_surjective g hg J,
      ← Ideal.comap_radical,hJ,maximalIdeal_comap]
  have hK : K.radical = maximalIdeal D := by
    have H := congrArg (Ideal.map q) hrad
    rw [Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact le_sup_right),
      Ideal.map_sup,Ideal.map_quotient_self,sup_bot_eq,map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective] at H
    exact H
  have hmin : maximalIdeal D ∈ K.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes,hK,Ideal.minimalPrimes_eq_subsingleton_self]; rfl
  obtain ⟨s,hs,hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank K.fg_of_isNoetherianRing
  have lower := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (hspan.symm ▸ hmin)
  have lower' : n ≤ s.card := by
    have H := maximalIdeal_height_eq_ringKrullDim (R:=D)
    rw [dimD] at H
    exact_mod_cast (H ▸ (show ((maximalIdeal D).height : WithBot ℕ∞) ≤ s.card by exact_mod_cast lower))
  have upper := (Ideal.spanFinrank_map_le_of_fg q (RingHom.ker g).fg_of_isNoetherianRing).trans hk
  have eqK : Ideal.span (s : Set D) = K := hspan
  refine ⟨g,s,hi,hj,dimD,lower'.antisymm' (hs.trans_le upper),hspan,?_,?_⟩
  · change IsArtinianRing (D ⧸ Ideal.span (s : Set D))
    rw [eqK]
    exact quotient_artinian_of_mem_minimalPrimes_of_isLocalRing K hmin
  · exact primary_length_growth (Ideal.span (s : Set D)) (by rw [eqK]; exact hK) n dimD

/-- For a horizontal coefficient quotient, the second factor embeds flatly
into a series ring over that quotient. Translation takes the evaluation map
back to the ordinary constant-coefficient map. -/
lemma horizontal_diagonal_coordinates (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (l n : ℕ) (hm : maximalIdeal V = Ideal.span {(l:V)})
    (a : Ideal (MvPowerSeries (Fin n) V)) [a.IsPrime] (ha : (l : MvPowerSeries (Fin n) V) ∉ a) :
    let A := MvPowerSeries (Fin n) V
    let B := A ⧸ a
    let L := MvPowerSeries (Fin n) B
    let φ := map (σ:=Fin n) (algebraMap V B)
    φ.Flat ∧ ∃ e : L ≃+* L, e.toRingHom.comp C = C ∧
      (constantCoeff.comp e.toRingHom).comp φ = Ideal.Quotient.mk a := by
  let A := MvPowerSeries (Fin n) V
  let T := MvPowerSeries (Fin n) A
  let B := A ⧸ a
  let L := MvPowerSeries (Fin n) B
  let q := Ideal.Quotient.mk a
  let j := algebraMap V B
  let φ : A →+* L := map j
  have : IsLocalRing B := .of_surjective' q Ideal.Quotient.mk_surjective
  have hj : Function.Injective j := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hn
    have H := IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime j).isMaximal hn)
    have h : (l:V) ∈ RingHom.ker j := H ▸ hm ▸ Ideal.mem_span_singleton_self _
    apply ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [j] using RingHom.mem_ker.mp h
  have : Module.IsTorsionFree V B := Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  refine ⟨flat_series_coeff_local (R:=V) (S:=B) n,?_⟩
  let F : T →+* L := map q
  have hF : Function.Surjective F := fun z ↦ ⟨seriesFrom fun d ↦ Function.surjInv Ideal.Quotient.mk_surjective (z d),
    MvPowerSeries.ext fun d ↦ Function.surjInv_eq Ideal.Quotient.mk_surjective _⟩
  obtain ⟨E,hC,hdiag⟩ := formal_diagonal_coordinates V n
  let K := RingHom.ker F
  have hK : K = K.map E.toRingHom := by
    change RingHom.ker (map q) = (RingHom.ker (map q)).map E.toRingHom
    rw [ker_map_quotient_powerSeries,Ideal.map_map,hC]
  let e₀ := RingHom.quotientKerEquivOfSurjective hF
  let e := (e₀.symm.trans (Ideal.quotientEquiv K K E hK)).trans e₀
  have he (z : T) : e (F z) = F (E z) := by
    change e₀ ((Ideal.quotientEquiv K K E hK) (e₀.symm (e₀ (Ideal.Quotient.mk K z)))) = _
    rw [e₀.symm_apply_apply]
    rfl
  refine ⟨e,RingHom.ext (fun z ↦ ?_),RingHom.ext (fun z ↦ ?_)⟩
  · obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective (I:=a) z
    change e (C (q r)) = C (q r)
    rw [← map_C q r,show map q (C r) = F (C r) from rfl,he,show E (C r) = C r from DFunLike.congr_fun hC r]
  · let i : A →+* T := map (C : V →+* A)
    have hfi : F.comp i = φ := (map_comp ..).symm
    change constantCoeff (e (φ z)) = q z
    rw [← DFunLike.congr_fun hfi z, RingHom.comp_apply,he]
    change q (constantCoeff (E (i z))) = q z
    exact congrArg q (DFunLike.congr_fun hdiag z)

/-- A flat presentation of the completed product and a translated diagonal in
the same ring. The parameter ideal is the image of the kernel of evaluation. -/
def FlatDiagonalModel (V : Type) [CommRing V] (n : ℕ)
    (a p : Ideal (MvPowerSeries (Fin n) V)) : Prop :=
  let A := MvPowerSeries (Fin n) V
  let B := A ⧸ a
  let L := MvPowerSeries (Fin n) B
  let φ := map (σ:=Fin n) (algebraMap V B)
  let J := p.map φ
  let D := L ⧸ J
  φ.Flat ∧ ∃ (_ : IsLocalRing L) (_ : Nontrivial D) (_ : IsLocalRing D) (e : L ≃+* L) (s : Finset L),
    e.toRingHom.comp C = C ∧ (constantCoeff.comp e.toRingHom).comp φ = Ideal.Quotient.mk a ∧
    Ideal.span (s : Set L) = RingHom.ker (constantCoeff.comp e.toRingHom) ∧ s.card = n ∧
    ringKrullDim D = n ∧ (Ideal.span (s : Set L) ⊔ J).radical = maximalIdeal L ∧
      ((Ideal.span (s : Set L)).map (Ideal.Quotient.mk J)).radical = maximalIdeal D

private lemma radical_quotient_image_of_sup {L : Type} [CommRing L] [IsLocalRing L]
    (K J : Ideal L) [IsLocalRing (L ⧸ J)] (h : (K ⊔ J).radical = maximalIdeal L) :
    (K.map (Ideal.Quotient.mk J)).radical = maximalIdeal (L ⧸ J) := by
  let j := Ideal.Quotient.mk J
  have H := congrArg (Ideal.map j) h
  rw [Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact le_sup_right),
    Ideal.map_sup,Ideal.map_quotient_self,sup_bot_eq] at H
  exact H.trans (map_maximalIdeal_of_surjective j (Ideal.Quotient.mk_surjective (I:=J)))

private lemma nat_le_of_height_le_cast {h : ℕ∞} {n k : ℕ} (e : (h : WithBot ℕ∞) = n)
    (hle : h ≤ k) : n ≤ k := by
  have H : (h : WithBot ℕ∞) ≤ (k : ℕ) := by exact_mod_cast hle
  rw [e] at H
  exact_mod_cast H

set_option maxHeartbeats 600000 in
lemma flatDiagonalModel_of_complementary (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (l n : ℕ) (hm : maximalIdeal V = Ideal.span {(l:V)})
    (a p : Ideal (MvPowerSeries (Fin n) V)) [a.IsPrime] [p.IsPrime]
    (ha : (l : MvPowerSeries (Fin n) V) ∉ a) (hr : (a⊔p).radical = maximalIdeal _)
    (hd : (maximalIdeal (MvPowerSeries (Fin n) V)).height = a.height+p.height) :
    FlatDiagonalModel V n a p := by
  classical
  let A := MvPowerSeries (Fin n) V
  let T := MvPowerSeries (Fin n) A
  let B := A ⧸ a
  let L := MvPowerSeries (Fin n) B
  let q := Ideal.Quotient.mk a
  let φ := map (σ:=Fin n) (algebraMap V B)
  let U := a.map (C : A →+* T) ⊔ p.map (map (C : V →+* A))
  let J := p.map φ
  let D := L ⧸ J
  have : IsLocalRing B := .of_surjective' q Ideal.Quotient.mk_surjective
  obtain ⟨hf,e,hC,he⟩ := horizontal_diagonal_coordinates V l n hm a ha
  let c := constantCoeff (R:=B) (σ:=Fin n)
  let g := c.comp e.toRingHom
  let K := RingHom.ker g
  have hg : Function.Surjective g := (show Function.Surjective c from fun b ↦ ⟨C b,constantCoeff_C b⟩).comp e.surjective
  have : IsLocalHom g := .of_surjective g hg
  have hrad : (J.map g).radical = maximalIdeal B := by
    have H := congrArg (Ideal.map q) hr
    rw [Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact le_sup_left),
      Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective] at H
    change ((p.map φ).map g).radical = _
    rwa [Ideal.map_map,show g.comp φ = q from he]
  have hJ : J ≠ ⊤ := by
    rintro h
    rw [h,Ideal.map_top,Ideal.radical_top] at hrad
    exact (maximalIdeal.isMaximal B).ne_top hrad.symm
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hJ
  let j := Ideal.Quotient.mk J
  have : IsLocalRing D := .of_surjective' j Ideal.Quotient.mk_surjective
  have hKJ : (K⊔J).radical = maximalIdeal L := by
    rw [show K = _ from RingHom.ker_eq_comap_bot g,sup_comm,← Ideal.comap_map_of_surjective g hg,
      ← Ideal.comap_radical,hrad,maximalIdeal_comap]
  have hK : (K.map j).radical = maximalIdeal D :=
    radical_quotient_image_of_sup (L:=L) K J hKJ
  obtain ⟨F,hF,hFk,hFj⟩ := quotient_one_factor V n a
  have hU : U.map F = J := by
    rw [show U = _ from rfl,Ideal.map_sup,← hFk,(Ideal.map_eq_bot_iff_le_ker F).mpr le_rfl,bot_sup_eq,Ideal.map_map,hFj]
  let f : T ⧸ U →+* D := Ideal.quotientMap J F (Ideal.map_le_iff_le_comap.mp hU.le)
  have heq : J.comap F = U := by
    rw [← hU,Ideal.comap_map_of_surjective F hF,← RingHom.ker_eq_comap_bot,hFk,sup_eq_left.mpr le_sup_left]
  let iso := RingEquiv.ofBijective f ⟨Ideal.quotientMap_injective' heq.le,Ideal.quotientMap_surjective hF⟩
  have hD : ringKrullDim D = n := (ringKrullDim_eq_of_ringEquiv iso).symm.trans
    (complementary_diagonal_dimension V l n hm a p ha hr hd)
  have hk : K.spanFinrank ≤ n := by
    have eq : K.map e = RingHom.ker c := by
      change ((RingHom.ker c).comap e.toRingHom).map e.toRingHom = RingHom.ker c
      exact Ideal.map_comap_of_surjective e.toRingHom e.surjective (RingHom.ker c)
    have H := Ideal.spanFinrank_map_eq_of_ringEquiv e K
    rw [eq] at H
    exact H ▸ spanFinrank_ker_constantCoeff n
  obtain ⟨s,hs,hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank K.fg_of_isNoetherianRing
  have hmin : maximalIdeal D ∈ (Ideal.span (s.image j : Set D)).minimalPrimes := by
    rw [Finset.coe_image,← Ideal.map_span,show Ideal.span (s : Set L) = K from hspan,← Ideal.radical_minimalPrimes,
      hK,Ideal.minimalPrimes_eq_subsingleton_self]; rfl
  have hlow := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (R:=D) (p:=maximalIdeal D) (s:=s.image j) hmin
  have hmD := maximalIdeal_height_eq_ringKrullDim (R:=D)
  rw [hD] at hmD
  have hlow' : n ≤ (s.image j).card := nat_le_of_height_le_cast hmD hlow
  refine ⟨hf,inferInstance,inferInstance,inferInstance,e,s,hC,he,hspan,(hs.trans_le hk).antisymm (hlow'.trans Finset.card_image_le),hD,?_,?_⟩
  · rw [show Ideal.span (s : Set L) = K from hspan]
    exact hKJ
  rw [show Ideal.span (s : Set L) = K from hspan]
  exact hK

end ComplementaryDiagonal
section ResolutionPositivity
open CategoryTheory IsLocalRing
open scoped Pointwise

/-- Composition length in one positive degree of a reduced exact resolution. -/
noncomputable def truncationHomologyLength {U M N : Type} [AddCommGroup U] [Module R U]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : U →ₗ[R] M) (g : M →ₗ[R] N) (h : Function.Exact f g) (I : Ideal R) : ℕ∞ :=
  let f' := (f.reduceModIdeal I).restrictScalars R
  let g' := (g.reduceModIdeal I).restrictScalars R
  Module.length R (ShortComplex.moduleCatMk f' g' (reduced_homology_length f g h I).choose).homology

/-- At some diagonal thickening, the quotient length exceeds all the positive
homology lengths in any fixed finite portion of a projective resolution. -/
lemma isolated_resolution_positive [IsLocalRing R] [IsNoetherianRing R]
    (J : Ideal R) [IsLocalRing (R ⧸ J)] (s : Finset R) (r : ℕ) (hs : s.card = r+1)
    (hd : ringKrullDim (R ⧸ J) = (r+1 : ℕ))
    (hr : (Ideal.span (s : Set R) ⊔ J).radical = maximalIdeal R)
    (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    [∀ i, Module.Projective R (F i)] [∀ i, Module.Finite R (F i)]
    (d : ∀ i, F (i+1) →ₗ[R] F i) (a : F 0 →ₗ[R] (R ⧸ J))
    (he : Function.Exact (d 0) a) (hex : ∀ i, Function.Exact (d (i+1)) (d i)) (m : ℕ) :
    let I := Ideal.span (s : Set R)
    ∃ t : ℕ, (∑ i : Fin m, truncationHomologyLength (d (i.val+1)) (d i.val) (hex i.val) (I^t)) <
      Module.length (R ⧸ J) ((R ⧸ J) ⧸ (I.map (Ideal.Quotient.mk J))^t) := by
  intro I
  have hr' := radical_quotient_image_of_sup I J hr
  obtain ⟨t,ht⟩ := diagonal_growth_exceeds_defects _ hr' s r hs hd m (fun i ↦ F i.val)
    (fun i ↦ LinearMap.range (d i.val)) (fun i k ↦ resolution_defect_finite F d a he hex I J hr
      J.annihilator_quotient.ge i.val k)
  refine ⟨t,lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ ↦ ?_) ht⟩
  exact (reduced_homology_length (d (i.val+1)) (d i.val) (hex i.val) (I^t)).choose_spec

end ResolutionPositivity

section FlatResolution
open IsLocalRing
open scoped TensorProduct

/-- Flat extension of a resolution of A/P computes the positive homology in
the length comparison. The first term computes L/P L by right exactness. -/
lemma flat_resolution_diagonal_positive [IsLocalRing S] [IsNoetherianRing S] [Algebra R S] [Module.Flat R S]
    (p : Ideal R) [IsLocalRing (S ⧸ p.map (algebraMap R S))] (s : Finset S) (r : ℕ) (hs : s.card = r+1)
    (hd : ringKrullDim (S ⧸ p.map (algebraMap R S)) = (r+1 : ℕ))
    (hr : (Ideal.span (s : Set S) ⊔ p.map (algebraMap R S)).radical = maximalIdeal S)
    (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    [∀ i, Module.Free R (F i)] [∀ i, Module.Finite R (F i)]
    (d : ∀ i, F (i+1) →ₗ[R] F i) (a : F 0 →ₗ[R] (R ⧸ p))
    (he : Function.Exact (d 0) a) (hex : ∀ i, Function.Exact (d (i+1)) (d i)) (m : ℕ) :
    let I := Ideal.span (s : Set S)
    let J := p.map (algebraMap R S)
    let D (i : ℕ) := (d i).baseChange S
    ∃ (H : ∀ i, Function.Exact (D (i+1)) (D i)) (t : ℕ),
      (∑ i : Fin m, truncationHomologyLength (D (i.val+1)) (D i.val) (H i.val) (I^t)) <
        Module.length (S ⧸ J) ((S ⧸ J) ⧸ (I.map (Ideal.Quotient.mk J))^t) := by
  intro I J D
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S p).symm.toLinearEquiv
  let aug := e.toLinearMap.comp (a.baseChange S)
  have he' : Function.Exact (D 0) aug := by
    intro z
    change e ((a.baseChange S) z) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    exact Module.Flat.lTensor_exact S he z
  have H (i : ℕ) : Function.Exact (D (i+1)) (D i) := Module.Flat.lTensor_exact S (hex i)
  exact ⟨H,isolated_resolution_positive J s r hs hd hr (fun i ↦ S ⊗[R] F i) D aug he' H m⟩

end FlatResolution

section ReducedAugmentation
open scoped Pointwise

/-- The cokernel in degree zero of a resolution of R/J reduced modulo P
is the quotient by the image of P. The map is on the reduced free term. -/
lemma reduced_quotient_augmentation {U M : Type} [AddCommGroup U] [Module R U]
    [AddCommGroup M] [Module R M] (J P : Ideal R) (f : U →ₗ[R] M) (g : M →ₗ[R] (R ⧸ J))
    (hg : Function.Surjective g) (he : Function.Exact f g) :
    let Q := P.map (Ideal.Quotient.mk J)
    ∃ γ : (M ⧸ (P • (⊤ : Submodule R M))) →ₗ[R] ((R ⧸ J) ⧸ Q),
      Function.Surjective γ ∧ Function.Exact ((f.reduceModIdeal P).restrictScalars R) γ := by
  intro Q
  let Z := R ⧸ J
  let PM := P • (⊤ : Submodule R M)
  let q := ((Ideal.Quotient.mkₐ Z Q).toLinearMap).restrictScalars R
  let G := q.comp g
  have hmap : PM.map g = Q.restrictScalars R := by
    rw [show PM = _ from rfl,Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr hg,
      Ideal.smul_top_eq_map]
    rfl
  have hk : PM ≤ LinearMap.ker G := by
    intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change g z ∈ Q.restrictScalars R
    rw [← hmap]
    exact Submodule.mem_map_of_mem hz
  let γ := PM.liftQ G hk
  refine ⟨γ,?_,?_⟩
  · intro z
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (I:=Q) z
    obtain ⟨v,rfl⟩ := hg y
    exact ⟨PM.mkQ v,hy⟩
  · intro z
    obtain ⟨v,rfl⟩ := PM.mkQ_surjective z
    constructor
    · intro hv
      have hy : g v ∈ PM.map g := by
        rw [hmap]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hv
      obtain ⟨w,hw,eq⟩ := hy
      obtain ⟨u,hu⟩ := (he (v-w)).mp (by rw [map_sub,eq,sub_self])
      refine ⟨(P • (⊤ : Submodule R U)).mkQ u,?_⟩
      change PM.mkQ (f u) = PM.mkQ v
      rw [hu,map_sub,show PM.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw,sub_zero]
    · rintro ⟨u,hu⟩
      obtain ⟨w,rfl⟩ := (P • (⊤ : Submodule R U)).mkQ_surjective u
      rw [← hu]
      change q (g (f w)) = 0
      rw [he.apply_apply_eq_zero,map_zero]

end ReducedAugmentation

section
open CategoryTheory HomologicalComplex IsLocalRing
open scoped Pointwise

/-- Reduction modulo an ideal, retaining the original scalar ring. -/
noncomputable def diagonalReduction (I : Ideal R) : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (M ⧸ (I • (⊤ : Submodule R M)))
  map f := ModuleCat.ofHom ((f.hom.reduceModIdeal I).restrictScalars R)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (I • (⊤ : Submodule R M)).mkQ_surjective z
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (I • (⊤ : Submodule R _)).mkQ_surjective z
    rfl

instance (I : Ideal R) : (diagonalReduction I).Additive where
  map_add {M N} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (I • (⊤ : Submodule R M)).mkQ_surjective z
    exact map_add (I • (⊤ : Submodule R N)).mkQ (f.hom v) (g.hom v)

/-- Projection from order t+1 to order t in the diagonal filtration. -/
noncomputable def diagonalProjection (I : Ideal R) (t : ℕ) :
    diagonalReduction (I^(t+1)) ⟶ diagonalReduction (I^t) where
  app M := ModuleCat.ofHom (Submodule.factor
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ t)) :
      I^(t+1) • (⊤ : Submodule R M) ≤ I^t • ⊤))
  naturality {M N} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (I^(t+1) • (⊤ : Submodule R M)).mkQ_surjective z
    rfl

lemma diagonalProjection_surjective (I : Ideal R) (t : ℕ) (M : ModuleCat.{0} R) :
    Function.Surjective ((diagonalProjection I t).app M).hom := by
  intro z
  obtain ⟨v,rfl⟩ := (I^t • (⊤ : Submodule R M)).mkQ_surjective z
  exact ⟨(I^(t+1) • (⊤ : Submodule R M)).mkQ v,rfl⟩

/-- The order-t graded part, functorially on modules. -/
noncomputable def diagonalGraded (I : Ideal R) (t : ℕ) : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (LinearMap.ker ((diagonalProjection I t).app M).hom)
  map {M N} f := ModuleCat.ofHom ((((diagonalReduction (I^(t+1))).map f).hom.comp
    (LinearMap.ker ((diagonalProjection I t).app M).hom).subtype).codRestrict _ (by
      rintro ⟨z,hz⟩
      change ((diagonalProjection I t).app N).hom _ = 0
      have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((diagonalProjection I t).naturality f)) z
      exact h.trans (by change ((diagonalReduction (I^t)).map f).hom (((diagonalProjection I t).app M).hom z) = 0; rw [show ((diagonalProjection I t).app M).hom z = 0 from hz,map_zero])))
  map_id M := by ext z; exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((diagonalReduction (I^(t+1))).map_id M)) z.val
  map_comp f g := by ext z; exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((diagonalReduction (I^(t+1))).map_comp f g)) z.val

instance (I : Ideal R) (t : ℕ) : (diagonalGraded I t).Additive where
  map_add {M N} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (show (diagonalReduction (I^(t+1))).map (f+g) = _ from Functor.map_add _)) z.val

/-- Elements of the diagonal ideal act trivially on every associated graded term. -/
lemma diagonalGraded_smul_eq_zero (I : Ideal R) (t : ℕ) (x : R) (hx : x ∈ I)
    (M : ModuleCat.{0} R) (z : (diagonalGraded I t).obj M) : x • z = 0 := by
  rcases z with ⟨z,hz⟩
  obtain ⟨v,rfl⟩ := (I^(t+1) • (⊤ : Submodule R M)).mkQ_surjective z
  have hv : v ∈ I^t • (⊤ : Submodule R M) := (Submodule.Quotient.mk_eq_zero _).mp hz
  apply Subtype.ext
  change x • (I^(t+1) • (⊤ : Submodule R M)).mkQ v = 0
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [pow_succ',mul_smul]
  exact Submodule.smul_mem_smul hx hv

noncomputable def diagonalGradedι (I : Ideal R) (t : ℕ) :
    diagonalGraded I t ⟶ diagonalReduction (I^(t+1)) where
  app M := ModuleCat.ofHom (LinearMap.ker ((diagonalProjection I t).app M).hom).subtype
  naturality _ _ _ := rfl

noncomputable def diagonalFiltrationSequence (I : Ideal R) (t : ℕ)
    (C : ChainComplex (ModuleCat.{0} R) ℤ) : ShortComplex (ChainComplex (ModuleCat.{0} R) ℤ) :=
  ShortComplex.mk (((diagonalGradedι I t).mapHomologicalComplex _).app C)
    (((diagonalProjection I t).mapHomologicalComplex _).app C) (by
      ext i z
      exact z.property)

lemma diagonalFiltrationSequence_shortExact (I : Ideal R) (t : ℕ)
    (C : ChainComplex (ModuleCat.{0} R) ℤ) :
    (diagonalFiltrationSequence I t C).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  apply ShortComplex.ShortExact.mk'
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    exact fun z hz ↦ ⟨⟨z,hz⟩,rfl⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    exact Subtype.val_injective
  · apply (ModuleCat.epi_iff_surjective _).mpr
    exact diagonalProjection_surjective I t (C.X i)

lemma finiteLength_middle_of_exact {U M N : ModuleCat.{0} R}
    (f : U ⟶ M) (g : M ⟶ N) (he : Function.Exact f.hom g.hom)
    (hu : IsFiniteLength R U) (hn : IsFiniteLength R N) : IsFiniteLength R M := by
  have hk : IsFiniteLength R (LinearMap.ker g.hom) := by
    rw [LinearMap.exact_iff.mp he]
    exact hu.of_surjective (f:=f.hom.rangeRestrict) (by rintro ⟨_,z,rfl⟩; exact ⟨z,rfl⟩)
  have hq := g.hom.quotKerEquivRange.symm.isFiniteLength
    (hn.of_injective (Submodule.subtype_injective (LinearMap.range g.hom)))
  obtain ⟨_,_⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hk
  obtain ⟨_,_⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hq
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨(isNoetherian_iff_submodule_quotient _).mpr ⟨‹_›,‹_›⟩,
     (isArtinian_iff_submodule_quotient _).mpr ⟨‹_›,‹_›⟩⟩

lemma graded_homology_finite_of_reductions (I : Ideal R) (t : ℕ)
    (C : ChainComplex (ModuleCat.{0} R) ℤ) (i : ℤ)
    (hp : IsFiniteLength R (((diagonalReduction (I^t)).mapHomologicalComplex _).obj C |>.homology (i+1)))
    (hs : IsFiniteLength R (((diagonalReduction (I^(t+1))).mapHomologicalComplex _).obj C |>.homology i)) :
    IsFiniteLength R (((diagonalGraded I t).mapHomologicalComplex _).obj C |>.homology i) := by
  let S := diagonalFiltrationSequence I t C
  have h := diagonalFiltrationSequence_shortExact I t C
  exact finiteLength_middle_of_exact (h.δ (i+1) i rfl) (homologyMap S.f i)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₁ (i+1) i rfl)) hp hs

end
section DiagonalEuler
open CategoryTheory HomologicalComplex Limits
open scoped Pointwise

noncomputable abbrev diagonalEuler (C : ChainComplex (ModuleCat.{0} R) ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (-1:ℤ)^k * intLength R (C.homology (0+(k:ℤ)))

lemma diagonalReduction_euler (I : Ideal R) (C : ChainComplex (ModuleCat.{0} R) ℤ) (n : ℕ)
    (hlo : IsZero (C.X (-1))) (hhi : IsZero (C.X (n:ℤ)))
    (hf : ∀ t i, IsFiniteLength R (((diagonalReduction (I^t)).mapHomologicalComplex _).obj C |>.homology i))
    (hgr : ∀ t, diagonalEuler (((diagonalGraded I t).mapHomologicalComplex _).obj C) n = 0)
    (t : ℕ) : diagonalEuler (((diagonalReduction (I^t)).mapHomologicalComplex _).obj C) n = 0 := by
  induction t with
  | zero =>
    apply Finset.sum_eq_zero
    intro k _
    have hz : IsZero (((diagonalReduction (I^0)).obj (C.X (0+(k:ℤ))))) := by
      apply ModuleCat.isZero_iff_subsingleton.mpr
      change Subsingleton (_ ⧸ (I^0 • (⊤ : Submodule R _)))
      simp
    have := ModuleCat.isZero_iff_subsingleton.mp ((((diagonalReduction (I^0)).mapHomologicalComplex _).obj C).sc (0+(k:ℤ)) |>.isZero_homology_of_isZero_X₂ hz)
    change Subsingleton ↑((((diagonalReduction (I^0)).mapHomologicalComplex _).obj C).homology (0+(k:ℤ))) at this
    simp [intLength, -zero_add]
  | succ t ih =>
    let S := diagonalFiltrationSequence I t C
    have h := diagonalFiltrationSequence_shortExact I t C
    have hlo' : IsZero (S.X₁.homology (-1)) :=
      (S.X₁.sc _).isZero_homology_of_isZero_X₂ ((diagonalGraded I t).map_isZero hlo)
    have hhi' : IsZero (S.X₃.homology (0+n)) :=
      (S.X₃.sc _).isZero_homology_of_isZero_X₂ ((diagonalReduction (I^t)).map_isZero (by simpa using hhi))
    have add := homology_length_euler_add S h 0 n
      (fun i ↦ ⟨graded_homology_finite_of_reductions I t C i (hf t _) (hf (t+1) _),hf _ _,hf _ _⟩)
      (hlo'.eq_of_tgt _ _) (hhi'.eq_of_src _ _)
    simp only [mul_sub,Finset.sum_sub_distrib] at add
    change diagonalEuler S.X₂ n - diagonalEuler S.X₁ n - diagonalEuler S.X₃ n = 0 at add
    change diagonalEuler S.X₃ n = 0 at ih
    have hg : diagonalEuler S.X₁ n = 0 := hgr t
    change diagonalEuler S.X₂ n = 0
    omega
end DiagonalEuler
section PaddedComplex
open CategoryTheory HomologicalComplex Limits
variable (P : ℕ → ModuleCat.{0} R) (d : ∀ n, P (n+1) ⟶ P n)

def paddedTerm : ℤ → ModuleCat.{0} R
  | .ofNat n => P n
  | .negSucc _ => ModuleCat.of R PUnit

def paddedArrow : ∀ i : ℤ, paddedTerm P (i+1) ⟶ paddedTerm P i
  | .ofNat n => d n
  | .negSucc _ => 0

def paddedChain (sq : ∀ n, d (n+1) ≫ d n = 0) : ChainComplex (ModuleCat.{0} R) ℤ :=
  ChainComplex.of _ (paddedArrow P d) (by
    rintro (n|n)
    · exact sq n
    · change _ ≫ (0 : _ ⟶ paddedTerm P (.negSucc n)) = 0
      simp)

variable {P d} (sq : ∀ n, d (n+1) ≫ d n = 0)
variable (G : ModuleCat.{0} R ⥤ ModuleCat.{0} S) [G.Additive]

lemma paddedChain_length_succ (n : ℕ) :
    let K := (G.mapHomologicalComplex _).obj (paddedChain P d sq)
    let T := ShortComplex.mk (G.map (d (n+1))) (G.map (d n)) (by rw [← G.map_comp,sq,G.map_zero])
    Module.length S (K.homology ((n+1:ℕ):ℤ)) = Module.length S T.homology := by
  intro K T
  have e := K.homologyIsoSc' ((n+2:ℕ):ℤ) ((n+1:ℕ):ℤ) (n:ℤ)
    ((ComplexShape.down ℤ).prev_eq' rfl) ((ComplexShape.down ℤ).next_eq' rfl)
  refine e.toLinearEquiv.length_eq.trans ?_
  have hd (j : ℕ) : K.d ((j+1:ℕ):ℤ) (j:ℤ) = G.map (d j) := by
    change G.map (ChainComplex.of.d _ _ ((j:ℤ)+1) j) = _
    rw [ChainComplex.of_d]
    rfl
  let iso : K.sc' ((n+2:ℕ):ℤ) ((n+1:ℕ):ℤ) (n:ℤ) ≅ T :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (ModuleCat.hom_ext <| LinearMap.ext fun z ↦ DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hd (n+1)).symm) z)
      (ModuleCat.hom_ext <| LinearMap.ext fun z ↦ DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hd n).symm) z)
  exact (ShortComplex.homologyMapIso iso).toLinearEquiv.length_eq

lemma paddedChain_length_zero {N : ModuleCat.{0} S} (γ : G.obj (P 0) ⟶ N)
    (hs : Function.Surjective γ.hom) (he : Function.Exact (G.map (d 0)).hom γ.hom) :
    let K := (G.mapHomologicalComplex _).obj (paddedChain P d sq)
    Module.length S (K.homology 0) = Module.length S N := by
  intro K
  let T := K.sc' 1 0 (-1)
  have e := K.homologyIsoSc' 1 0 (-1) ((ComplexShape.down ℤ).prev_eq' rfl) ((ComplexShape.down ℤ).next_eq' (by decide))
  have hf : T.f = G.map (d 0) := by change G.map (ChainComplex.of.d _ _ (0+1) 0) = _; rw [ChainComplex.of_d]
  have hz : T.g = 0 := (G.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton PUnit))).eq_of_tgt _ _
  have he' : Function.Exact T.f.hom γ.hom := by rw [hf]; exact he
  let h := ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork T hz _
    (ModuleCat.isColimitCokernelCofork T.f γ he' hs)
  exact e.toLinearEquiv.length_eq.trans h.homologyIso.toLinearEquiv.length_eq
end PaddedComplex
section DiagonalBaseChange
open CategoryTheory
open scoped TensorProduct Pointwise
variable [Algebra R S]

noncomputable def diagonalBaseChange : ModuleCat.{0} R ⥤ ModuleCat.{0} S where
  obj M := ModuleCat.of S (S ⊗[R] M)
  map f := ModuleCat.ofHom (f.hom.baseChange S)
  map_id _ := ModuleCat.hom_ext <| LinearMap.baseChange_id ..
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.baseChange_comp ..

instance : (diagonalBaseChange (R:=R) (S:=S)).Additive where
  map_add {_ _} _ _ := ModuleCat.hom_ext <| LinearMap.baseChange_add ..

lemma diagonalGraded_scalar (I : Ideal S) (t : ℕ) (x : R) (hx : algebraMap R S x ∈ I)
    (M : ModuleCat.{0} R) :
    (diagonalBaseChange ⋙ diagonalGraded I t).map (ModuleCat.ofHom (x • (LinearMap.id : M →ₗ[R] M))) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  let V := S ⊗[R] M
  obtain ⟨v,hv⟩ := (I^(t+1) • (⊤ : Submodule S V)).mkQ_surjective z.val
  have eq : ((x • (LinearMap.id : M →ₗ[R] M)).baseChange S) v = (algebraMap R S x) • v := by
    rw [LinearMap.baseChange_smul,LinearMap.baseChange_id]
    simp [algebraMap_smul]
  have zero := congrArg Subtype.val (diagonalGraded_smul_eq_zero I t _ hx ((diagonalBaseChange (R:=R) (S:=S)).obj M) z)
  change (((x • (LinearMap.id : M →ₗ[R] M)).baseChange S).reduceModIdeal (I^(t+1))) z.val = 0
  rw [← hv]
  change (I^(t+1) • (⊤ : Submodule S V)).mkQ _ = 0
  rw [eq,map_smul,hv]
  exact zero
end DiagonalBaseChange
section ShiftRow
open CategoryTheory HomologicalComplex Limits Preadditive

/-- Move a chain complex one place to the left and negate its differential. -/
def previousRow (C : ChainComplex (ModuleCat.{0} R) ℤ) : ChainComplex (ModuleCat.{0} R) ℤ where
  X i := C.X (i+1)
  d i j := -C.d (i+1) (j+1)
  shape i j h := by rw [C.shape _ _ (by change j+1+1 ≠ i+1; change j+1 ≠ i at h; omega),neg_zero]
  d_comp_d' i j k _ _ := by simp

lemma previousRow_length (C : ChainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    Module.length R ((previousRow C).homology i) = Module.length R (C.homology (i+1)) := by
  let j := i+1
  let k := i-1
  have hi : (ComplexShape.down ℤ).Rel j i := rfl
  have hk : (ComplexShape.down ℤ).Rel i k := by change k+1=i; dsimp [k]; omega
  have hi' : (ComplexShape.down ℤ).Rel (j+1) (i+1) := rfl
  have hk' : (ComplexShape.down ℤ).Rel (i+1) (k+1) := by change k+1+1=i+1; dsimp [k]; omega
  let A := (previousRow C).sc' j i k
  let B := C.sc' (j+1) (i+1) (k+1)
  let negId : C.X (i+1) ≅ C.X (i+1) := ⟨-𝟙 _, -𝟙 _,by simp,by simp⟩
  let e : A ≅ B := ShortComplex.isoMk (Iso.refl _) negId (Iso.refl _)
    (by change 𝟙 _ ≫ C.d _ _ = (-C.d _ _) ≫ (-𝟙 _); simp)
    (by change (-𝟙 _) ≫ C.d _ _ = (-C.d _ _) ≫ 𝟙 _; simp)
  exact (((previousRow C).homologyIsoSc' j i k ((ComplexShape.down ℤ).prev_eq' hi)
    ((ComplexShape.down ℤ).next_eq' hk)) ≪≫ ShortComplex.homologyMapIso e ≪≫
    (C.homologyIsoSc' (j+1) (i+1) (k+1) ((ComplexShape.down ℤ).prev_eq' hi')
      ((ComplexShape.down ℤ).next_eq' hk')).symm).toLinearEquiv.length_eq

/-- Finiteness of the middle homology implies finiteness of both repeated rows
using the connecting maps and the zero terms in nonpositive degrees. -/
lemma shiftedSequence_euler (S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℤ))
    (h : S.ShortExact) (n : ℕ)
    (hmid : ∀ i, IsFiniteLength R (S.X₂.homology i))
    (hs : ∀ i, Module.length R (S.X₃.homology i) = Module.length R (S.X₁.homology (i+1)))
    (hlo : ∀ i : ℤ, i ≤ 0 → IsZero (S.X₁.X i))
    (hhi : ∀ i : ℤ, (n:ℤ) ≤ i → IsZero (S.X₁.X i)) :
    diagonalEuler S.X₂ n = 0 := by
  have zeroBelow (i : ℤ) (hi : i ≤ 0) : IsZero (S.X₁.homology i) :=
    (S.X₁.sc i).isZero_homology_of_isZero_X₂ (hlo _ hi)
  have zeroAbove (i : ℤ) (hi : (n:ℤ) ≤ i) : IsZero (S.X₁.homology i) :=
    (S.X₁.sc i).isZero_homology_of_isZero_X₂ (hhi _ hi)
  have fin (k : ℕ) : ∀ i : ℤ, i ≤ k → IsFiniteLength R (S.X₁.homology i) := by
    induction k with
    | zero =>
      intro i hi
      have := ModuleCat.isZero_iff_subsingleton.mp (zeroBelow _ (by simpa using hi))
      exact .of_subsingleton
    | succ k ih =>
      intro i hi
      by_cases hl : i ≤ k
      · exact ih i hl
      have eq : i = (k:ℤ)+1 := by omega
      subst i
      rw [← Module.length_ne_top_iff,← hs,Module.length_ne_top_iff]
      apply finiteLength_middle_of_exact (homologyMap S.g (k:ℤ)) (h.δ (k:ℤ) ((k:ℤ)-1) (by change _-1+1=_; omega))
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₃ _ _ _)) (hmid _)
      exact ih _ (by omega)
  have hf (i : ℤ) := fin i.toNat i (by omega)
  have hr (i : ℤ) : IsFiniteLength R (S.X₃.homology i) := by
    rw [← Module.length_ne_top_iff,hs,Module.length_ne_top_iff]; exact hf _
  have top : IsZero (S.X₃.homology (0+n)) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    rw [← Module.length_eq_zero_iff (R:=R),hs]
    exact Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp (zeroAbove _ (by omega)))
  apply homology_length_euler_cancel_shift S h 0 n (fun i ↦ ⟨hf i,hmid i,hr i⟩)
    (fun i ↦ congrArg (fun v : ℕ∞ ↦ (v.toNat : ℤ)) (hs i))
  · have := ModuleCat.isZero_iff_subsingleton.mp (zeroBelow 0 le_rfl); simp [intLength]
  · have := ModuleCat.isZero_iff_subsingleton.mp (zeroAbove (0+n) (by omega)); simp [intLength,-zero_add]
  · exact (zeroBelow _ (by norm_num)).eq_of_tgt _ _
  · exact top.eq_of_src _ _
end ShiftRow
section BlockRows
open CategoryTheory HomologicalComplex Limits Preadditive
variable (G : ModuleCat.{0} R ⥤ ModuleCat.{0} S) [G.Additive]
variable (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
variable (x : R) (D : ∀ i, F (i+1) →ₗ[R] F i) (E : ∀ i, F (i+2) →ₗ[R] F i)

private abbrev killedScalar := ∀ M : ModuleCat.{0} R, G.map (ModuleCat.ofHom (x • (LinearMap.id : M →ₗ[R] M))) = 0

def lowerRowTerm : ℕ → ModuleCat.{0} S
  | 0 => ModuleCat.of S PUnit
  | n+1 => G.obj (ModuleCat.of R (F n))

def lowerRowMap : ∀ n : ℕ, lowerRowTerm G F (n+1) ⟶ lowerRowTerm G F n
  | 0 => 0
  | n+1 => -G.map (ModuleCat.ofHom (D n))

omit [G.Additive] in
lemma lowerRow_sq (hx : killedScalar G x) (hE : ∀ i z, x • E i z = D i (D (i+1) z)) (n : ℕ) :
    lowerRowMap G F D (n+1) ≫ lowerRowMap G F D n = 0 := by
  cases n with
  | zero => exact comp_zero
  | succ n =>
    change (-G.map _) ≫ (-G.map _) = 0
    rw [neg_comp,comp_neg,neg_neg,← G.map_comp]
    have eq : ModuleCat.ofHom (D (n+1)) ≫ ModuleCat.ofHom (D n) =
        ModuleCat.ofHom (E n) ≫ ModuleCat.ofHom (x • (LinearMap.id : F n →ₗ[R] F n)) :=
      ModuleCat.hom_ext <| LinearMap.ext fun z ↦ (hE n z).symm
    rw [eq,G.map_comp,hx (ModuleCat.of R (F n)),comp_zero]

private abbrev blkObj (i : ℕ) := ModuleCat.of R (hypersurfaceTerm F i)
private abbrev blkArr (i : ℕ) : blkObj (R:=R) F (i+1) ⟶ blkObj (R:=R) F i := ModuleCat.ofHom (hypersurfaceDifferential F x D E i)

private abbrev lowerC (hx : killedScalar G x) (hE : ∀ i z, x • E i z = D i (D (i+1) z)) :=
  paddedChain (lowerRowTerm G F) (lowerRowMap G F D) (lowerRow_sq G F x D E hx hE)

private abbrev middleC (sq : ∀ i, blkArr F x D E (i+1) ≫ blkArr F x D E i = 0) :=
  (G.mapHomologicalComplex _).obj (paddedChain (blkObj (R:=R) F) (blkArr F x D E) sq)

variable (hx : killedScalar G x) (hE : ∀ i z, x • E i z = D i (D (i+1) z))
variable (sq : ∀ i, blkArr F x D E (i+1) ≫ blkArr F x D E i = 0)

private abbrev rowIn (i : ℕ) : ModuleCat.of R (F i) ⟶ blkObj (R:=R) F (i+1) :=
  ModuleCat.ofHom (LinearMap.inr R (F (i+1)) (F i))
private abbrev rowOut : ∀ i : ℕ, blkObj (R:=R) F i ⟶ ModuleCat.of R (F i)
  | 0 => 𝟙 _
  | i+1 => ModuleCat.ofHom (LinearMap.fst R (F (i+1)) (F i))

private def lowerComponent : ∀ i : ℤ,
    (lowerC G F x D E hx hE).X i ⟶ (middleC G F x D E sq).X i
  | .ofNat 0 => 0
  | .ofNat (n+1) => G.map (rowIn F n)
  | .negSucc _ => 0

private def upperComponent : ∀ i : ℤ,
    (middleC G F x D E sq).X i ⟶ (previousRow (lowerC G F x D E hx hE)).X i
  | .ofNat n => G.map (rowOut F n)
  | .negSucc _ => 0

private lemma midNat (n : ℕ) : (middleC G F x D E sq).d ((n+1:ℕ):ℤ) (n:ℤ) = G.map (blkArr F x D E n) := by
  change G.map (ChainComplex.of.d _ _ ((n:ℤ)+1) _) = _
  rw [ChainComplex.of_d]
  rfl

omit [G.Additive] in
private lemma lowerNat (n : ℕ) : (lowerC G F x D E hx hE).d ((n+1:ℕ):ℤ) (n:ℤ) = lowerRowMap G F D n :=
  by
    change ChainComplex.of.d _ _ ((n:ℤ)+1) _ = _
    rw [ChainComplex.of_d]
    rfl
private lemma upperNat (n : ℕ) : (previousRow (lowerC G F x D E hx hE)).d ((n+1:ℕ):ℤ) (n:ℤ) =
    G.map (ModuleCat.ofHom (D n)) := by
  change -( (lowerC G F x D E hx hE).d ((n+2:ℕ):ℤ) ((n+1:ℕ):ℤ)) = _
  rw [lowerNat G F x D E hx hE (n+1)]
  exact neg_neg _

omit [G.Additive] in
private lemma lower_negative (k : ℕ) : IsZero ((lowerC G F x D E hx hE).X (.negSucc k)) :=
  ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton PUnit)
omit [G.Additive] in
private lemma upper_negative (k : ℕ) : IsZero ((previousRow (lowerC G F x D E hx hE)).X (.negSucc k)) := by
  cases k <;> exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton PUnit)

include hx in
private lemma gradedLower_comm (n : ℕ) :
    G.map (rowIn F (n+1)) ≫ G.map (blkArr F x D E (n+1)) =
    (-G.map (ModuleCat.ofHom (D n))) ≫ G.map (rowIn F n) := by
  rw [← G.map_comp,neg_comp,← G.map_comp,← G.map_neg]
  let u : ModuleCat.of R (F (n+1)) ⟶ blkObj (R:=R) F (n+1) := ModuleCat.ofHom (LinearMap.inl R (F (n+1)) (F n))
  let v := ModuleCat.ofHom (x • (LinearMap.id : F (n+1) →ₗ[R] F (n+1)))
  have eq : rowIn F (n+1) ≫ blkArr F x D E (n+1) =
      v ≫ u + -(ModuleCat.ofHom (D n) ≫ rowIn F n) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (D (n+1) 0 + x • z, -E n 0 + -D n z) = (x • z,0) + -(0,D n z)
    simp
  rw [eq,G.map_add,G.map_comp,show G.map v = 0 from hx (ModuleCat.of R (F (n+1))),zero_comp,zero_add]

include hx in
private lemma gradedUpper_comm (n : ℕ) :
    G.map (rowOut F (n+1)) ≫ G.map (ModuleCat.ofHom (D n)) =
      G.map (blkArr F x D E n) ≫ G.map (rowOut F n) := by
  rw [← G.map_comp,← G.map_comp]
  let p : blkObj (R:=R) F (n+1) ⟶ ModuleCat.of R (F n) := ModuleCat.ofHom (LinearMap.snd R (F (n+1)) (F n))
  let v := ModuleCat.ofHom (x • (LinearMap.id : F n →ₗ[R] F n))
  have eq : blkArr F x D E n ≫ rowOut F n = rowOut F (n+1) ≫ ModuleCat.ofHom (D n) + p ≫ v := by
    cases n <;> rfl
  rw [eq,G.map_add,G.map_comp p,show G.map v = 0 from hx (ModuleCat.of R (F n)),comp_zero,add_zero]

private def lowerIn : lowerC G F x D E hx hE ⟶ middleC G F x D E sq :=
  ChainComplex.ofHom (lowerComponent G F x D E hx hE sq) (by
    rintro (n|k)
    · change lowerComponent _ _ _ _ _ _ _ _ ((n+1:ℕ):ℤ) ≫ (middleC G F x D E sq).d ((n+1:ℕ):ℤ) (n:ℤ) =
        (lowerC G F x D E hx hE).d ((n+1:ℕ):ℤ) (n:ℤ) ≫ _
      rw [midNat G F x D E sq n,lowerNat G F x D E hx hE n]
      cases n with
      | zero =>
        change G.map (rowIn F 0) ≫ G.map (blkArr F x D E 0) = 0 ≫ 0
        rw [← G.map_comp,zero_comp]
        have eq : rowIn F 0 ≫ blkArr F x D E 0 = ModuleCat.ofHom (x • (LinearMap.id : F 0 →ₗ[R] F 0)) := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by change D 0 0 + x • z = x • z; simp
        exact (congrArg G.map eq).trans (hx (ModuleCat.of R (F 0)))
      | succ n =>
        exact gradedLower_comm G F x D E hx n
    · exact (G.map_isZero (show IsZero (ModuleCat.of R PUnit) from ModuleCat.isZero_iff_subsingleton.mpr inferInstance)).eq_of_tgt _ _)

private def upperOut : middleC G F x D E sq ⟶ previousRow (lowerC G F x D E hx hE) :=
  ChainComplex.ofHom (upperComponent G F x D E hx hE sq) (by
    rintro (n|k)
    · change upperComponent _ _ _ _ _ _ _ _ ((n+1:ℕ):ℤ) ≫ (previousRow (lowerC G F x D E hx hE)).d ((n+1:ℕ):ℤ) (n:ℤ) =
        (middleC G F x D E sq).d ((n+1:ℕ):ℤ) (n:ℤ) ≫ _
      rw [upperNat G F x D E hx hE n,midNat G F x D E sq n]
      exact gradedUpper_comm G F x D E hx n
    · exact (upper_negative G F x D E hx hE k).eq_of_tgt _ _)
private def blockRowsSequence : ShortComplex (ChainComplex (ModuleCat.{0} S) ℤ) :=
  ShortComplex.mk (lowerIn G F x D E hx hE sq) (upperOut G F x D E hx hE sq) (by
    apply HomologicalComplex.hom_ext
    rintro (n|k)
    · cases n with
      | zero => exact (ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton PUnit) :
          IsZero (ModuleCat.of S PUnit)).eq_of_src _ _
      | succ n =>
        change G.map (rowIn F n) ≫ G.map (rowOut F (n+1)) = 0
        rw [← G.map_comp,show rowIn F n ≫ rowOut F (n+1) = 0 from rfl,G.map_zero]
    · exact (lower_negative G F x D E hx hE k).eq_of_src _ _)

private lemma blockRows_exact : (blockRowsSequence G F x D E hx hE sq).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  cases i with
  | negSucc k =>
    let T := (blockRowsSequence G F x D E hx hE sq).map (HomologicalComplex.eval _ _ (.negSucc k))
    have hz : IsZero T.X₂ := G.map_isZero (show IsZero (ModuleCat.of R PUnit) from ModuleCat.isZero_iff_subsingleton.mpr inferInstance)
    exact ShortComplex.ShortExact.mk' (T.exact_of_isZero_X₂ hz)
      ((lower_negative G F x D E hx hE k).mono _) ((upper_negative G F x D E hx hE k).epi _)
  | ofNat n =>
    cases n with
    | zero =>
      let T := (blockRowsSequence G F x D E hx hE sq).map (HomologicalComplex.eval _ _ 0)
      have hg : T.g = 𝟙 _ := G.map_id _
      apply ShortComplex.ShortExact.mk'
      · apply (ShortComplex.moduleCat_exact_iff _).mpr
        intro z hz
        exact ⟨0,(map_zero _).trans (show z = 0 from (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) z).symm.trans hz).symm⟩
      · exact (show IsZero T.X₁ from ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton PUnit)).mono _
      · change Epi T.g
        apply (ModuleCat.epi_iff_surjective _).mpr
        intro z
        exact ⟨z,DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) z⟩
    | succ n =>
      let T := ShortComplex.mk (rowIn (R:=R) F n) (rowOut F (n+1)) (by rfl)
      let split : T.Splitting := {
        r := ModuleCat.ofHom (LinearMap.snd R (F (n+1)) (F n))
        s := ModuleCat.ofHom (LinearMap.inl R (F (n+1)) (F n))
        f_r := rfl
        s_g := rfl
        id := ModuleCat.hom_ext <| LinearMap.ext fun ⟨u,v⟩ ↦ by
          change (0,v)+(u,0) = (u,v)
          simp }
      exact (split.map G).shortExact

include hx hE in
lemma blockRows_euler (b : ℕ) (hb : ∀ i, b < i → Subsingleton (F i))
    (hf : ∀ i, IsFiniteLength S ((middleC G F x D E sq).homology i)) :
    diagonalEuler (middleC G F x D E sq) (b+2) = 0 := by
  let T := blockRowsSequence G F x D E hx hE sq
  apply shiftedSequence_euler T (blockRows_exact G F x D E hx hE sq) _ hf (previousRow_length _)
  · rintro (n|k) hi
    · change (n:ℤ) ≤ 0 at hi
      have h : n = 0 := by omega
      subst n
      exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton PUnit)
    · exact lower_negative G F x D E hx hE k
  · rintro (n|k) hi
    · change ((b+2:ℕ):ℤ) ≤ (n:ℤ) at hi
      cases n with
      | zero => omega
      | succ n => exact G.map_isZero (show IsZero (ModuleCat.of R (F n)) from ModuleCat.isZero_iff_subsingleton.mpr (hb _ (by omega)))
    · omega
end BlockRows
section WitnessComparison
open CategoryTheory HomologicalComplex IsLocalRing
open scoped Pointwise TensorProduct
variable [Algebra R S]

/-- The categorical Euler characteristic at the chosen order counts the
actual reduced maps, with the supplied augmentation as its zeroth homology. -/
lemma diagonalEuler_eq_witness
    (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (d : ∀ i, F (i+1) →ₗ[R] F i) (sq : ∀ i, (d i).comp (d (i+1)) = 0)
    (J I : Ideal S) (t m : ℕ)
    (H : ∀ i, Function.Exact ((d (i+1)).baseChange S) ((d i).baseChange S))
    (γ : ((S ⊗[R] F 0) ⧸ (I^t • (⊤ : Submodule S _))) →ₗ[S] ((S ⧸ J) ⧸ (I.map (Ideal.Quotient.mk J))^t))
    (hs : Function.Surjective γ) (he : Function.Exact ((((d 0).baseChange S).reduceModIdeal (I^t)).restrictScalars S) γ) :
    let P (i : ℕ) := ModuleCat.of R (F i)
    let ds (i : ℕ) : P (i+1) ⟶ P i := ModuleCat.ofHom (d i)
    let K := paddedChain P ds (fun i ↦ ModuleCat.hom_ext (sq i))
    let C := ((diagonalBaseChange (S:=S)).mapHomologicalComplex _).obj K
    diagonalEuler (((diagonalReduction (I^t)).mapHomologicalComplex _).obj C) (m+1) =
      (((Module.length (S ⧸ J) ((S ⧸ J) ⧸ (I.map (Ideal.Quotient.mk J))^t)).toNat : ℤ) +
      ∑ i : Fin m, (-1:ℤ)^(i.val+1) *
        ((truncationHomologyLength ((d (i.val+1)).baseChange S) ((d i.val).baseChange S) (H i.val) (I^t)).toNat : ℤ)) := by
  intro P ds K C
  let G := diagonalBaseChange (R:=R) ⋙ diagonalReduction (I^t)
  let A := (G.mapHomologicalComplex _).obj K
  have sq' (i : ℕ) : ds (i+1) ≫ ds i = 0 := ModuleCat.hom_ext (sq i)
  have hz : Module.length S (A.homology 0) = _ :=
    (paddedChain_length_zero sq' G (ModuleCat.ofHom γ) hs he).trans
      (Module.length_eq_of_surjective (R:=S ⧸ J) Ideal.Quotient.mk_surjective)
  have hp (i : ℕ) : Module.length S (A.homology ((i+1:ℕ):ℤ)) =
      truncationHomologyLength ((d (i+1)).baseChange S) ((d i).baseChange S) (H i) (I^t) :=
    paddedChain_length_succ sq' G i
  change (∑ k ∈ Finset.range (m+1), (-1:ℤ)^k * intLength S (A.homology (0+(k:ℤ)))) = _
  rw [Finset.sum_range_succ',← Fin.sum_univ_eq_sum_range,add_comm]
  congr 1
  · rw [pow_zero,one_mul]
    exact (congrArg (fun j : ℤ ↦ intLength S (A.homology j)) (show (0+(0:ℕ):ℤ) = 0 by decide)).trans
      (congrArg (fun v : ℕ∞ ↦ (v.toNat : ℤ)) hz)
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    have e : (0+((i.val+1:ℕ):ℤ)) = ((i.val+1:ℕ):ℤ) := zero_add _
    exact (congrArg (fun j : ℤ ↦ intLength S (A.homology j)) e).trans
      (congrArg (fun v : ℕ∞ ↦ (v.toNat : ℤ)) (hp i.val))
end WitnessComparison
section BlockVanishing
open CategoryTheory HomologicalComplex IsLocalRing Limits
open scoped Pointwise TensorProduct
variable [Algebra R S] [IsNoetherianRing S] [IsLocalRing S]

set_option maxHeartbeats 800000 in
lemma diagonalBlock_vanishing (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    [∀ i, Module.Free R (F i)] [∀ i, Module.Finite R (F i)]
    (x : R) (D : ∀ i, F (i+1) →ₗ[R] F i) (E : ∀ i, F (i+2) →ₗ[R] F i)
    (hE : ∀ i z, x • E i z = D i (D (i+1) z))
    (I J : Ideal S) [IsLocalRing (S ⧸ J)] (hx : algebraMap R S x ∈ I)
    (hr : (I ⊔ J).radical = maximalIdeal S)
    (b : ℕ) (hb : ∀ i, b < i → Subsingleton (F i)) :
    let B := hypersurfaceTerm F
    let d := hypersurfaceDifferential F x D E
    let ds (i : ℕ) := (d i).baseChange S
    (∀ i, (d i).comp (d (i+1)) = 0) →
    ∀ (H : ∀ i, Function.Exact (ds (i+1)) (ds i)) (aug : (S ⊗[R] B 0) →ₗ[S] (S ⧸ J)),
    Function.Surjective aug → Function.Exact (ds 0) aug → ∀ t,
    (((Module.length (S ⧸ J) ((S ⧸ J) ⧸ (I.map (Ideal.Quotient.mk J))^t)).toNat : ℤ) +
      ∑ i : Fin (b+1), (-1:ℤ)^(i.val+1) * ((truncationHomologyLength (ds (i.val+1)) (ds i.val) (H i.val) (I^t)).toNat : ℤ)) = 0 := by
  intro B d ds sq H aug ha he t
  let P (i : ℕ) := ModuleCat.of R (B i)
  let A := diagonalBaseChange (R:=R) (S:=S)
  let ds₀ (i : ℕ) : P (i+1) ⟶ P i := ModuleCat.ofHom (d i)
  have sq₀ (i : ℕ) : ds₀ (i+1) ≫ ds₀ i = 0 := ModuleCat.hom_ext (sq i)
  let K := paddedChain P ds₀ sq₀
  let C := (A.mapHomologicalComplex _).obj K
  let Q := I.map (Ideal.Quotient.mk J)
  have aug' (u : ℕ) : ∃ γ : ((S ⊗[R] B 0) ⧸ (I^u • (⊤ : Submodule S _))) →ₗ[S] ((S ⧸ J) ⧸ Q^u),
      Function.Surjective γ ∧ Function.Exact (((ds 0).reduceModIdeal (I^u)).restrictScalars S) γ := by
    have h := reduced_quotient_augmentation J (I^u) (ds 0) aug ha he
    dsimp only at h
    rw [Ideal.map_pow] at h
    exact h
  obtain ⟨γ,hγs,hγ₀⟩ := aug' t
  rw [← diagonalEuler_eq_witness B d sq J I t (b+1) H γ hγs hγ₀]
  have low : IsZero (C.X (-1)) := A.map_isZero (show IsZero (ModuleCat.of R PUnit) from ModuleCat.isZero_iff_subsingleton.mpr inferInstance)
  have high : IsZero (C.X ((b+2:ℕ):ℤ)) := A.map_isZero
    (show IsZero (ModuleCat.of R (B (b+2))) from ModuleCat.isZero_iff_subsingleton.mpr (hypersurfaceTerm_bounded F b hb (b+2) (by omega)))
  have fin (u : ℕ) (i : ℤ) : IsFiniteLength S (((diagonalReduction (I^u)).mapHomologicalComplex _).obj C |>.homology i) := by
    let G := A ⋙ diagonalReduction (I^u)
    let T := (G.mapHomologicalComplex _).obj K
    change IsFiniteLength S (T.homology i)
    cases i with
    | negSucc k =>
      have hz : IsZero (T.X (.negSucc k)) := G.map_isZero (show IsZero (ModuleCat.of R PUnit) from ModuleCat.isZero_iff_subsingleton.mpr inferInstance)
      have : Subsingleton (T.homology (.negSucc k)) := ModuleCat.isZero_iff_subsingleton.mp ((T.sc _).isZero_homology_of_isZero_X₂ hz)
      exact .of_subsingleton
    | ofNat j =>
      apply Module.length_ne_top_iff.mp
      cases j with
      | zero =>
        obtain ⟨g,hs,hg⟩ := aug' u
        have h₀ : Module.length S (T.homology 0) = Module.length S ((S ⧸ J) ⧸ Q^u) :=
          paddedChain_length_zero (P:=P) (d:=ds₀) sq₀ G (N:=ModuleCat.of S ((S ⧸ J) ⧸ Q^u)) (ModuleCat.ofHom g) hs hg
        change Module.length S (T.homology 0) ≠ ⊤
        rw [h₀,Module.length_eq_of_surjective (R:=S ⧸ J) Ideal.Quotient.mk_surjective]
        apply length_ne_top_of_primary_annihilator _ (Q^(u+1))
        · rw [Ideal.radical_pow _ (Nat.succ_ne_zero u)]
          exact radical_quotient_image_of_sup I J hr
        · rw [Ideal.annihilator_quotient]; exact Ideal.pow_le_pow_right (Nat.le_succ u)
      | succ j =>
        have hp : Module.length S (T.homology ((j+1:ℕ):ℤ)) = truncationHomologyLength (ds (j+1)) (ds j) (H j) (I^u) :=
          paddedChain_length_succ (P:=P) (d:=ds₀) sq₀ G j
        change Module.length S (T.homology ((j+1:ℕ):ℤ)) ≠ ⊤
        rw [hp]
        apply ne_top_of_le_ne_top (resolution_defect_finite (fun i ↦ S ⊗[R] B i) ds aug he H I J hr J.annihilator_quotient.ge j u)
        exact le_of_eq (reduced_homology_length (ds (j+1)) (ds j) (H j) (I^u)).choose_spec
  apply diagonalReduction_euler I C (b+2) low high fin _ t
  intro u
  let G := A ⋙ diagonalGraded I u
  have hf (i : ℤ) := graded_homology_finite_of_reductions I u C i (fin u _) (fin (u+1) _)
  exact blockRows_euler G F x D E (diagonalGraded_scalar I u x hx) hE
    (fun i ↦ ModuleCat.hom_ext (sq i)) b hb hf
end BlockVanishing

section RamifiedWitness
open IsLocalRing
open scoped TensorProduct Pointwise

/-- The selected two-row resolution itself has strict positive length excess
at some thickening. All possible positive homology degrees are counted. -/
lemma ramified_diagonal_augmented_witness {L : Type} [CommRing L] [IsLocalRing L] [IsNoetherianRing L]
    [IsDomain R] [IsRegularLocalRing S] [Algebra R S] [Algebra R L] [Module.Flat R L]
    (x : R) (hx : x ≠ 0) (hg : Function.Surjective (algebraMap R S))
    (hk : RingHom.ker (algebraMap R S) = Ideal.span {x}) (q : Ideal S)
    (s : Finset L) (n : ℕ) (hn : s.card = n+1)
    [IsLocalRing (L ⧸ (q.comap (algebraMap R S)).map (algebraMap R L))]
    (hd : ringKrullDim (L ⧸ (q.comap (algebraMap R S)).map (algebraMap R L)) = (n+1 : ℕ))
    (hr : (Ideal.span (s : Set L) ⊔ (q.comap (algebraMap R S)).map (algebraMap R L)).radical = maximalIdeal L) :
    let b := (maximalIdeal S).spanFinrank
    let J := (q.comap (algebraMap R S)).map (algebraMap R L)
    let I := Ideal.span (s : Set L)
    ∃ r : ℕ → ℕ, (∀ i, b < i → r i = 0) ∧
    let F (i : ℕ) := Fin (r i) → R
    ∃ (D : ∀ i, F (i+1) →ₗ[R] F i) (E : ∀ i, F (i+2) →ₗ[R] F i),
      (∀ i z, x • E i z = D i (D (i+1) z)) ∧
      (∃ a : QuotSMulTop x (F 0) →ₗ[R] S ⧸ q, Function.Surjective a ∧
        Function.Exact (QuotSMulTop.map x (D 0)) a ∧
        ∀ i, Function.Exact (QuotSMulTop.map x (D (i+1))) (QuotSMulTop.map x (D i))) ∧
      let C (i : ℕ) := (hypersurfaceDifferential F x D E i).baseChange L
      (∀ i, (hypersurfaceDifferential F x D E i).comp (hypersurfaceDifferential F x D E (i+1)) = 0) ∧
      (∃ aug : (L ⊗[R] hypersurfaceTerm F 0) →ₗ[L] (L ⧸ J), Function.Surjective aug ∧ Function.Exact (C 0) aug) ∧
      ∃ (H : ∀ i, Function.Exact (C (i+1)) (C i)) (t : ℕ),
      (∃ γ : ((L ⊗[R] hypersurfaceTerm F 0) ⧸ (I^t • (⊤ : Submodule L _))) →ₗ[L]
          ((L ⧸ J) ⧸ (I.map (Ideal.Quotient.mk J))^t),
        Function.Surjective γ ∧ Function.Exact (((C 0).reduceModIdeal (I^t)).restrictScalars L) γ) ∧
      (∑ i : Fin (b+1), truncationHomologyLength (C (i.val+1)) (C i.val) (H i.val) (I^t)) <
        Module.length (L ⧸ J) ((L ⧸ J) ⧸ (I.map (Ideal.Quotient.mk J))^t) := by
  intro b J I
  obtain ⟨r,hb,D,E,ε,hE,hs,hsrow,h₀,h₁,hall⟩ := regular_quotient_block_resolution x hx hg hk (S ⧸ q)
  let F (i : ℕ) := Fin (r i) → R
  let B := hypersurfaceTerm F
  let d := hypersurfaceDifferential F x D E
  let p := q.comap (algebraMap R S)
  let f : (R ⧸ p) →ₐ[R] S ⧸ q := Ideal.quotientMapₐ (I:=p) q (Algebra.ofId R S) le_rfl
  let e := (AlgEquiv.ofBijective f ⟨Ideal.quotientMap_injective (I:=q) (f:=algebraMap R S),Ideal.quotientMap_surjective (H:=(le_rfl : p ≤ q.comap (algebraMap R S))) hg⟩).toLinearEquiv
  let a := e.symm.toLinearMap.comp ε
  have he : Function.Exact (d 0) a := by
    intro z
    change e.symm (ε z) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    exact h₀ z
  obtain ⟨H,t,hpos⟩ := flat_resolution_diagonal_positive p s n hn hd hr B d a he
    (hypersurfaceDifferential_exact F x D E h₁ hall) (b+1)
  let eL := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot L p).symm.toLinearEquiv
  let aug := eL.toLinearMap.comp (a.baseChange L)
  have heL : Function.Exact ((d 0).baseChange L) aug := by
    intro z
    change eL ((a.baseChange L) z) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    exact Module.Flat.lTensor_exact L he z
  have ha : Function.Surjective aug := eL.surjective.comp (LinearMap.baseChange_surjective L (e.symm.surjective.comp hs : Function.Surjective a))
  have hz := reduced_quotient_augmentation J (I^t) ((d 0).baseChange L) aug ha heL
  dsimp only at hz
  rw [Ideal.map_pow] at hz
  exact ⟨r,hb,D,E,hE,hsrow,fun i ↦ LinearMap.ext (hypersurfaceDifferential_exact F x D E h₁ hall i).apply_apply_eq_zero,⟨aug,ha,heL⟩,H,t,hz,hpos⟩

lemma ramified_diagonal_length_witness {L : Type} [CommRing L] [IsLocalRing L] [IsNoetherianRing L]
    [IsDomain R] [IsRegularLocalRing S] [Algebra R S] [Algebra R L] [Module.Flat R L]
    (x : R) (hx : x ≠ 0) (hg : Function.Surjective (algebraMap R S))
    (hk : RingHom.ker (algebraMap R S) = Ideal.span {x}) (q : Ideal S)
    (s : Finset L) (n : ℕ) (hn : s.card = n+1)
    [IsLocalRing (L ⧸ (q.comap (algebraMap R S)).map (algebraMap R L))]
    (hd : ringKrullDim (L ⧸ (q.comap (algebraMap R S)).map (algebraMap R L)) = (n+1 : ℕ))
    (hr : (Ideal.span (s : Set L) ⊔ (q.comap (algebraMap R S)).map (algebraMap R L)).radical = maximalIdeal L) :
    let b := (maximalIdeal S).spanFinrank
    let J := (q.comap (algebraMap R S)).map (algebraMap R L)
    let I := Ideal.span (s : Set L)
    ∃ r : ℕ → ℕ, (∀ i, b < i → r i = 0) ∧
    let F (i : ℕ) := Fin (r i) → R
    ∃ (D : ∀ i, F (i+1) →ₗ[R] F i) (E : ∀ i, F (i+2) →ₗ[R] F i),
      (∀ i z, x • E i z = D i (D (i+1) z)) ∧
      (∃ a : QuotSMulTop x (F 0) →ₗ[R] S ⧸ q, Function.Surjective a ∧
        Function.Exact (QuotSMulTop.map x (D 0)) a ∧
        ∀ i, Function.Exact (QuotSMulTop.map x (D (i+1))) (QuotSMulTop.map x (D i))) ∧
      let C (i : ℕ) := (hypersurfaceDifferential F x D E i).baseChange L
      ∃ (H : ∀ i, Function.Exact (C (i+1)) (C i)) (t : ℕ),
      (∃ γ : ((L ⊗[R] hypersurfaceTerm F 0) ⧸ (I^t • (⊤ : Submodule L _))) →ₗ[L]
          ((L ⧸ J) ⧸ (I.map (Ideal.Quotient.mk J))^t),
        Function.Surjective γ ∧ Function.Exact (((C 0).reduceModIdeal (I^t)).restrictScalars L) γ) ∧
      (∑ i : Fin (b+1), truncationHomologyLength (C (i.val+1)) (C i.val) (H i.val) (I^t)) <
        Module.length (L ⧸ J) ((L ⧸ J) ⧸ (I.map (Ideal.Quotient.mk J))^t) := by
  intro b J I
  obtain ⟨r,hb,D,E,hE,hrow,_,_,H,t,hz,hpos⟩ :=
    ramified_diagonal_augmented_witness (L:=L) x hx hg hk q s n hn hd hr
  exact ⟨r,hb,D,E,hE,hrow,H,t,hz,hpos⟩

end RamifiedWitness


/-- Serre's remaining closed-point inequality: mixed characteristic `(0, l)`, dimension at
least four, residue characteristic in the square of the maximal ideal, both primes inside the square of the maximal ideal, and not both vertical.
The inequality may be assumed in all complete regular local rings of smaller dimension. -/
private lemma mixed_closedPointHeight_core (n : ℕ) (_H : SmallClosedPoint n)
    [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (_hn : (maximalIdeal R).spanFinrank ≤ n) (hbig : 3 < (maximalIdeal R).height)
    (l : ℕ) (_hl : l.Prime) (_hlm : (l : R) ∈ maximalIdeal R) (_hl0 : (l : R) ≠ 0)
    (a p : Ideal R) [a.IsPrime] [p.IsPrime] (_hr : (a ⊔ p).radical = maximalIdeal R)
    (_ha : a ≤ maximalIdeal R ^ 2) (_hp : p ≤ maximalIdeal R ^ 2)
    (hv : ¬ ((l : R) ∈ a ∧ (l : R) ∈ p)) (_hram : (l : R) ∈ maximalIdeal R ^ 2) (_hnomodel : ¬ HasDVRSeriesModel R)
    (_hneq : ¬ (HasHeightManyEquations a ∨ HasHeightManyEquations p))
    (_hnolift : ¬ HasDVRIntersectionLift a p)
    (_hdepth : ¬ (HasFiniteCohenMacaulayModule a ∧ HasFiniteCohenMacaulayModule p))
    (_hexcess : (maximalIdeal R).height = a.height + p.height + 1)
    (hambient : ComplementaryCohenPresentation l a p) :
    (maximalIdeal R).height ≤ a.height + p.height := by
  obtain ⟨V,_,_,_,_,_,hm,d,g,hg,x,hk,hxa,hxp,hx,hs,he⟩ := hambient
  have hdiag : FlatDiagonalModel V d (a.comap g) (p.comap g) ∨
      FlatDiagonalModel V d (p.comap g) (a.comap g) := by
    by_cases h : (l:R) ∈ a
    · have h' : (l:R) ∉ p := fun hp ↦ hv ⟨h,hp⟩
      exact Or.inr (flatDiagonalModel_of_complementary V l d hm _ _ (by simpa only [Ideal.mem_comap,map_natCast] using h')
        (sup_comm (p.comap g) (a.comap g) ▸ hs) (add_comm (p.comap g).height (a.comap g).height ▸ he))
    · exact Or.inl (flatDiagonalModel_of_complementary V l d hm _ _ (by simpa only [Ideal.mem_comap,map_natCast] using h) hs he)
  let A := MvPowerSeries (Fin d) V
  have hdimA : ringKrullDim A = 1+d := by
    rw [show ringKrullDim A = _ from dimension_series_regular V d,
      IsPrincipalIdealRing.ringKrullDim_eq_one V (IsDiscreteValuationRing.not_isField V)]
  have hdpos : d ≠ 0 := by
    intro hz
    have hle : ringKrullDim R ≤ ringKrullDim A := ringKrullDim_le_of_surjective g hg
    rw [hdimA,hz,Nat.cast_zero,add_zero,← maximalIdeal_height_eq_ringKrullDim (R:=R)] at hle
    have H₁ : (maximalIdeal R).height ≤ 1 := by exact_mod_cast hle
    exact (not_lt_of_ge H₁) ((by norm_num : (1:ℕ∞) < 3).trans hbig)
  have : IsRegularLocalRing A := mvPowerSeries_regular d
  have : IsDomain A := regularLocal_isDomain
  let : Algebra A R := g.toAlgebra
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ Ideal.zero_mem _)
  have impossible (a' p' : Ideal R) (hx' : x ∈ a'.comap g)
      (model : FlatDiagonalModel V d (a'.comap g) (p'.comap g)) : False := by
    let B := A ⧸ a'.comap g
    let L := MvPowerSeries (Fin d) B
    let φ : A →+* L := MvPowerSeries.map (σ:=Fin d) (algebraMap V B)
    obtain ⟨hf,hL,hZ,hLocal,e,s,hC,he,hspan,hcard,hdim,hrad,hprimary⟩ := model
    let : Algebra A L := φ.toAlgebra
    have : @Module.Flat A L _ _ φ.toAlgebra.toModule := hf
    have hn : d = d-1+1 := by omega
    have hxK : φ x ∈ Ideal.span (s : Set L) := by
      rw [hspan]
      change ((MvPowerSeries.constantCoeff.comp e.toRingHom).comp φ) x = 0
      rw [show (MvPowerSeries.constantCoeff.comp e.toRingHom).comp φ = _ from he]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx'
    obtain ⟨r,hr,D,E,hE,_,hsq,⟨aug,has,hae⟩,H,t,_,hpos⟩ := ramified_diagonal_augmented_witness (R:=A) (S:=R) (L:=L)
      x hx0 hg hk p' s (d-1) (hcard.trans hn) (hdim.trans (congrArg (fun k : ℕ ↦ (k : WithBot ℕ∞)) hn)) hrad
    apply (not_lt_of_ge ?_) hpos
    apply primary_colength_le_of_euler _ hprimary t
    apply diagonalBlock_vanishing (fun i ↦ Fin (r i) → A) x D E hE _ _ hxK hrad
      (maximalIdeal R).spanFinrank _ hsq H aug has hae t
    intro i hi
    rw [hr i hi]
    infer_instance
  exact False.elim (hdiag.elim (impossible a p hxa) (impossible p a hxp))

private lemma closedPointHeight_step (n : ℕ) (H : SmallClosedPoint n) [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (hn : (maximalIdeal R).spanFinrank ≤ n) :
    ClosedPointHeight R := by
  intro a p _ _ hr
  have hmin : maximalIdeal R ∈ (a ⊔ p).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hr, Ideal.minimalPrimes_eq_subsingleton_self]
    rfl
  by_cases hmodel : HasPowerSeriesCodimensionModel R
  · exact intersection_height_of_model hmodel a p hmin
  by_cases hcut : ∃ x : R, x ≠ 0 ∧ (x ∈ a ∨ x ∈ p) ∧ HasPowerSeriesCodimensionModel (R ⧸ Ideal.span {x})
  · obtain ⟨x,hx,hmem,Hx⟩ := hcut
    rcases hmem with ha | hp
    · exact intersection_height_of_hypersurface a p hmin x hx ha Hx
    · rw [add_comm]
      exact intersection_height_of_hypersurface p a (sup_comm a p ▸ hmin) x hx hp Hx
  by_cases h2 : (maximalIdeal R).height ≤ 3
  · exact closedPointHeight_le_three a p hr h2
  by_cases hpa : ∃ x ∈ a, x ∉ maximalIdeal R ^ 2
  · obtain ⟨x, hxa, hx2⟩ := hpa
    exact intersection_height_of_parameter n H hn a p hmin x hxa hx2
  by_cases hpp : ∃ x ∈ p, x ∉ maximalIdeal R ^ 2
  · obtain ⟨x, hxp, hx2⟩ := hpp
    rw [add_comm]
    exact intersection_height_of_parameter n H hn p a (sup_comm a p ▸ hmin) x hxp hx2
  by_cases hdvr : HasDVRSeriesModel R
  · exact closedPointHeight_DVR_model hdvr a p hr
  obtain ⟨l, hl, hlm, hl0⟩ := mixed_of_not_model hmodel
  by_cases hv : (l : R) ∈ a ∧ (l : R) ∈ p
  · have : Fact l.Prime := ⟨hl⟩
    exact closedPointHeight_vertical l a p hv.1 hv.2 hr
  have : Fact l.Prime := ⟨hl⟩
  have hram : (l : R) ∈ maximalIdeal R ^ 2 := by_contra fun hx ↦ hdvr (unramified_DVR_model l hlm hx)
  by_cases heqs : HasHeightManyEquations a ∨ HasHeightManyEquations p
  · rcases heqs with ha | hp
    · rw [add_comm]; exact intersection_height_of_one_set_theoretic_CI p a (sup_comm a p ▸ hmin) ha
    · exact intersection_height_of_one_set_theoretic_CI a p hmin hp
  by_cases hlift : HasDVRIntersectionLift a p
  · obtain ⟨V,_,_,_,d,g,hg,x,hx,hk,hlift⟩ := hlift
    rcases hlift with ha | hp
    · rw [add_comm]; exact closedPointHeight_of_DVR_lift V d g hg x hx hk p a (sup_comm a p ▸ hr) ha
    · exact closedPointHeight_of_DVR_lift V d g hg x hx hk a p hr hp
  by_cases hdepth : HasFiniteCohenMacaulayModule a ∧ HasFiniteCohenMacaulayModule p
  · exact closedPointHeight_finiteCM a p hdepth.1 hdepth.2 hr
  by_cases hgood : (maximalIdeal R).height ≤ a.height + p.height
  · exact hgood
  obtain ⟨l',hc⟩ := CharP.exists (ResidueField R)
  have he : l' ∣ l := (CharP.cast_eq_zero_iff (ResidueField R) l' l).mp (by
    simpa only [← map_natCast (residue R)] using (residue_eq_zero_iff _).mpr hlm)
  rcases (Nat.dvd_prime hl).mp he with he | rfl
  · exact False.elim (one_ne_zero (show (1 : ResidueField R) = 0 by simpa [he] using CharP.cast_eq_zero (ResidueField R) l'))
  have upper := intersection_height_positive_residue_upper l' a p hmin
  have tight {u v : ℕ∞} (hu : u ≠ ⊤) (hv : v ≠ ⊤) (h : ¬ u ≤ v) (h' : u ≤ v+1) : u = v+1 := by
    lift u to ℕ using hu
    lift v to ℕ using hv
    norm_cast at *
    omega
  have hexcess := tight Ideal.height_ne_top_of_isPrime (show a.height + p.height ≠ ⊤ by simp [Ideal.height_ne_top_of_isPrime]) hgood upper
  exact mixed_closedPointHeight_core n H hn (lt_of_not_ge h2) l' hl hlm hl0 a p hr
    (fun x hx ↦ by_contra fun h ↦ hpa ⟨x, hx, h⟩) (fun x hx ↦ by_contra fun h ↦ hpp ⟨x, hx, h⟩) hv hram hdvr heqs hlift hdepth hexcess (complementary_presentation_of_excess l' a p hr hexcess)

private lemma smallClosedPoint_all (n : ℕ) : SmallClosedPoint n := by
  induction n with
  | zero => intro D _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro D _ _ _ h
    exact closedPointHeight_step n ih (Nat.lt_succ_iff.mp h)

private lemma complete_closedPointHeight [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : ClosedPointHeight R :=
  closedPointHeight_step _ (smallClosedPoint_all _) le_rfl

private lemma complete_intersection_height [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    b.height ≤ a.height + p.height := by
  by_cases hmodel : HasPowerSeriesCodimensionModel R
  · exact intersection_height_of_model hmodel a p hb
  by_cases hdvr : HasDVRSeriesModel R
  · obtain ⟨V,_,_,_,n,⟨e⟩⟩ := hdvr
    have h : b.map e ∈ (a.map e ⊔ p.map e).minimalPrimes := by
      change b.map e.toRingHom ∈ (a.map e.toRingHom ⊔ p.map e.toRingHom).minimalPrimes
      rw [← Ideal.map_sup, Ideal.minimalPrimes_map_of_surjective e.surjective,
        (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective, sup_bot_eq]
      exact ⟨b,hb,rfl⟩
    simpa only [RingEquiv.height_map] using intersection_height_DVR_series V n (a.map e) (p.map e) h
  by_cases hcut : ∃ x : R, x ≠ 0 ∧ (x ∈ a ∨ x ∈ p) ∧ HasPowerSeriesCodimensionModel (R ⧸ Ideal.span {x})
  · obtain ⟨x,hx,hmem,H⟩ := hcut
    rcases hmem with ha | hp
    · exact intersection_height_of_hypersurface a p hb x hx ha H
    · rw [add_comm]
      exact intersection_height_of_hypersurface p a (sup_comm a p ▸ hb) x hx hp H
  have := hb.isPrime
  by_cases hsmall : b.height ≤ 2
  · exact intersection_height_le_two a p hb hsmall
  by_cases hm : b = maximalIdeal R
  · subst b
    have hr : (a ⊔ p).radical = maximalIdeal R := by
      rw [← Ideal.sInf_minimalPrimes]
      exact (sInf_le hb).antisymm (le_sInf fun t ht ↦
        hb.2 ht.1 (le_maximalIdeal ht.isPrime.ne_top))
    exact complete_closedPointHeight a p hr
  apply intersection_height_atPrime a p hb
  dsimp only
  intro ha hp hr
  apply (show ClosedPointHeight (Localization.AtPrime b) from ?_) _ _ hr
  have : IsRegularLocalRing (Localization.AtPrime b) := regularLocal_atPrime b
  apply closedPointHeight_of_completion
  have := regular_completion (R := Localization.AtPrime b)
  exact complete_closedPointHeight

private lemma intersection_height [IsRegularLocalRing R] (a p : Ideal R)
    [a.IsPrime] [p.IsPrime] {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    b.height ≤ a.height + p.height := by
  have := hb.isPrime
  by_cases h : HasHeightManyEquations (a.map (algebraMap R (Localization.AtPrime b))) ∧
      HasHeightManyEquations (p.map (algebraMap R (Localization.AtPrime b)))
  · exact intersection_height_of_local_equations a p hb h
  let T := AdicCompletion (maximalIdeal R) R
  have : IsRegularLocalRing T := regular_completion
  obtain ⟨A, P, B, hA, hP, hB, ha, hp, hb'⟩ := lift_intersection_component (S := T) a p hb
  rw [← hb', ← ha, ← hp]
  exact complete_intersection_height A P hB

/-- The quotient-map argument needs the component bound only at the
contraction of the chosen minimal prime. -/
private lemma surjective_component_height_above_kernel (k : ℕ∞) [IsNoetherianRing R] [IsNoetherianRing S]
    (g : R →+* S) (hg : Function.Surjective g) (p : Ideal R) [p.IsPrime]
    {q : Ideal S} (hq : q ∈ (p.map g).minimalPrimes)
    (H : ∀ (a : Ideal R) [a.IsPrime], RingHom.ker g ≤ a → q.comap g ∈ (a ⊔ p).minimalPrimes →
      (q.comap g).height ≤ a.height + (p.height + k)) :
    q.height ≤ p.height + k := by
  have := hq.isPrime
  obtain ⟨l, hlast, hlen⟩ := q.exists_ltSeries_length_eq_height
  let c := l.map (PrimeSpectrum.comap g) (RingHom.strictMono_comap_of_surjective hg)
  let a := c.head.asIdeal
  let b := c.last.asIdeal
  have hb : b = q.comap g := by simp [b, c, hlast]
  have hmin := Ideal.minimalPrimes_comap_of_surjective hg hq
  rw [Ideal.comap_map_of_surjective g hg, ← hb] at hmin
  have hker : RingHom.ker g ≤ a := Ideal.ker_le_comap _
  have hab : a ≤ b := c.head_le_last
  have hb' : b ∈ (a ⊔ p).minimalPrimes :=
    ⟨⟨hmin.isPrime, sup_le hab (le_sup_left.trans hmin.le)⟩, fun t ht htb ↦
      hmin.2 ⟨ht.1, sup_le (le_sup_right.trans ht.2) (hker.trans (le_sup_left.trans ht.2))⟩ htb⟩
  have : a.IsPrime := c.head.isPrime
  obtain ⟨d, hd, hn⟩ := a.exists_ltSeries_length_eq_height
  have hj : d.last = c.head := hd
  have hchain := Order.length_le_height_last (p := d.smash c hj)
  have hlo : a.height + q.height ≤ b.height := by
    rw [← hn, ← hlen, ← Nat.cast_add]
    change _ ≤ c.last.asIdeal.height
    rw [c.last.height_eq_orderHeight]
    simpa [c] using hchain
  exact (ENat.add_le_add_iff_left (Ideal.height_ne_top_of_isPrime (I := a))).mp
    (hlo.trans (hb ▸ H a hker (hb ▸ hb')))

lemma surjective_component_height_add (k : ℕ∞) [IsNoetherianRing R] [IsNoetherianRing S]
    (g : R →+* S) (hg : Function.Surjective g) (p : Ideal R) [p.IsPrime]
    {q : Ideal S} (hq : q ∈ (p.map g).minimalPrimes)
    (H : ∀ (a : Ideal R) [a.IsPrime], q.comap g ∈ (a ⊔ p).minimalPrimes →
      (q.comap g).height ≤ a.height + (p.height + k)) :
    q.height ≤ p.height + k := by
  exact surjective_component_height_above_kernel k g hg p hq fun a _ _ ha ↦ H a ha

lemma surjective_component_height [IsNoetherianRing R] [IsNoetherianRing S]
    (g : R →+* S) (hg : Function.Surjective g) (p : Ideal R) [p.IsPrime]
    {q : Ideal S} (hq : q ∈ (p.map g).minimalPrimes)
    (H : ∀ (a : Ideal R) [a.IsPrime], q.comap g ∈ (a ⊔ p).minimalPrimes →
      (q.comap g).height ≤ a.height + p.height) :
    q.height ≤ p.height := by
  simpa only [add_zero] using surjective_component_height_add 0 g hg p hq (by simpa only [add_zero] using H)

lemma surjective_component_height_le_two [IsRegularLocalRing R] [IsNoetherianRing S]
    (g : R →+* S) (hg : Function.Surjective g) (p : Ideal R) [p.IsPrime]
    {q : Ideal S} (hq : q ∈ (p.map g).minimalPrimes) (hsmall : (q.comap g).height ≤ 2) :
    q.height ≤ p.height := by
  apply surjective_component_height g hg p hq
  intro a _ hb
  exact intersection_height_le_two a p hb hsmall

private lemma closedPoint_vertical_of_completion [IsRegularLocalRing R] (l : ℕ) [Fact l.Prime]
    (a p : Ideal R) [ha : a.IsPrime] [hp : p.IsPrime] (hla : (l:R) ∈ a) (hlp : (l:R) ∈ p)
    (heq : (a⊔p).radical = maximalIdeal R) : (maximalIdeal R).height ≤ a.height+p.height := by
  let T := AdicCompletion (maximalIdeal R) R
  let f := algebraMap R T
  have : IsNoetherianRing T := completion_noetherian _
  have hm : (maximalIdeal R).map f = maximalIdeal T := AdicCompletion.maximalIdeal_eq_map.symm
  have hma : a.map f ≤ maximalIdeal T :=
    (Ideal.map_mono (le_maximalIdeal ha.ne_top)).trans hm.le
  have hmp : p.map f ≤ maximalIdeal T :=
    (Ideal.map_mono (le_maximalIdeal hp.ne_top)).trans hm.le
  obtain ⟨A, hA, hAm⟩ := Ideal.exists_minimalPrimes_le hma
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le hmp
  have := hA.isPrime
  have := hP.isPrime
  have hrad : (A ⊔ P).radical = maximalIdeal T := by
    refine le_antisymm ((maximalIdeal.isMaximal T).isPrime.radical_le_iff.mpr (sup_le hAm hPm)) ?_
    rw [← hm, ← congrArg (Ideal.map f) heq]
    apply (Ideal.map_radical_le f).trans
    apply Ideal.radical_mono
    rw [Ideal.map_sup]
    exact sup_le_sup hA.le hP.le
  have : IsRegularLocalRing T := regular_completion
  have h := closedPointHeight_vertical l A P (hA.le (by simpa only [map_natCast] using Ideal.mem_map_of_mem f hla))
    (hP.le (by simpa only [map_natCast] using Ideal.mem_map_of_mem f hlp)) hrad
  rw [height_of_minimal_over_extension _ hA, height_of_minimal_over_extension _ hP] at h
  exact (height_le_height_extension (S := T) _).trans (hm ▸ h)

lemma intersection_height_vertical [IsRegularLocalRing R] (l : ℕ) [Fact l.Prime]
    (a p : Ideal R) [a.IsPrime] [p.IsPrime] (hla : (l:R) ∈ a) (hlp : (l:R) ∈ p)
    {b : Ideal R} (hb : b ∈ (a⊔p).minimalPrimes) : b.height ≤ a.height+p.height := by
  have := hb.isPrime
  let L := Localization.AtPrime b
  let f := algebraMap R L
  have : IsRegularLocalRing L := regularLocal_atPrime b
  apply intersection_height_atPrime a p hb
  dsimp only
  intro _ _ hr
  exact closedPoint_vertical_of_completion l (a.map f) (p.map f)
    (by simpa only [map_natCast] using Ideal.mem_map_of_mem f hla)
    (by simpa only [map_natCast] using Ideal.mem_map_of_mem f hlp) hr

lemma intersection_height_le_three [IsRegularLocalRing R] (a p : Ideal R) [a.IsPrime] [p.IsPrime]
    {b : Ideal R} (hb : b ∈ (a⊔p).minimalPrimes) (h3 : b.height ≤ 3) :
    b.height ≤ a.height+p.height := by
  have := hb.isPrime
  let L := Localization.AtPrime b
  have : IsRegularLocalRing L := regularLocal_atPrime b
  apply intersection_height_atPrime a p hb
  dsimp only
  intro _ _ hr
  apply closedPointHeight_le_three _ _ hr
  rwa [← IsLocalization.height_under b.primeCompl, IsLocalization.AtPrime.under_maximalIdeal L b]

lemma surjective_component_height_le_three [IsRegularLocalRing R] [IsNoetherianRing S]
    (g : R →+* S) (hg : Function.Surjective g) (p : Ideal R) [p.IsPrime]
    {q : Ideal S} (hq : q ∈ (p.map g).minimalPrimes) (h3 : (q.comap g).height ≤ 3) :
    q.height ≤ p.height :=
  surjective_component_height g hg p hq fun a _ ha ↦ intersection_height_le_three a p ha h3

lemma surjective_height_bound_of_completion_model [IsRegularLocalRing R] [IsNoetherianRing S]
    (H : HasPowerSeriesCodimensionModel (AdicCompletion (maximalIdeal R) R))
    (g : R →+* S) (hg : Function.Surjective g) (p : Ideal R) [p.IsPrime] (hp : p.map g ≠ ⊤) :
    (p.map g).height ≤ p.height := by
  obtain ⟨q,hq⟩ := Ideal.nonempty_minimalPrimes hp
  refine (Ideal.height_mono hq.le).trans (surjective_component_height g hg p hq ?_)
  intro a ha hb
  let D := AdicCompletion (maximalIdeal R) R
  have : IsRegularLocalRing D := regular_completion
  obtain ⟨a',p',b',ha',hp',hmin,ea,ep,eb⟩ := lift_intersection_component (S := D) a p hb
  rw [← eb, ← ea, ← ep]
  exact intersection_height_of_model H a' p' hmin

private lemma surjective_height_bound [IsRegularLocalRing R] [IsNoetherianRing S]
    (g : R →+* S) (hg : Function.Surjective g) (p : Ideal R) [p.IsPrime] (hp : p.map g ≠ ⊤) :
    (p.map g).height ≤ p.height := by
  obtain ⟨q, hq⟩ := Ideal.nonempty_minimalPrimes hp
  refine (Ideal.height_mono hq.le).trans ?_
  by_cases hs : (q.comap g).height ≤ 3
  · exact surjective_component_height_le_three g hg p hq hs
  exact surjective_component_height g hg p hq fun a _ hb ↦ intersection_height a p hb

section
open MvPowerSeries Pointwise
private lemma completion_ext_into_local [IsLocalRing S] [IsNoetherianRing S]
    (I : Ideal R) (hI : I.FG) (F G : AdicCompletion I R →+* S)
    (he : F.comp (algebraMap R _) = G.comp (algebraMap R _))
    (hm : I.map (F.comp (algebraMap R _)) ≤ maximalIdeal S) : F = G := by
  let A := AdicCompletion I R
  let i := algebraMap R A
  let K := I.map i
  have H (f : A →+* S) (hf : I.map (f.comp i) ≤ maximalIdeal S) (n : ℕ) {z : A}
      (hz : z ∈ K ^ n) : f z ∈ maximalIdeal S ^ n := by
    apply (show (K ^ n).map f ≤ maximalIdeal S ^ n from ?_) (Ideal.mem_map_of_mem f hz)
    rw [Ideal.map_pow, show K.map f = I.map (f.comp i) from Ideal.map_map i f]
    exact pow_le_pow_left' hf n
  ext1 z
  apply sub_eq_zero.mp
  apply (show (⨅ n : ℕ, maximalIdeal S ^ n) = ⊥ from Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top).le
  rw [Submodule.mem_iInf]
  
  intro n
  obtain ⟨r,hr⟩ := Submodule.mkQ_surjective (I^n • (⊤ : Ideal R)) (AdicCompletion.eval I R n z)
  have hz : z - i r ∈ K ^ n := by
    change z - algebraMap R A r ∈ (I.map (algebraMap R A)) ^ n
    rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map]
    change z - i r ∈ (I ^ n • (⊤ : Submodule R A))
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hr.symm
  have hF := H F hm n hz
  have hG := H G (he ▸ hm) n hz
  convert (maximalIdeal S ^ n).sub_mem hF hG using 1
  rw [map_sub, map_sub, show F (i r) = G (i r) from DFunLike.congr_fun he r]
  abel

lemma powerSeries_hom_ext_local (k : Type) [CommRing k] (n : ℕ) [IsLocalRing S] [IsNoetherianRing S]
    (F G : MvPowerSeries (Fin n) k →+* S) (hC : F.comp C = G.comp C)
    (hX : ∀ i, F (X i) = G (X i)) (hm : ∀ i, F (X i) ∈ maximalIdeal S) : F = G := by
  let P := MvPolynomial (Fin n) k
  let I := MvPolynomial.idealOfVars (Fin n) k
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) k
  let i := algebraMap P (AdicCompletion I P)
  let c := MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin n) (R := k)
  have hmap (z : P) : e.symm (i z) = c z := e.symm.commutes z
  have hpoly : F.comp c = G.comp c := MvPolynomial.ringHom_ext (fun r ↦ by
    simpa [c] using DFunLike.congr_fun hC r) (fun j ↦ by simpa [c] using hX j)
  have he : (F.comp e.symm.toRingHom).comp i = (G.comp e.symm.toRingHom).comp i := by
    apply RingHom.ext; intro z; change F (e.symm (i z)) = G (e.symm (i z))
    rw [hmap]; exact DFunLike.congr_fun hpoly z
  have hle : I.map ((F.comp e.symm.toRingHom).comp i) ≤ maximalIdeal S := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro z ⟨j,rfl⟩
    change F (e.symm (i (MvPolynomial.X j))) ∈ maximalIdeal S
    rw [hmap]; simpa [c] using hm j
  have h := completion_ext_into_local I (MvPolynomial.idealOfVars_fg _ _) _ _ he hle
  exact RingHom.ext fun x ↦ by simpa using DFunLike.congr_fun h (e x)

lemma extend_powerSeries_coeff (k K : Type) [CommRing k] [CommRing K] [Algebra k K] (n : ℕ)
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    (f : MvPowerSeries (Fin n) k →+* S) (t : K →+* S)
    (hC : t.comp (algebraMap k K) = f.comp C) (hm : ∀ i, f (X i) ∈ maximalIdeal S) :
    ∃ g : MvPowerSeries (Fin n) K →+* S, g.comp C = t ∧
      g.comp (map (algebraMap k K)) = f := by
  let P := MvPolynomial (Fin n) K
  let I := MvPolynomial.idealOfVars (Fin n) K
  let F : P →+* S := MvPolynomial.eval₂Hom t (fun j ↦ f (X j))
  let m := maximalIdeal S
  have hle : I.map F ≤ m := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro z ⟨j,rfl⟩
    change MvPolynomial.eval₂Hom t _ (MvPolynomial.X j) ∈ maximalIdeal S
    simpa [MvPolynomial.eval₂Hom] using hm j
  obtain ⟨h,hh⟩ := completion_map_exists F I m hle
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) K
  let d := (AdicCompletion.ofAlgEquiv m).symm
  let g := d.toRingHom.comp (h.comp e.toRingHom)
  have poly (z : P) : g (z : MvPowerSeries (Fin n) K) = F z := by
    change d (h (e (algebraMap P _ z))) = _
    rw [e.commutes, show h (algebraMap P _ z) = _ from DFunLike.congr_fun hh z]
    exact d.apply_symm_apply _
  have gC : g.comp C = t := RingHom.ext fun r ↦ by
    simpa [F, MvPolynomial.eval₂Hom] using poly (MvPolynomial.C r)
  have gX (j : Fin n) : g (X j) = f (X j) := by simpa [F, MvPolynomial.eval₂Hom] using poly (MvPolynomial.X j)
  refine ⟨g,gC,powerSeries_hom_ext_local k n _ _ ?_ ?_ ?_⟩
  · ext1 r
    change g (map (algebraMap k K) (C r)) = _
    rw [map_C]; exact (DFunLike.congr_fun gC _).trans (DFunLike.congr_fun hC r)
  · intro j; change g (map _ (X j)) = _
    rw [map_X]; exact gX j
  · intro j; change g (map _ (X j)) ∈ _
    rw [map_X, gX]; exact hm j
end

private lemma charZero_of_ratMap {B : Type} [CommRing B] [Nontrivial B] (f : ℚ →+* B) :
    CharZero B := by
  let := f.toAlgebra
  exact charZero_of_injective_algebraMap f.injective

private lemma model_of_charZero_residue [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [CharZero (ResidueField R)] : HasPowerSeriesCodimensionModel R := by
  obtain ⟨f,hf⟩ := coefficient_field_of_charZero_residue (R := R)
  exact powerSeriesModel_of_coefficient_field _ f (fun x ↦ ⟨x, DFunLike.congr_fun hf x⟩)

open MvPowerSeries in
lemma regular_factorization_charZero [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    [CharZero (ResidueField R)] (f : R →+* S) [IsLocalHom f] :
    let T := AdicCompletion (maximalIdeal S) S
    ∃ (A : Type) (_ : CommRing A) (_ : IsRegularLocalRing A) (_ : Algebra R A)
      (_ : Module.Flat R A) (g : A →+* T), Function.Surjective g ∧
        g.comp (algebraMap R A) = (algebraMap S T).comp f := by
  let D := AdicCompletion (maximalIdeal R) R
  let T := AdicCompletion (maximalIdeal S) S
  have : IsRegularLocalRing D := regular_completion
  have : IsNoetherianRing T := completion_noetherian _
  obtain ⟨rat⟩ := ratMap_of_charZero_residue (R := R)
  have : CharZero (ResidueField D) := charZero_of_ratMap ((residue D).comp ((algebraMap R D).comp rat))
  obtain ⟨k, _, n, e, _⟩ := model_of_charZero_residue (R := D)
  let A := MvPowerSeries (Fin n) k
  obtain ⟨h,hh⟩ := completion_map_exists f _ _ (map_maximalIdeal_le f)
  have : IsLocalHom h := ((local_hom_TFAE h).out 2 0).mp (by
    rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hh, ← Ideal.map_map, AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_mono (map_maximalIdeal_le f))
  let v : A →+* T := h.comp e.symm.toRingHom
  have : IsLocalHom e.symm.toRingHom := IsLocalHom.of_surjective _ e.symm.surjective
  have : IsLocalHom v := RingHom.isLocalHom_comp _ _
  let K := T ⧸ maximalIdeal T
  let : Field K := Ideal.Quotient.field _
  let i : k →+* T := v.comp C
  let : Algebra k T := i.toAlgebra
  have : CharZero K := charZero_of_ratMap ((Ideal.Quotient.mk _).comp ((algebraMap S T).comp (f.comp rat)))
  have : CharZero k := ⟨fun m l he ↦ by
    apply (Nat.cast_injective (R := K))
    simpa using congrArg (algebraMap k K) he⟩
  have := formallySmooth_charZero k K
  obtain ⟨u,hu⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal T) (AlgHom.id k K)
  obtain ⟨g,gC,gv⟩ := extend_powerSeries_coeff k K n v u.toRingHom
    (RingHom.ext u.commutes) (fun j ↦ map_nonunit v (X j) (fun hx ↦
      not_isUnit_zero (M₀ := k) ((constantCoeff_X (R := k) j) ▸ hx.map (constantCoeff (R := k) (σ := Fin n)))))
  let B := MvPowerSeries (Fin n) K
  let φ : A →+* B := map (algebraMap k K)
  let ψ := φ.comp (e.toRingHom.comp (algebraMap R D))
  let : Algebra R B := ψ.toAlgebra
  have hfR : (algebraMap R D).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have hψ : ψ.Flat := (hfR.comp (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)).comp
    (flat_map_powerSeries_coeff k K n)
  have : Module.Flat R B := hψ
  have : IsRegularLocalRing B := mvPowerSeries_regular n
  have hs : Function.Surjective ((residue T).comp g) := fun x ↦
    ⟨C (R := K) x, (congrArg (residue T) (DFunLike.congr_fun gC x)).trans (DFunLike.congr_fun hu x)⟩
  obtain ⟨E, _, _, _, _, l, hl, hcomp⟩ := regular_presentation_of_residue_surjective g hs
  let δ := (AdicCompletion.ofAlgEquiv (maximalIdeal T)).symm
  let : Algebra R E := ((algebraMap B E).comp ψ).toAlgebra
  have : IsScalarTower R B E := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨E, _, inferInstance, _, Module.Flat.trans R B E, δ.toRingHom.comp l, δ.surjective.comp hl, ?_⟩
  apply RingHom.ext
  intro r
  change δ (l (algebraMap B E (ψ r))) = _
  rw [show l (algebraMap B E (ψ r)) = _ from DFunLike.congr_fun hcomp _]
  change δ (δ.symm (g (φ (e (algebraMap R D r))))) = _
  rw [δ.apply_symm_apply, show g (φ (e (algebraMap R D r))) = _ from DFunLike.congr_fun gv _]
  change h (e.symm (e (algebraMap R D r))) = _
  rw [e.symm_apply_apply]
  exact DFunLike.congr_fun hh r

private lemma height_bound_from_flat_extension_over_prime (k : ℕ∞) [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (f : R →+* S) (p : Ideal R) [p.IsPrime] (hp : p.map f ≠ ⊤)
    (A : Type) [CommRing A] [IsRegularLocalRing A] [Algebra R A] [Module.Flat R A]
    (g : A →+* AdicCompletion (maximalIdeal S) S)
    (hcomp : g.comp (algebraMap R A) = (algebraMap S _).comp f)
    (H : ∀ (q : Ideal A) [q.IsPrime], p.map (algebraMap R A) ≤ q → q.map g ≠ ⊤ → (q.map g).height ≤ q.height + k) :
    (p.map f).height ≤ p.height + k := by
  let T := AdicCompletion (IsLocalRing.maximalIdeal S) S
  have : IsNoetherianRing T := completion_noetherian _
  let I := p.map (algebraMap R A)
  let J := (p.map f).map (algebraMap S T)
  have hJ : J = I.map g := by
    simp only [I, J, T, Ideal.map_map, hcomp]
  have hproper : J ≤ IsLocalRing.maximalIdeal T :=
    (Ideal.map_mono (IsLocalRing.le_maximalIdeal hp)).trans (IsLocalRing.map_maximalIdeal_le _)
  have hI : I ≤ (IsLocalRing.maximalIdeal T).comap g :=
    Ideal.map_le_iff_le_comap.mp (hJ ▸ hproper)
  obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le hI
  have := hq.isPrime
  have hqproper := (Ideal.map_le_iff_le_comap.mpr hle).trans_lt
    (IsLocalRing.maximalIdeal.isMaximal T).lt_top
  calc
    (p.map f).height ≤ J.height := height_le_height_extension _
    _ ≤ (q.map g).height := hJ ▸ Ideal.height_mono (Ideal.map_mono hq.le)
    _ ≤ q.height + k := H q hq.le hqproper.ne
    _ = p.height + k := congrArg (· + k) (height_of_minimal_over_extension p hq)

private lemma height_bound_from_flat_extension_add (k : ℕ∞) [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (f : R →+* S) (p : Ideal R) [p.IsPrime] (hp : p.map f ≠ ⊤)
    (A : Type) [CommRing A] [IsRegularLocalRing A] [Algebra R A] [Module.Flat R A]
    (g : A →+* AdicCompletion (maximalIdeal S) S)
    (hcomp : g.comp (algebraMap R A) = (algebraMap S _).comp f)
    (H : ∀ (q : Ideal A) [q.IsPrime], q.map g ≠ ⊤ → (q.map g).height ≤ q.height + k) :
    (p.map f).height ≤ p.height + k := by
  exact height_bound_from_flat_extension_over_prime k f p hp A g hcomp fun q _ _ hq ↦ H q hq

private lemma height_bound_from_flat_extension [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (f : R →+* S) (p : Ideal R) [p.IsPrime] (hp : p.map f ≠ ⊤)
    (A : Type) [CommRing A] [IsRegularLocalRing A] [Algebra R A] [Module.Flat R A]
    (g : A →+* AdicCompletion (maximalIdeal S) S)
    (hcomp : g.comp (algebraMap R A) = (algebraMap S _).comp f)
    (H : ∀ (q : Ideal A) [q.IsPrime], q.map g ≠ ⊤ → (q.map g).height ≤ q.height) :
    (p.map f).height ≤ p.height := by
  simpa only [add_zero] using height_bound_from_flat_extension_add 0 f p hp A g hcomp (by simpa only [add_zero] using H)

private lemma residue_surj_of_retract {k : Type} [Field k] [IsLocalRing R] [IsLocalRing S]
    (c : k →+* R) (hc : Function.Surjective ((residue R).comp c))
    (i : R →+* S) (d : S →+* R) (hdi : d.comp i = RingHom.id R) :
    Function.Surjective ((residue S).comp (i.comp c)) := by
  have hd : Function.Surjective d := fun r ↦ ⟨i r, DFunLike.congr_fun hdi r⟩
  have := IsLocalHom.of_surjective d hd
  intro x
  obtain ⟨z,rfl⟩ := residue_surjective x
  obtain ⟨u,hu⟩ := hc (residue R (d z))
  refine ⟨u, ?_⟩
  change residue S (i (c u)) = residue S z
  apply sub_eq_zero.mp
  rw [← map_sub, residue_eq_zero_iff, ← maximalIdeal_comap d]
  change d (i (c u) - z) ∈ maximalIdeal R
  rw [map_sub, show d (i (c u)) = c u from DFunLike.congr_fun hdi _, ← residue_eq_zero_iff, map_sub]
  exact sub_eq_zero.mpr hu

private lemma residue_surj_completion {k : Type} [CommRing k] [IsLocalRing R] [IsNoetherianRing R]
    (c : k →+* R) (hc : Function.Surjective ((residue R).comp c)) :
    let T := AdicCompletion (maximalIdeal R) R
    Function.Surjective ((residue T).comp ((algebraMap R T).comp c)) := by
  let T := AdicCompletion (maximalIdeal R) R
  let f := algebraMap R T
  change Function.Surjective ((residue T).comp (f.comp c))
  intro x
  obtain ⟨z,rfl⟩ := (AdicCompletion.residueField_map_bijective R).surjective x
  obtain ⟨u,hu⟩ := hc z
  refine ⟨u, ?_⟩
  change residue T (f (c u)) = ResidueField.map f z
  rw [← ResidueField.map_residue, ← hu]
  rfl

/-- A coefficient field in the source suffices when the residue map is onto.
The target can be any Noetherian local ring. -/
lemma height_map_le_shared_residue_field [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (k : Type) [Field k] (c : k →+* R) (hc : Function.Surjective ((residue R).comp c))
    (f : R →+* S) (hf : Function.Surjective ((residue S).comp f))
    (p : Ideal R) [p.IsPrime] (hp : p.map f ≠ ⊤) : (p.map f).height ≤ p.height := by
  let T := AdicCompletion (maximalIdeal S) S
  obtain ⟨n,g,hg,hcomp⟩ := variables_completion_surjection f
    (maximalIdeal S) (maximalIdeal S).fg_of_isNoetherianRing hf
  let P := MvPolynomial (Fin n) R
  let E := AdicCompletion (MvPolynomial.idealOfVars (Fin n) R) P
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R
  have := mvPowerSeries_regular (R := R) n
  have : IsRegularLocalRing E := IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  have : Module.Flat R E := Module.Flat.trans R P E
  have : IsNoetherianRing T := completion_noetherian _
  apply height_bound_from_flat_extension f p hp E g hcomp
  intro q hq hproper
  apply surjective_height_bound_of_completion_model _ g hg q hproper
  let i := e.toRingHom.comp (MvPowerSeries.C : R →+* MvPowerSeries (Fin n) R)
  let d := MvPowerSeries.constantCoeff.comp e.symm.toRingHom
  have hdi : d.comp i = RingHom.id R := RingHom.ext fun x ↦ by
    change MvPowerSeries.constantCoeff (e.symm (e (MvPowerSeries.C x))) = x
    rw [e.symm_apply_apply, MvPowerSeries.constantCoeff_C]
  have hsur := residue_surj_of_retract c hc i d hdi
  have : IsRegularLocalRing (AdicCompletion (maximalIdeal E) E) := regular_completion
  exact powerSeriesModel_of_coefficient_field k _ (residue_surj_completion (R := E) _ hsur)

lemma height_map_le_charZero_residue [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    [CharZero (ResidueField R)] (f : R →+* S) [IsLocalHom f] (p : Ideal R) [p.IsPrime]
    (hp : p.map f ≠ ⊤) : (p.map f).height ≤ p.height := by
  obtain ⟨A, _, _, _, _, g, hg, hc⟩ := regular_factorization_charZero f
  have : IsNoetherianRing (AdicCompletion (maximalIdeal S) S) := completion_noetherian _
  apply height_bound_from_flat_extension f p hp A g hc
  intro q hq hproper
  let D := AdicCompletion (maximalIdeal A) A
  have : IsRegularLocalRing D := regular_completion
  obtain ⟨rat⟩ := ratMap_of_charZero_residue (R := R)
  have : CharZero (ResidueField D) := charZero_of_ratMap
    ((residue D).comp ((algebraMap A D).comp ((algebraMap R A).comp rat)))
  exact surjective_height_bound_of_completion_model model_of_charZero_residue g hg q hproper

open MvPowerSeries in
/-- The local-map bound in equal positive characteristic with perfect residue
fields, allowing infinitely generated field extensions. -/
lemma height_map_le_perfect_residues [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (l : ℕ) [Fact l.Prime] [CharP R l] [CharP (ResidueField R) l] [CharP (ResidueField S) l]
    [PerfectRing (ResidueField R) l] [PerfectRing (ResidueField S) l]
    (f : R →+* S) [IsLocalHom f] (p : Ideal R) [p.IsPrime] (hp : p.map f ≠ ⊤) :
    (p.map f).height ≤ p.height := by
  let D := AdicCompletion (maximalIdeal R) R
  let T := AdicCompletion (maximalIdeal S) S
  let k := ResidueField R
  let K := ResidueField S
  have : IsDomain R := regularLocal_isDomain
  have : IsRegularLocalRing D := regular_completion
  have : IsNoetherianRing T := completion_noetherian _
  have hn := (Fact.out : l.Prime).ne_zero
  have : CharP D l := CharP.of_ringHom_of_ne_zero (algebraMap R D) l hn
  have : CharP T l := CharP.of_ringHom_of_ne_zero ((algebraMap S T).comp f) l hn
  have : CharP (D ⧸ maximalIdeal D) l := CharP.of_ringHom_of_ne_zero
    ((Ideal.Quotient.mk _).comp (algebraMap R D)) l hn
  have : CharP (T ⧸ maximalIdeal T) l := CharP.of_ringHom_of_ne_zero
    ((Ideal.Quotient.mk _).comp ((algebraMap S T).comp f)) l hn
  let r := ResidueField.map (algebraMap R D)
  let s := RingEquiv.ofBijective (ResidueField.map (algebraMap S T)) (AdicCompletion.residueField_map_bijective S)
  obtain ⟨c,hc,_⟩ := perfect_coefficient_lift (R := D) l k r
  have hsur : Function.Surjective ((residue D).comp c) := hc ▸ (AdicCompletion.residueField_map_bijective R).surjective
  obtain ⟨n,⟨e⟩⟩ := powerSeriesEquiv_of_coefficient_field k c hsur
  let A := MvPowerSeries (Fin n) k
  obtain ⟨h,hh⟩ := completion_map_exists f _ _ (map_maximalIdeal_le f)
  have : IsLocalHom h := ((local_hom_TFAE h).out 2 0).mp (by
    rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hh, ← Ideal.map_map, AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_mono (map_maximalIdeal_le f))
  let v : A →+* T := h.comp e.symm.toRingHom
  have : IsLocalHom e.symm.toRingHom := IsLocalHom.of_surjective _ e.symm.surjective
  have : IsLocalHom v := RingHom.isLocalHom_comp _ _
  let i : k →+* T := v.comp C
  let α := s.symm.toRingHom.comp ((residue T).comp i)
  let : Algebra k K := α.toAlgebra
  obtain ⟨u,hu,_⟩ := perfect_coefficient_lift (R := T) l K s.toRingHom
  have he : u.comp α = i := by
    obtain ⟨w,_,hw⟩ := perfect_coefficient_lift (R := T) l k ((residue T).comp i)
    apply (hw _ ?_).trans (hw i rfl).symm
    apply RingHom.ext
    intro x
    exact (DFunLike.congr_fun hu (α x)).trans (s.apply_symm_apply _)
  obtain ⟨g,gC,gv⟩ := extend_powerSeries_coeff k K n v u he (fun j ↦ map_nonunit v (X j) (fun hx ↦
    not_isUnit_zero (M₀ := k) ((constantCoeff_X (R := k) j) ▸ hx.map (constantCoeff (R := k) (σ := Fin n)))))
  let B := MvPowerSeries (Fin n) K
  let φ : A →+* B := map (algebraMap k K)
  let ψ := φ.comp (e.toRingHom.comp (algebraMap R D))
  let : Algebra R B := ψ.toAlgebra
  have hfR : (algebraMap R D).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have hψ : ψ.Flat := (hfR.comp (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)).comp
    (flat_map_powerSeries_coeff k K n)
  have : Module.Flat R B := hψ
  have : IsRegularLocalRing B := mvPowerSeries_regular n
  apply height_bound_from_flat_extension f p hp B g
  · apply RingHom.ext
    intro x
    change g (φ (e (algebraMap R D x))) = _
    rw [show g (φ (e (algebraMap R D x))) = _ from DFunLike.congr_fun gv _]
    change h (e.symm (e (algebraMap R D x))) = _
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun hh x
  · intro q hq hproper
    have hcK : Function.Surjective ((residue K).comp (RingHom.id K)) := residue_surjective
    have hcB := residue_surj_of_retract (RingHom.id K) hcK (C : K →+* B) constantCoeff
      (RingHom.ext (fun x ↦ constantCoeff_C (σ := Fin n) x))
    apply height_map_le_shared_residue_field K C hcB g _ q hproper
    intro z
    obtain ⟨x,rfl⟩ := s.surjective z
    exact ⟨C (R := K) x, (congrArg (residue T) (DFunLike.congr_fun gC x)).trans (DFunLike.congr_fun hu x)⟩

/-- A minimal component of an extended prime whose contraction has residue
characteristic zero satisfies the height bound, even for a nonlocal map. -/
lemma component_height_charZero [IsRegularLocalRing R] [IsNoetherianRing S]
    (f : R →+* S) (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hq : q ∈ (p.map f).minimalPrimes) [CharZero (q.comap f).ResidueField] :
    q.height ≤ p.height := by
  let c := q.comap f
  let A := Localization.AtPrime c
  let B := Localization.AtPrime q
  let g := Localization.localRingHom c q f rfl
  have : IsLocalHom g := Localization.isLocalHom_localRingHom c q f rfl
  have : IsRegularLocalRing A := regularLocal_atPrime c
  have hle : p ≤ c := Ideal.map_le_iff_le_comap.mp hq.le
  have hdis : Disjoint (c.primeCompl : Set R) (p : Set R) :=
    Set.disjoint_left.mpr fun _ hr hp ↦ hr (hle hp)
  let P := p.map (algebraMap R A)
  have : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint c.primeCompl A p inferInstance hdis
  have he : P.map g = (p.map f).map (algebraMap S B) := by
    simp only [P, Ideal.map_map]
    exact congrArg (fun u ↦ p.map u) (RingHom.ext (Localization.localRingHom_to_map c q f rfl))
  have hr := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes B q (p.map f) hq
  rw [← he, IsLocalization.AtPrime.map_eq_maximalIdeal q B] at hr
  have hp := height_map_le_charZero_residue g P ((Ideal.le_radical.trans_lt
    (hr.trans_lt (maximalIdeal.isMaximal B).lt_top)).ne)
  have hex : (P.map g).height = (maximalIdeal B).height := by
    rw [(P.map g).height_eq_inf_minimalPrimes, ← Ideal.radical_minimalPrimes, hr,
      ← (maximalIdeal B).height_eq_inf_minimalPrimes]
  rw [hex, ← IsLocalization.height_under q.primeCompl,
    IsLocalization.AtPrime.under_maximalIdeal B q] at hp
  exact hp.trans (IsLocalization.height_map_of_disjoint c.primeCompl _ hdis).le

/-- Lift a specified field map across a regular presentation after completing its source. -/
lemma lift_field_presentation [IsLocalRing R] [IsNoetherianRing R]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    (l : ℕ) [Fact l.Prime] [CharP R l] (k : Type) [Field k] [CharP k l]
    (u : R →+* S) (hu : Function.Surjective u) (i : k →+* S) :
    let B := AdicCompletion (maximalIdeal R) R
    ∃ (v : B →+* S) (c : k →+* B), Function.Surjective v ∧ v.comp c = i := by
  let I := RingHom.ker u
  let B := AdicCompletion (maximalIdeal R) R
  let L := AdicCompletion I R
  let e := RingHom.quotientKerEquivOfSurjective hu
  let : Algebra (ZMod l) k := ZMod.algebra k l
  let : Algebra (ZMod l) R := ZMod.algebra R l
  have := formallySmooth_zmod_field l k
  let α : k →ₐ[ZMod l] R ⧸ I := { e.symm.toRingHom.comp i with
    commutes' := fun r ↦ DFunLike.congr_fun (Subsingleton.elim
      ((e.symm.toRingHom.comp i).comp (algebraMap (ZMod l) k)) (algebraMap (ZMod l) (R ⧸ I))) r }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq α
  have : IsLocalHom u := IsLocalHom.of_surjective u hu
  obtain ⟨t, ht⟩ := completion_map_exists u _ _ (map_maximalIdeal_le u)
  let d := (AdicCompletion.ofAlgEquiv (maximalIdeal S)).symm
  let v : B →+* S := d.toRingHom.comp t
  have hv : v.comp (algebraMap R B) = u := RingHom.ext fun x ↦
    (congrArg d (DFunLike.congr_fun ht x)).trans (d.apply_symm_apply _)
  have hI : I ≤ maximalIdeal R := le_maximalIdeal (RingHom.ker_ne_top u)
  obtain ⟨w, hw⟩ := completion_map_exists (RingHom.id R) I (maximalIdeal R) (by rwa [Ideal.map_id])
  let π : L →+* S := e.toRingHom.comp (AdicCompletion.evalOneₐ I).toRingHom
  have H : v.comp w = π := by
    apply completion_ext_into_local I I.fg_of_isNoetherianRing
    · ext1 x
      exact ((congrArg v (DFunLike.congr_fun hw x)).trans (DFunLike.congr_fun hv x))
    · rw [RingHom.comp_assoc, hw, ← RingHom.comp_assoc, hv, RingHom.comp_id]
      exact Ideal.map_le_iff_le_comap.mpr (fun x hx ↦ by
        change u x ∈ maximalIdeal S
        rw [show u x = 0 from hx]
        exact Ideal.zero_mem _)
  refine ⟨v, w.comp g.toRingHom, fun y ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hu y
    exact ⟨algebraMap R B x, DFunLike.congr_fun hv x⟩
  · ext1 x
    exact (DFunLike.congr_fun H (g x)).trans
      ((congrArg e (DFunLike.congr_fun hg x)).trans (e.apply_symm_apply _))

open MvPowerSeries in
/-- The height inequality for arbitrary local maps from regular local rings of prime
characteristic, allowing incompatible coefficient fields and inseparable residue extensions. -/
lemma height_map_le_charP [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (l : ℕ) [Fact l.Prime] [CharP R l] (f : R →+* S) [IsLocalHom f] (p : Ideal R)
    [p.IsPrime] (hp : p.map f ≠ ⊤) : (p.map f).height ≤ p.height := by
  let D := AdicCompletion (maximalIdeal R) R
  let T := AdicCompletion (maximalIdeal S) S
  have : IsDomain R := regularLocal_isDomain
  have : IsRegularLocalRing D := regular_completion
  have : IsNoetherianRing T := completion_noetherian _
  have hn := (Fact.out : l.Prime).ne_zero
  have : CharP D l := CharP.of_ringHom_of_ne_zero (algebraMap R D) l hn
  have : CharP T l := CharP.of_ringHom_of_ne_zero ((algebraMap S T).comp f) l hn
  obtain ⟨k, _, n, e, _⟩ := powerSeriesModel_of_charP (R := D) l
  let A := MvPowerSeries (Fin n) k
  obtain ⟨h,hh⟩ := completion_map_exists f _ _ (map_maximalIdeal_le f)
  have : IsLocalHom h := ((local_hom_TFAE h).out 2 0).mp (by
    rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hh, ← Ideal.map_map, AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_mono (map_maximalIdeal_le f))
  let v : A →+* T := h.comp e.symm.toRingHom
  have : IsLocalHom e.symm.toRingHom := IsLocalHom.of_surjective _ e.symm.surjective
  have : IsLocalHom v := RingHom.isLocalHom_comp _ _
  let i : k →+* T := v.comp C
  have : CharP k l := ⟨fun x ↦ by
    rw [← map_eq_zero_iff i i.injective, map_natCast, CharP.cast_eq_zero_iff T l]⟩
  obtain ⟨c, hc⟩ := coefficient_field_of_charP (R := T) l
  obtain ⟨s, _, hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal T).fg_of_isNoetherianRing
  let K := ResidueField T
  obtain ⟨u, hu⟩ := powerSeries_surjection_of_coefficients K c
    (fun z ↦ ⟨z, DFunLike.congr_fun hc z⟩) s hs
  let P := MvPowerSeries (Fin s.card) K
  have : IsRegularLocalRing P := mvPowerSeries_regular s.card
  have : CharP K l := CharP.of_ringHom_of_ne_zero ((residue T).comp ((algebraMap S T).comp f)) l hn
  have : CharP P l := CharP.of_ringHom_of_ne_zero (C : K →+* P) l hn
  let U := AdicCompletion (maximalIdeal P) P
  have : IsRegularLocalRing U := regular_completion
  obtain ⟨t, a, ht, ha⟩ := lift_field_presentation l k u hu i
  let : Algebra k U := a.toAlgebra
  obtain ⟨g,gC,gv⟩ := extend_powerSeries_coeff k U n v t ha (fun j ↦ map_nonunit v (X j) (fun hx ↦
    not_isUnit_zero (M₀ := k) ((constantCoeff_X (R := k) j) ▸ hx.map (constantCoeff (R := k) (σ := Fin n)))))
  let B := MvPowerSeries (Fin n) U
  let φ : A →+* B := map (algebraMap k U)
  let ψ := φ.comp (e.toRingHom.comp (algebraMap R D))
  let : Algebra R B := ψ.toAlgebra
  have hfR : (algebraMap R D).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have hψ : ψ.Flat := (hfR.comp (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)).comp
    (flat_map_powerSeries_coeff k U n)
  have : Module.Flat R B := hψ
  have : IsRegularLocalRing B := mvPowerSeries_regular n
  apply height_bound_from_flat_extension f p hp B g
  · ext1 x
    change g (φ (e (algebraMap R D x))) = _
    rw [show g (φ (e (algebraMap R D x))) = _ from DFunLike.congr_fun gv _]
    change h (e.symm (e (algebraMap R D x))) = _
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun hh x
  · have hg : Function.Surjective g := fun z ↦ by
      obtain ⟨w, rfl⟩ := ht z
      exact ⟨C w, DFunLike.congr_fun gC w⟩
    let E := AdicCompletion (maximalIdeal B) B
    have : IsRegularLocalRing E := regular_completion
    have : CharP E l := CharP.of_ringHom_of_ne_zero ((algebraMap B E).comp ψ) l hn
    exact fun q _ hq ↦ surjective_height_bound_of_completion_model (powerSeriesModel_of_charP l) g hg q hq

/-- Completing a flat coefficient extension with regular closed fiber gives a regular,
Noetherian local ring if a Noetherian coefficient ring covers that fiber. -/
lemma complete_flat_regular_fiber [IsRegularLocalRing R] (U : Type) [CommRing U]
    [Algebra R U] [Module.Flat R U]
    (K : Ideal U) (hK : (maximalIdeal R).map (algebraMap R U) = K) [IsRegularLocalRing (U ⧸ K)]
    (W : Type) [CommRing W] [IsNoetherianRing W] (c : W →+* U)
    (hc : Function.Surjective ((Ideal.Quotient.mk K).comp c)) :
    let B := AdicCompletion K U
    IsRegularLocalRing B ∧ Module.Flat R B ∧
      (maximalIdeal R).map (algebraMap R B) = K.map (algebraMap U B) := by
  let B := AdicCompletion K U
  let i := algebraMap U B
  let M := K.map i
  have hfg : K.FG := hK ▸ (maximalIdeal R).fg_of_isNoetherianRing.map _
  have : IsAdicComplete M B := AdicCompletion.isAdicComplete_self K hfg
  let π := (AdicCompletion.evalOneₐ K).toRingHom
  have hπ : Function.Surjective π := AdicCompletion.evalOneₐ_surjective K
  have hk : RingHom.ker π = M := AdicCompletion.ker_evalOneₐ_eq_map K hfg
  have : IsLocalHom π := ⟨fun x hx ↦ by
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hx
    obtain ⟨y,rfl⟩ := hπ v
    apply isUnit_of_mul_isUnit_left (y := y)
    apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
    apply (IsAdicComplete.le_jacobson_bot M)
    rw [← hk]
    change π (x*y-1) = 0
    rw [map_sub,map_mul,map_one,hv,sub_self]⟩
  have : IsLocalRing B := π.domain_isLocalRing
  have hproper : M ≠ ⊤ := hk ▸ RingHom.ker_ne_top π
  obtain ⟨n,g,hg,_⟩ := variables_completion_surjection c K hfg hc
  have := isNoetherianRing_of_ringEquiv (MvPowerSeries (Fin n) W)
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) W).toRingEquiv
  have : IsNoetherianRing B := isNoetherianRing_of_surjective _ _ g hg
  let f := algebraMap R B
  have he : (maximalIdeal R).map f = M := by
    change (maximalIdeal R).map (algebraMap R B) = M
    rw [IsScalarTower.algebraMap_eq R U B, ← Ideal.map_map,hK]
  have hf : f.Flat := by
    apply flat_of_flat_quotients f _ M he.le hproper
    intro n
    let m := maximalIdeal R
    let a := quotientPowerMap (algebraMap R U) m n
    let e := Ideal.quotEquivOfEq (congrArg (· ^ n) hK)
    let b := quotientPowerMap i K n
    have H : (b.comp (e.toRingHom.comp a)).Flat :=
      ((flat_quotientPowerMap _ (RingHom.flat_algebraMap_iff.mpr inferInstance) _ _).comp
        (RingHom.Flat.of_bijective e.bijective)).comp
        (RingHom.Flat.of_bijective (completion_quotient_bijective K hfg n))
    convert H using 1
    apply RingHom.ext
    intro x
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (IsScalarTower.algebraMap_apply R U B r)
  have : Module.Flat R B := RingHom.flat_algebraMap_iff.mp hf
  have : IsLocalHom f := ((local_hom_TFAE f).out 2 0).mp (he.le.trans (le_maximalIdeal hproper))
  let e := (Ideal.quotEquivOfEq (he.trans hk.symm)).trans (RingHom.quotientKerEquivOfSurjective hπ)
  have := IsRegularLocalRing.of_ringEquiv e.symm
  exact ⟨regular_of_regular_closedFiber (R := R),inferInstance,he⟩

/-- Completing a flat coefficient extension with field closed fiber gives a regular,
Noetherian local ring if a Noetherian coefficient ring covers that fiber. -/
lemma complete_flat_coefficients [IsRegularLocalRing R] (U : Type) [CommRing U]
    [Algebra R U] [Module.Flat R U]
    (K : Ideal U) (hK : (maximalIdeal R).map (algebraMap R U) = K) [K.IsMaximal]
    (W : Type) [CommRing W] [IsNoetherianRing W] (c : W →+* U)
    (hc : Function.Surjective ((Ideal.Quotient.mk K).comp c)) :
    let B := AdicCompletion K U
    IsRegularLocalRing B ∧ Module.Flat R B ∧
      (maximalIdeal R).map (algebraMap R B) = K.map (algebraMap U B) := by
  let : Field (U ⧸ K) := Ideal.Quotient.field _
  exact complete_flat_regular_fiber U K hK W c hc
open scoped TensorProduct in
/-- Extend coefficients over a base covering the source residue field.
The target coefficient ring may have an infinitely generated residue field. -/
lemma tensor_coefficient_extension [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] (f : R →+* S) [IsLocalHom f]
    (p : ℕ) (hp : (p : R) ∈ maximalIdeal R)
    (C : Type) [CommRing C] [Algebra C R]
    (hprime : Function.Surjective ((residue R).comp (algebraMap C R)))
    (W : Type) [CommRing W] [IsNoetherianRing W] [IsLocalRing W] [Algebra C W] [Module.Flat C W]
    (hmW : maximalIdeal W = Ideal.span {(p : W)}) (c : W →+* S)
    (hcomp : c.comp (algebraMap C W) = f.comp (algebraMap C R))
    (hc : Function.Surjective ((residue S).comp c)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra R B)
      (_ : Module.Flat R B) (h : B →+* S) (_ : IsLocalHom h),
      Function.Surjective ((residue S).comp h) ∧ h.comp (algebraMap R B) = f ∧
        (maximalIdeal R).map (algebraMap R B) = maximalIdeal B := by
  let U := R ⊗[C] W
  let i := algebraMap R U
  let j : W →+* U := Algebra.TensorProduct.includeRight.toRingHom
  let := (f.comp (algebraMap C R)).toAlgebra
  let f' : R →ₐ[C] S := { f with commutes' := fun _ ↦ rfl }
  let c' : W →ₐ[C] S := { c with commutes' := DFunLike.congr_fun hcomp }
  let F : U →+* S := (Algebra.TensorProduct.lift f' c' (fun _ _ ↦ .all _ _)).toRingHom
  have hFi : F.comp i = f := RingHom.ext fun x ↦ by simp [F,i,U,f']
  have hFj : F.comp j = c := RingHom.ext fun x ↦ by simp [F,j,U,c']
  let K := (maximalIdeal R).map i
  let z := Ideal.Quotient.mk K
  let a := z.comp i
  let b := z.comp j
  have ha (x : R) : ∃ n : C, a x = b (algebraMap C W n) := by
    obtain ⟨n,hn⟩ := hprime (residue R x)
    refine ⟨n, ?_⟩
    have he : a (algebraMap C R n) = b (algebraMap C W n) :=
      congrArg z ((IsScalarTower.algebraMap_apply C R U n).symm.trans
        (Algebra.TensorProduct.includeRight.commutes n).symm)
    rw [← he, ← sub_eq_zero, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_map_of_mem i
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hn.symm
  have hb : Function.Surjective b := by
    intro t
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective t
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul r w =>
      obtain ⟨n,hn⟩ := ha r
      refine ⟨algebraMap C W n * w,?_⟩
      rw [map_mul,← hn]
      change z (i r) * z (j w) = _
      rw [← map_mul]
      simp [i,j,U,z, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy =>
      obtain ⟨v,hv⟩ := hx
      obtain ⟨w,hw⟩ := hy
      exact ⟨v+w, by rw [map_add,hv,hw,map_add]⟩
  have hFK : K.map F ≤ maximalIdeal S := by
    change ((maximalIdeal R).map i).map F ≤ _
    rw [Ideal.map_map,hFi]
    exact map_maximalIdeal_le f
  have hK : K ≠ ⊤ := fun e ↦ (maximalIdeal.isMaximal S).ne_top
    (top_unique (by rwa [e,Ideal.map_top] at hFK))
  have : Nontrivial (U ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr hK
  have hpK : (p : U) ∈ K := map_natCast i p ▸ Ideal.mem_map_of_mem i hp
  have hbw : maximalIdeal W ≤ RingHom.ker b := by
    rw [hmW,Ideal.span_singleton_le_iff_mem]
    change z (j (p : W)) = 0
    rw [map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpK
  let k : ResidueField W →+* U ⧸ K := Ideal.Quotient.lift _ b hbw
  have hk : Function.Surjective k := fun x ↦ by obtain ⟨w,rfl⟩ := hb x; exact ⟨residue W w,rfl⟩
  have : K.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    ((RingEquiv.ofBijective k ⟨k.injective,hk⟩).symm.toMulEquiv.isField (Field.toIsField (ResidueField W)))
  let B := AdicCompletion K U
  obtain ⟨reg,flat,he⟩ := complete_flat_coefficients U K rfl W j hb
  let v := algebraMap U B
  have hfg : K.FG := (maximalIdeal R).fg_of_isNoetherianRing.map _
  have : (K.map v).IsMaximal := AdicCompletion.isMaximal_map_of_le K K le_rfl hfg
  have he' : (maximalIdeal R).map (algebraMap R B) = maximalIdeal B := he.trans (eq_maximalIdeal inferInstance)
  obtain ⟨g,hg⟩ := completion_map_exists F K _ hFK
  let d := (AdicCompletion.ofAlgEquiv (maximalIdeal S)).symm
  let h := d.toRingHom.comp g
  have hv : h.comp v = F := RingHom.ext fun x ↦
    (congrArg d (DFunLike.congr_fun hg x)).trans (d.apply_symm_apply _)
  have hh : h.comp (algebraMap R B) = f := by
    rw [IsScalarTower.algebraMap_eq R U B,← RingHom.comp_assoc,hv,hFi]
  have : IsLocalHom h := ((local_hom_TFAE h).out 2 0).mp (by
    rw [← he',Ideal.map_map,hh]; exact map_maximalIdeal_le f)
  refine ⟨B,_,reg,_,flat,h,inferInstance,?_,hh,he'⟩
  intro x
  obtain ⟨w,rfl⟩ := hc x
  exact ⟨v (j w),congrArg (residue S) ((DFunLike.congr_fun hv _).trans (DFunLike.congr_fun hFj _))⟩
lemma formallySmooth_perfect_base (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Field k]
    [CharP K p] [PerfectRing K p] [Algebra K k] : Algebra.FormallySmooth K k := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  by_cases hI1 : I = ⊤
  · have hB : Subsingleton B := by
      have h : (⊥ : Ideal B) = ⊤ := by rw [← hI, hI1, Ideal.top_pow]
      have h1 : (1 : B) ∈ (⊥ : Ideal B) := h ▸ Submodule.mem_top
      exact subsingleton_of_zero_eq_one (Ideal.mem_bot.mp h1).symm
    have hQ : Subsingleton (B ⧸ I) := ⟨fun x y ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Subsingleton.elim x y]⟩
    exact ⟨{ toFun := fun _ ↦ 0
             map_one' := Subsingleton.elim _ _
             map_mul' := fun _ _ ↦ Subsingleton.elim _ _
             map_zero' := rfl
             map_add' := fun _ _ ↦ Subsingleton.elim _ _
             commutes' := fun _ ↦ Subsingleton.elim _ _ }, AlgHom.ext fun x ↦ Subsingleton.elim _ _⟩
  · have hntB : Nontrivial B :=
      ⟨⟨0, 1, fun h ↦ hI1 ((Ideal.eq_top_iff_one I).mpr (h ▸ I.zero_mem))⟩⟩
    have : CharP B p := charP_of_injective_algebraMap (algebraMap K B).injective p
    obtain ⟨g, hg⟩ := field_lift_square_zero p k B I hI hI1 f.toRingHom
    refine ⟨{ g with commutes' := fun r ↦ ?_ }, AlgHom.ext fun x ↦ DFunLike.congr_fun hg x⟩
    obtain ⟨y,hy⟩ := (frobeniusEquiv K p).surjective r
    change y^p = r at hy
    let a := g (algebraMap K k y)
    let b := algebraMap K B y
    have hab : a-b ∈ I := Ideal.Quotient.eq.mp
      ((DFunLike.congr_fun hg (algebraMap K k y)).trans (f.commutes y))
    have hz : (a-b)^2 = 0 := Ideal.mem_bot.mp (hI ▸ Ideal.pow_mem_pow hab 2)
    have hpow : (a-b)^p = 0 := by
      obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
      rw [hn,pow_add,hz,zero_mul]
    rw [sub_pow_char,sub_eq_zero] at hpow
    change g (algebraMap K k r) = algebraMap K B r
    rw [← hy,map_pow,map_pow,map_pow]
    exact hpow

lemma witt_coefficients [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p] :
    ∃ c : WittVector p (ResidueField R) →+* R,
      (residue R).comp c = WittVector.constantCoeff := by
  let k := ResidueField R
  let V := WittVector p k
  have hp : Irreducible (p : V) := WittVector.irreducible p
  have hm : maximalIdeal V = Ideal.span {(p : V)} := hp.maximalIdeal_eq
  have : CharZero V := by
    obtain ⟨d,hd⟩ := CharP.exists V
    rcases CharP.char_is_prime_or_zero V d with hd' | rfl
    · have h0 := congrArg (WittVector.constantCoeff : V →+* k) (CharP.cast_eq_zero V d)
      rw [map_natCast,map_zero,CharP.cast_eq_zero_iff k p] at h0
      rcases (Nat.dvd_prime hd').mp h0 with e | e
      · exact False.elim ((Fact.out : p.Prime).ne_one e)
      · exact False.elim (hp.ne_zero (e ▸ CharP.cast_eq_zero V d))
    · exact CharP.charP_to_charZero _
  let e := (Ideal.quotEquivOfEq hm).trans WittVector.quotientPEquiv
  have hpR : (p : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_natCast]; exact CharP.cast_eq_zero _ p
  obtain ⟨c,hc⟩ := lift_unramified_coefficients p hm _ hpR e.toRingHom
  exact ⟨c,hc.trans (RingHom.ext fun x ↦ WittVector.quotientPEquiv_mk x)⟩

lemma coefficient_extension_perfect_complete [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [IsNoetherianRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p]
    [CharP (ResidueField S) p] [PerfectRing (ResidueField S) p]
    (f : R →+* S) [IsLocalHom f] :
    ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra R B)
      (_ : Module.Flat R B) (h : B →+* S) (_ : IsLocalHom h),
      Function.Surjective ((residue S).comp h) ∧ h.comp (algebraMap R B) = f ∧
        (maximalIdeal R).map (algebraMap R B) = maximalIdeal B := by
  let k := ResidueField R
  let L := ResidueField S
  let V := WittVector p k
  let W := WittVector p L
  let i := ResidueField.map f
  let u : V →+* W := WittVector.map i
  let I := Ideal.span {(p : V)}
  let J := Ideal.span {(p : W)}
  have hmW : maximalIdeal W = J := (WittVector.irreducible (k := L) p).maximalIdeal_eq
  have hIJ : I.map u = J := by rw [show I = Ideal.span {(p : V)} from rfl, Ideal.map_span,Set.image_singleton,map_natCast]
  let e : V ⧸ I ≃+* k := WittVector.quotientPEquiv
  let d : W ⧸ I.map u ≃+* L := (Ideal.quotEquivOfEq hIJ).trans WittVector.quotientPEquiv
  let := i.toAlgebra
  have hi : i.FormallySmooth := formallySmooth_perfect_base p k L
  let F := Ideal.quotientMap (I.map u) u Ideal.le_comap_map
  have he : F = d.symm.toRingHom.comp (i.comp e.toRingHom) := RingHom.ext fun x ↦ by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply d.injective
    change _ = d (d.symm _)
    rw [d.apply_symm_apply]
    rfl
  have hF : F.FormallySmooth := he ▸ ((RingHom.FormallySmooth.of_bijective e.bijective).comp hi).comp
    (.of_bijective d.symm.bijective)
  obtain ⟨c,hc⟩ := witt_coefficients (R := R) p
  let := c.toAlgebra
  let := u.toAlgebra
  have : Module.IsTorsionFree V W := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (WittVector.map_injective i i.injective)
  have hflat : u.Flat := (inferInstance : Module.Flat V W)
  let a := f.comp c
  have hpR : (p : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_natCast]; exact CharP.cast_eq_zero _ p
  have hpS : (p : S) ∈ maximalIdeal S := by
    rw [← residue_eq_zero_iff,map_natCast]; exact CharP.cast_eq_zero _ p
  have hle : I.map a ≤ maximalIdeal S := by
    rw [show I = Ideal.span {(p : V)} from rfl, Ideal.map_span,Set.image_singleton,map_natCast,Ideal.span_singleton_le_iff_mem]; exact hpS
  have hg : (WittVector.constantCoeff : W →+* L).comp u = (residue S).comp a := by
    apply RingHom.ext
    intro x
    exact (congrArg i (DFunLike.congr_fun hc x).symm).trans (ResidueField.map_residue f _)
  obtain ⟨b,hb,hb'⟩ := adic_lift_of_flat_smooth_fiber u hflat I hF a _ hle _ hg
  exact tensor_coefficient_extension f p hpR V (hc ▸ WittVector.constantCoeff_surjective p) W
    hmW b hb (hb' ▸ WittVector.constantCoeff_surjective p)
lemma intersection_height_unramified [IsRegularLocalRing R] (l : ℕ) [Fact l.Prime]
    (h1 : (l : R) ∈ maximalIdeal R) (h2 : (l : R) ∉ maximalIdeal R ^ 2)
    (a p : Ideal R) [a.IsPrime] [p.IsPrime] {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    b.height ≤ a.height + p.height := by
  let D := AdicCompletion (maximalIdeal R) R
  have : IsRegularLocalRing D := regular_completion
  obtain ⟨hd1,hd2⟩ := unramified_ascends (S := D) AdicCompletion.maximalIdeal_eq_map.symm l h1 h2
  obtain ⟨V,_,_,_,n,⟨e⟩⟩ := unramified_DVR_model l hd1 hd2
  obtain ⟨A,P,B,hA,hP,H,ea,ep,eb⟩ := lift_intersection_component (S := D) a p hb
  have : A.IsPrime := hA
  have : P.IsPrime := hP
  have h : B.map e ∈ (A.map e ⊔ P.map e).minimalPrimes := by
    change B.map e.toRingHom ∈ (A.map e.toRingHom ⊔ P.map e.toRingHom).minimalPrimes
    rw [← Ideal.map_sup, Ideal.minimalPrimes_map_of_surjective e.surjective,
      (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective, sup_bot_eq]
    exact ⟨B,H,rfl⟩
  rw [← eb,← ea,← ep]
  simpa only [RingEquiv.height_map] using intersection_height_DVR_series V n (A.map e) (P.map e) h

lemma surjective_height_unramified [IsRegularLocalRing R] [IsNoetherianRing S]
    (l : ℕ) [Fact l.Prime] (h1 : (l : R) ∈ maximalIdeal R) (h2 : (l : R) ∉ maximalIdeal R ^ 2)
    (g : R →+* S) (hg : Function.Surjective g) (p : Ideal R) [p.IsPrime] (hp : p.map g ≠ ⊤) :
    (p.map g).height ≤ p.height := by
  obtain ⟨q,hq⟩ := Ideal.nonempty_minimalPrimes hp
  exact (Ideal.height_mono hq.le).trans (surjective_component_height g hg p hq fun a _ hb ↦
    intersection_height_unramified l h1 h2 a p hb)

lemma height_unramified_residue_surjective [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (l : ℕ) [Fact l.Prime] (h1 : (l : R) ∈ maximalIdeal R) (h2 : (l : R) ∉ maximalIdeal R ^ 2)
    (f : R →+* S) (hf : Function.Surjective ((residue S).comp f))
    (p : Ideal R) [p.IsPrime] (hp : p.map f ≠ ⊤) : (p.map f).height ≤ p.height := by
  obtain ⟨n,g,hg,hcomp⟩ := variables_completion_surjection f
    (maximalIdeal S) (maximalIdeal S).fg_of_isNoetherianRing hf
  let P := MvPolynomial (Fin n) R
  let E := AdicCompletion (MvPolynomial.idealOfVars (Fin n) R) P
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R
  have := mvPowerSeries_regular (R := R) n
  have : IsRegularLocalRing E := IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  have : Module.Flat R E := Module.Flat.trans R P E
  let d := MvPowerSeries.constantCoeff.comp e.symm.toRingHom
  have hd : Function.Surjective d := fun r ↦ ⟨e (MvPowerSeries.C r), by simp [d]⟩
  have : IsLocalHom d := IsLocalHom.of_surjective d hd
  have he1 : (l : E) ∈ maximalIdeal E := by
    rw [← maximalIdeal_comap d]; change d (l : E) ∈ maximalIdeal R; rwa [map_natCast]
  have he2 : (l : E) ∉ maximalIdeal E ^ 2 := fun h ↦ h2 (by
    have H := Ideal.mem_map_of_mem d h
    rwa [Ideal.map_pow,map_maximalIdeal_of_surjective d hd,map_natCast] at H)
  have := completion_noetherian (maximalIdeal S)
  exact height_bound_from_flat_extension f p hp E g hcomp fun q _ hq ↦ surjective_height_unramified l he1 he2 g hg q hq
private lemma perfect_residue_completion [IsNoetherianRing R] [IsLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p] :
    let D := AdicCompletion (maximalIdeal R) R
    CharP (ResidueField D) p ∧ PerfectRing (ResidueField D) p := by
  let D := AdicCompletion (maximalIdeal R) R
  let k := ResidueField R
  let K := ResidueField D
  let e : k ≃+* K := RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective R)
  have hc : CharP K p := CharP.of_ringHom_of_ne_zero e.toRingHom p (Fact.out : p.Prime).ne_zero
  refine ⟨hc,⟨?_,?_⟩⟩
  · exact (frobenius K p).injective
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨z,hz⟩ := (frobeniusEquiv k p).surjective x
    exact ⟨e z, (map_pow e z p).symm.trans (congrArg e hz)⟩

/-- A weakly unramified coefficient extension for local maps with perfect residue fields.
No finiteness of the field extension is required. -/
lemma coefficient_extension_perfect [IsRegularLocalRing R] [IsLocalRing S] [IsNoetherianRing S]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p]
    [CharP (ResidueField S) p] [PerfectRing (ResidueField S) p]
    (f : R →+* S) [IsLocalHom f] :
    let T := AdicCompletion (maximalIdeal S) S
    ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra R B)
      (_ : Module.Flat R B) (h : B →+* T) (_ : IsLocalHom h),
      Function.Surjective ((residue T).comp h) ∧ h.comp (algebraMap R B) = (algebraMap S T).comp f ∧
        (maximalIdeal R).map (algebraMap R B) = maximalIdeal B := by
  let D := AdicCompletion (maximalIdeal R) R
  let T := AdicCompletion (maximalIdeal S) S
  have : IsRegularLocalRing D := regular_completion
  have : IsNoetherianRing T := completion_noetherian _
  obtain ⟨hd,hD⟩ := perfect_residue_completion (R := R) p
  obtain ⟨ht,hT⟩ := perfect_residue_completion (R := S) p
  obtain ⟨g,hg⟩ := completion_map_exists f _ _ (map_maximalIdeal_le f)
  have : IsLocalHom g := ((local_hom_TFAE g).out 2 0).mp (by
    rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hg, ← Ideal.map_map, AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_mono (map_maximalIdeal_le f))
  obtain ⟨B,_,_,_,_,h,_,hs,hh,hm⟩ := coefficient_extension_perfect_complete p g
  let : Algebra R B := ((algebraMap D B).comp (algebraMap R D)).toAlgebra
  have : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨B,_,inferInstance,_,Module.Flat.trans R D B,h,inferInstance,hs,?_,?_⟩
  · rw [IsScalarTower.algebraMap_eq R D B,← RingHom.comp_assoc,hh,hg]
  · rw [IsScalarTower.algebraMap_eq R D B,← Ideal.map_map,← AdicCompletion.maximalIdeal_eq_map,hm]

lemma height_unramified_perfect_residues [IsRegularLocalRing R] [IsLocalRing S] [IsNoetherianRing S]
    (l : ℕ) [Fact l.Prime] [CharP (ResidueField R) l] [PerfectRing (ResidueField R) l]
    [CharP (ResidueField S) l] [PerfectRing (ResidueField S) l]
    (h2 : (l : R) ∉ maximalIdeal R ^ 2)
    (f : R →+* S) [IsLocalHom f] (p : Ideal R) [p.IsPrime] (hp : p.map f ≠ ⊤) :
    (p.map f).height ≤ p.height := by
  obtain ⟨B,_,_,_,_,h,_,hs,hh,hm⟩ := coefficient_extension_perfect l f
  have h1 : (l : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_natCast]; exact CharP.cast_eq_zero _ l
  obtain ⟨hb1,hb2⟩ := unramified_ascends hm l h1 h2
  have := completion_noetherian (maximalIdeal S)
  exact height_bound_from_flat_extension f p hp B h hh fun q _ hq ↦
    height_unramified_residue_surjective l hb1 hb2 h hs q hq

lemma witt_hypersurface_presentation [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p] :
    let V := WittVector p (ResidueField R)
    ∃ (n : ℕ) (g : MvPowerSeries (Fin n) V →+* R), Function.Surjective g ∧
      ∃ (x : MvPowerSeries (Fin n) V), x ∉ maximalIdeal (MvPowerSeries (Fin n) V) ^ 2 ∧
        RingHom.ker g = Ideal.span {x} := by
  let V := WittVector p (ResidueField R)
  obtain ⟨c,hc⟩ := witt_coefficients (R := R) p
  obtain ⟨s,hs,hm⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  obtain ⟨g,hg⟩ := powerSeries_surjection_of_coefficients V c (hc ▸ WittVector.constantCoeff_surjective p) s hm
  have : IsRegularLocalRing (MvPowerSeries (Fin s.card) V) := mvPowerSeries_regular s.card
  refine ⟨s.card,g,hg,kernel_parameter_of_codimension_one g hg ?_⟩
  rw [dimension_series_regular, IsPrincipalIdealRing.ringKrullDim_eq_one V (IsDiscreteValuationRing.not_isField V),
    hs, IsRegularLocalRing.spanFinrank_maximalIdeal,add_comm]

lemma intersection_height_perfect_residue_upper [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (l : ℕ) [Fact l.Prime] [CharP (ResidueField R) l] [PerfectRing (ResidueField R) l]
    (a p : Ideal R) [a.IsPrime] [p.IsPrime] {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    b.height ≤ a.height + p.height + 1 := by
  obtain ⟨n,g,hg,x,hx,hk⟩ := witt_hypersurface_presentation (R := R) l
  exact intersection_height_hypersurface_upper _ n g hg x (fun e ↦ hx (e ▸ Ideal.zero_mem _)) hk a p hb

/-- Cutting by the residue characteristic in an unramified source settles a
vertical input prime, or any input prime when the target has that characteristic. -/
lemma height_unramified_special_fiber [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (l : ℕ) [Fact l.Prime] (hl : (l : R) ∈ maximalIdeal R) (h2 : (l : R) ∉ maximalIdeal R ^ 2)
    (f : R →+* S) [IsLocalHom f] (p : Ideal R) [p.IsPrime]
    (hv : (l : R) ∈ p ∨ (l : S) = 0) : (p.map f).height ≤ p.height := by
  let I := Ideal.span {(l : R)}
  let J := Ideal.span {(l : S)}
  let r := Ideal.Quotient.mk I
  let s := Ideal.Quotient.mk J
  have hr : Function.Surjective r := Ideal.Quotient.mk_surjective
  have hs : Function.Surjective s := Ideal.Quotient.mk_surjective
  have hI : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hl
  have hIJ : I.map f = J := by rw [show I = _ from rfl,Ideal.map_span,Set.image_singleton,map_natCast]
  have hJ : J ≤ maximalIdeal S := hIJ ▸ (Ideal.map_mono hI).trans (map_maximalIdeal_le f)
  have : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr (hJ.trans_lt (maximalIdeal.isMaximal S).lt_top).ne
  have : IsLocalRing (S ⧸ J) := .of_surjective' s hs
  obtain ⟨reg,_⟩ := regular_quotient_parameter hl h2
  have hh : (l : R ⧸ I) = 0 := (map_natCast r l) ▸ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have : CharP (R ⧸ I) l := by
    obtain ⟨d,hd⟩ := CharP.exists (R ⧸ I)
    rcases (Nat.dvd_prime (Fact.out : l.Prime)).mp ((CharP.cast_eq_zero_iff _ d l).mp hh) with e | e
    · exact False.elim (one_ne_zero (show (1 : R ⧸ I) = 0 by simpa [e] using CharP.cast_eq_zero (R ⧸ I) d))
    · exact e ▸ hd
  let g := Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hIJ.le)
  have hg : g.comp r = s.comp f := rfl
  have : IsLocalHom s := IsLocalHom.of_surjective s hs
  have : IsLocalHom g := ((local_hom_TFAE g).out 2 0).mp (by
    rw [← map_maximalIdeal_of_surjective r hr,Ideal.map_map,hg,← Ideal.map_map]
    exact (Ideal.map_mono (map_maximalIdeal_le f)).trans (map_maximalIdeal_le s))
  have : IsDomain R := regularLocal_isDomain
  have hnr : (l : R) ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero (fun e ↦ h2 (e ▸ Ideal.zero_mem _))
  have special (q : Ideal R) [q.IsPrime] (hle : I ≤ q) :
      ((q.map f).map s).height ≤ (q.map r).height ∧ (q.map r).height + 1 ≤ q.height := by
    have := Ideal.isPrime_map_quotientMk_of_isPrime hle
    have hn : (q.map r).map g ≠ ⊤ := ((Ideal.map_mono (le_maximalIdeal ‹(q.map r).IsPrime›.ne_top)).trans
      (map_maximalIdeal_le g) |>.trans_lt (maximalIdeal.isMaximal _).lt_top).ne
    refine ⟨?_,?_⟩
    · rw [Ideal.map_map,← hg,← Ideal.map_map]
      exact height_map_le_charP l g _ hn
    · have h := height_drop_regular r hr hnr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)) (q.map r)
      rwa [Ideal.comap_map_mk hle] at h
  rcases hv with hv | hv
  · have hIp := (Ideal.span_singleton_le_iff_mem p).mpr hv
    have hJp : J ≤ p.map f := hIJ ▸ Ideal.map_mono hIp
    obtain ⟨h,d⟩ := special p hIp
    have hproper : (p.map f).map s ≠ ⊤ :=
      ((Ideal.map_mono ((Ideal.map_mono (le_maximalIdeal ‹p.IsPrime›.ne_top)).trans (map_maximalIdeal_le f))).trans
        (map_maximalIdeal_le s) |>.trans_lt (maximalIdeal.isMaximal _).lt_top).ne
    obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hproper)
    obtain ⟨b,hb,hle,he⟩ := Ideal.exists_isPrime_height_eq hn.symm
    have H := Ideal.height_le_height_add_spanFinrank_of_le (I := J) (p := b.comap s)
      (by intro x hx; change s x ∈ b; rw [show s x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact b.zero_mem)
    rw [Ideal.map_comap_of_surjective _ hs,he,hn] at H
    have h1 : J.spanFinrank ≤ 1 := by simpa [J] using Submodule.spanFinrank_span_le_ncard_of_finite (R := S) (Set.finite_singleton (l:S))
    exact ((Ideal.height_mono (Ideal.map_le_iff_le_comap.mp hle)).trans H).trans
      ((add_le_add h (by exact_mod_cast h1)).trans d)
  · obtain ⟨q,hq,_⟩ := Ideal.exists_minimalPrimes_le (sup_le (le_maximalIdeal ‹p.IsPrime›.ne_top) hI)
    have := hq.isPrime
    obtain ⟨h,d⟩ := special q (le_sup_right.trans hq.le)
    have eqJ : J = ⊥ := by simp [J,hv]
    have eqh : (q.map f).height = ((q.map f).map s).height := by
      have hinj : Function.Injective s := (RingHom.injective_iff_ker_eq_bot _).mpr ((Ideal.mk_ker).trans eqJ)
      exact (RingEquiv.height_map (RingEquiv.ofBijective s ⟨hinj,hs⟩) _).symm
    have h1 : I.spanFinrank ≤ 1 := by simpa [I] using Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton (l:R))
    apply (Ideal.height_mono (Ideal.map_mono (le_sup_left.trans hq.le : p ≤ q))).trans
    rw [eqh]
    apply h.trans
    apply (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
    exact (d.trans (height_component_le_add_equations p I hq)).trans (add_le_add_right (show (I.spanFinrank : ℕ∞) ≤ 1 by exact_mod_cast h1) _)

lemma height_unramified_finite_residue [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (l : ℕ) [Fact l.Prime] (h1 : (l : R) ∈ maximalIdeal R) (h2 : (l : R) ∉ maximalIdeal R ^ 2)
    (f : R →+* S) [IsLocalHom f] (hf : FiniteResidueGenerators f)
    (p : Ideal R) [p.IsPrime] (hp : p.map f ≠ ⊤) : (p.map f).height ≤ p.height := by
  let T := AdicCompletion (maximalIdeal S) S
  have : IsNoetherianRing T := completion_noetherian _
  obtain ⟨B,_,_,_,_,h,_,hc,hs,hu⟩ := coefficient_cover_finite_residue f hf
  let v := (algebraMap S T).comp h
  obtain ⟨hb1,hb2⟩ := hu l h1 h2
  exact height_bound_from_flat_extension f p hp B v (by rw [show v = _ from rfl,RingHom.comp_assoc,hc])
    fun q _ hq ↦ height_unramified_residue_surjective l hb1 hb2 v (residue_surj_completion h hs) q hq

open scoped TensorProduct in
private lemma graph_tensor_factor [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] (f : R →+* S) [IsLocalHom f]
    (p : ℕ) (hp : (p : R) ∈ maximalIdeal R)
    (V : Type) [CommRing V] [IsLocalRing V] [Algebra V R] [IsLocalHom (algebraMap V R)]
    (hmV : maximalIdeal V = Ideal.span {(p : V)})
    (hprime : Function.Surjective ((residue R).comp (algebraMap V R)))
    (W : Type) [CommRing W] [IsNoetherianRing W] [Algebra V W] [Module.Flat V W]
    [IsRegularLocalRing (W ⧸ Ideal.span {(p : W)})]
    (c : W →+* S) (hc : Function.Surjective c) (hcomp : c.comp (algebraMap V W) = f.comp (algebraMap V R)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra R B)
      (_ : Module.Flat R B) (h : B →+* S), Function.Surjective h ∧ h.comp (algebraMap R B) = f := by
  let U := R ⊗[V] W
  let i := algebraMap R U
  let j : W →+* U := Algebra.TensorProduct.includeRight.toRingHom
  let := (f.comp (algebraMap V R)).toAlgebra
  let f' : R →ₐ[V] S := { f with commutes' := fun _ ↦ rfl }
  let c' : W →ₐ[V] S := { c with commutes' := DFunLike.congr_fun hcomp }
  let F : U →+* S := (Algebra.TensorProduct.lift f' c' (fun _ _ ↦ .all _ _)).toRingHom
  have hFi : F.comp i = f := RingHom.ext fun x ↦ by simp [F,i,U,f']
  have hFj : F.comp j = c := RingHom.ext fun x ↦ by simp [F,j,U,c']
  let K := (maximalIdeal R).map i
  let z := Ideal.Quotient.mk K
  let a := z.comp i
  let b := z.comp j
  have ha (x : R) : ∃ n : V, a x = b (algebraMap V W n) := by
    obtain ⟨n,hn⟩ := hprime (residue R x)
    refine ⟨n, ?_⟩
    have he : a (algebraMap V R n) = b (algebraMap V W n) :=
      congrArg z ((IsScalarTower.algebraMap_apply V R U n).symm.trans
        (Algebra.TensorProduct.includeRight.commutes n).symm)
    rw [← he, ← sub_eq_zero, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_map_of_mem i
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hn.symm
  have hb : Function.Surjective b := by
    intro t
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective t
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul r w =>
      obtain ⟨n,hn⟩ := ha r
      refine ⟨algebraMap V W n * w,?_⟩
      rw [map_mul,← hn]
      change z (i r) * z (j w) = _
      rw [← map_mul]
      simp [i,j,U,z, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy =>
      obtain ⟨v,hv⟩ := hx
      obtain ⟨w,hw⟩ := hy
      exact ⟨v+w, by rw [map_add,hv,hw,map_add]⟩
  let H := Ideal.span {(p : W)}
  let w := Ideal.Quotient.mk H
  have hpK : (p : U) ∈ K := map_natCast i p ▸ Ideal.mem_map_of_mem i hp
  have hbw : H ≤ RingHom.ker b := (Ideal.span_singleton_le_iff_mem _).mpr (show z (j (p:W)) = 0 by
    rw [map_natCast]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpK)
  let α := Ideal.Quotient.lift H b hbw
  have hα : Function.Surjective α := fun x ↦ by obtain ⟨r,rfl⟩ := hb x; exact ⟨w r,rfl⟩
  let t := ResidueField.map (algebraMap V R)
  have ht : Function.Surjective t := fun y ↦ by
    obtain ⟨x,hx⟩ := hprime y
    exact ⟨residue V x,(ResidueField.map_residue _ x).trans hx⟩
  let e := RingEquiv.ofBijective t ⟨t.injective,ht⟩
  let v := w.comp (algebraMap V W)
  have hkv : maximalIdeal V ≤ RingHom.ker v := by
    rw [hmV,Ideal.span_singleton_le_iff_mem]
    change w (algebraMap V W (p:V)) = 0
    rw [map_natCast]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let v' : ResidueField V →+* W ⧸ H := Ideal.Quotient.lift (maximalIdeal V) v (fun x hx ↦ show v x = 0 from hkv hx)
  let r := v'.comp (e.symm.toRingHom.comp (residue R))
  let r' : R →ₐ[V] W ⧸ H := { r with
    commutes' := fun x ↦ by
      change v' (e.symm (residue R (algebraMap V R x))) = _
      rw [← ResidueField.map_residue,show ResidueField.map (algebraMap V R) = e.toRingHom from rfl]
      exact congrArg v' (e.symm_apply_apply _) }
  let w' : W →ₐ[V] W ⧸ H := { w with commutes' := fun _ ↦ rfl }
  let T := (Algebra.TensorProduct.lift r' w' (fun _ _ ↦ .all _ _)).toRingHom
  have hTi : T.comp i = r := RingHom.ext fun x ↦ by simp [T,i,U,r']
  have hTj : T.comp j = w := RingHom.ext fun x ↦ by simp [T,j,w']
  have hKT : K ≤ RingHom.ker T := by
    apply Ideal.map_le_iff_le_comap.mpr
    rw [RingHom.comap_ker,hTi]
    intro x hx
    change v' (e.symm (residue R x)) = 0
    rw [(residue_eq_zero_iff x).mpr hx,map_zero,map_zero]
  let β := Ideal.Quotient.lift K T hKT
  have hβα : Function.LeftInverse β α := fun x ↦ by
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun hTj w
  have : IsRegularLocalRing (U ⧸ K) := IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective α ⟨hβα.injective,hα⟩)
  let B := AdicCompletion K U
  obtain ⟨reg,flat,he⟩ := complete_flat_regular_fiber U K rfl W j hb
  have hFK : K.map F ≤ maximalIdeal S := by
    change ((maximalIdeal R).map i).map F ≤ _
    rw [Ideal.map_map,hFi]; exact map_maximalIdeal_le f
  obtain ⟨g,hg⟩ := completion_map_exists F K _ hFK
  let d := (AdicCompletion.ofAlgEquiv (maximalIdeal S)).symm
  let h := d.toRingHom.comp g
  let j' := algebraMap U B
  have hv : h.comp j' = F := RingHom.ext fun x ↦
    (congrArg d (DFunLike.congr_fun hg x)).trans (d.apply_symm_apply _)
  refine ⟨B,_,reg,_,flat,h,?_,?_⟩
  · intro y
    obtain ⟨w,rfl⟩ := hc y
    exact ⟨j' (j w),(DFunLike.congr_fun hv _).trans (DFunLike.congr_fun hFj _)⟩
  · rw [IsScalarTower.algebraMap_eq R U B,← RingHom.comp_assoc,hv,hFi]

private lemma unramified_target_presentation [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal S) S] (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p] :
    ∃ (W : Type) (_ : CommRing W) (_ : IsRegularLocalRing W) (_ : IsAdicComplete (maximalIdeal W) W)
      (g : W →+* S), Function.Surjective g ∧ (p : W) ∈ maximalIdeal W ∧
        (p : W) ∉ maximalIdeal W ^ 2 := by
  obtain ⟨V,_,_,_,_,_,c,_,hm,hc⟩ := absolute_coefficient_map (R := S) p
  obtain ⟨s,_,hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal S).fg_of_isNoetherianRing
  obtain ⟨u,hu⟩ := powerSeries_surjection_of_coefficients V c hc s hs
  let A := MvPowerSeries (Fin s.card) V
  have : IsRegularLocalRing A := mvPowerSeries_regular s.card
  let d : A →+* V := MvPowerSeries.constantCoeff
  have hd : Function.Surjective d := fun v ↦ ⟨MvPowerSeries.C v,MvPowerSeries.constantCoeff_C _⟩
  have : IsLocalHom d := IsLocalHom.of_surjective d hd
  have h1 : (p : V) ∈ maximalIdeal V := hm ▸ Ideal.mem_span_singleton_self _
  have h0 : (p : V) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h2 : (p : V) ∉ maximalIdeal V ^ 2 := by
    rw [hm,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    rintro ⟨a,ha⟩
    have H : (1 : V) = (p : V)*a := mul_left_cancel₀ h0 (calc
      (p:V)*1 = p := mul_one _
      _ = (p:V)^2*a := ha
      _ = (p:V)*((p:V)*a) := by ring)
    exact h1 (isUnit_iff_exists_inv.mpr ⟨a,H.symm⟩)
  have ha1 : (p : A) ∈ maximalIdeal A := by
    rw [← maximalIdeal_comap d]; change d (p : A) ∈ maximalIdeal V; rwa [map_natCast]
  have ha2 : (p : A) ∉ maximalIdeal A ^ 2 := fun h ↦ h2 (by
    have H := Ideal.mem_map_of_mem d h
    rwa [Ideal.map_pow,map_maximalIdeal_of_surjective d hd,map_natCast] at H)
  let W := AdicCompletion (maximalIdeal A) A
  have : IsRegularLocalRing W := regular_completion
  obtain ⟨hW,hW2⟩ := unramified_ascends (S := W) AdicCompletion.maximalIdeal_eq_map.symm p ha1 ha2
  have : IsLocalHom u := IsLocalHom.of_surjective u hu
  obtain ⟨t,ht⟩ := completion_map_exists u _ _ (map_maximalIdeal_le u)
  let e := (AdicCompletion.ofAlgEquiv (maximalIdeal S)).symm
  let g := e.toRingHom.comp t
  refine ⟨W,_,inferInstance,inferInstance,g,?_,hW,hW2⟩
  intro y
  obtain ⟨a,rfl⟩ := hu y
  exact ⟨algebraMap A W a,(congrArg e (DFunLike.congr_fun ht a)).trans (e.apply_symm_apply _)⟩

lemma regular_factorization_complete [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [CharP (ResidueField S) p]
    (f : R →+* S) [IsLocalHom f] :
    ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra R B)
      (_ : Module.Flat R B) (h : B →+* S), Function.Surjective h ∧ h.comp (algebraMap R B) = f := by
  obtain ⟨V,_,_,_,_,_,v,_,hmV,hv⟩ := absolute_coefficient_map (R := R) p
  obtain ⟨W,_,_,_,u,hu,hw1,hw2⟩ := unramified_target_presentation (S := S) p
  let := v.toAlgebra
  have : IsLocalHom (f.comp v) := RingHom.isLocalHom_comp _ _
  obtain ⟨w,hw⟩ := lift_coefficient_presentation p hmV u hu (f.comp v)
  have : IsDomain W := regularLocal_isDomain
  have hwi : Function.Injective w := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hn
    have he := eq_maximalIdeal ((RingHom.ker_isPrime w).isMaximal hn)
    have H : w (p : V) = 0 := (show (p : V) ∈ RingHom.ker w from he ▸ hmV ▸ Ideal.mem_span_singleton_self _)
    rw [map_natCast] at H
    exact hw2 (H ▸ Ideal.zero_mem _)
  let := w.toAlgebra
  have : Module.IsTorsionFree V W := Module.isTorsionFree_iff_algebraMap_injective.mpr hwi
  obtain ⟨reg,_⟩ := regular_quotient_parameter hw1 hw2
  have hp : (p : R) ∈ maximalIdeal R := by rw [← residue_eq_zero_iff,map_natCast]; exact CharP.cast_eq_zero _ p
  exact graph_tensor_factor f p hp V hmV hv W u hu hw

lemma regular_factorization_mixed [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] (hpos : ¬ CharZero (ResidueField R)) :
    let T := AdicCompletion (maximalIdeal S) S
    ∃ (A : Type) (_ : CommRing A) (_ : IsRegularLocalRing A) (_ : Algebra R A)
      (_ : Module.Flat R A) (g : A →+* T), Function.Surjective g ∧
        g.comp (algebraMap R A) = (algebraMap S T).comp f := by
  let D := AdicCompletion (maximalIdeal R) R
  let T := AdicCompletion (maximalIdeal S) S
  have : IsRegularLocalRing D := regular_completion
  have : IsNoetherianRing T := completion_noetherian _
  obtain ⟨p,hp⟩ := CharP.exists (ResidueField R)
  rcases CharP.char_is_prime_or_zero (ResidueField R) p with hp' | rfl
  · have : Fact p.Prime := ⟨hp'⟩
    have : CharP (ResidueField D) p := CharP.of_ringHom_of_ne_zero (ResidueField.map (algebraMap R D)) p hp'.ne_zero
    have : CharP (ResidueField T) p := CharP.of_ringHom_of_ne_zero
      ((ResidueField.map (algebraMap S T)).comp (ResidueField.map f)) p hp'.ne_zero
    obtain ⟨g,hg⟩ := completion_map_exists f _ _ (map_maximalIdeal_le f)
    have : IsLocalHom g := ((local_hom_TFAE g).out 2 0).mp (by
      rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hg, ← Ideal.map_map, AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.map_mono (map_maximalIdeal_le f))
    obtain ⟨A,_,_,_,_,h,hs,hh⟩ := regular_factorization_complete p g
    let : Algebra R A := ((algebraMap D A).comp (algebraMap R D)).toAlgebra
    have : IsScalarTower R D A := IsScalarTower.of_algebraMap_eq' rfl
    refine ⟨A,_,inferInstance,_,Module.Flat.trans R D A,h,hs,?_⟩
    rw [IsScalarTower.algebraMap_eq R D A,← RingHom.comp_assoc,hh,hg]
  · exact False.elim (hpos (CharP.charP_to_charZero _))

open MvPowerSeries in
lemma height_map_le_unramified [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (l : ℕ) [Fact l.Prime] [CharP (ResidueField R) l] (hl2 : (l : R) ∉ maximalIdeal R ^ 2) (f : R →+* S) [IsLocalHom f] (p : Ideal R)
    [p.IsPrime] (hp : p.map f ≠ ⊤) : (p.map f).height ≤ p.height := by
  let D := AdicCompletion (maximalIdeal R) R
  let T := AdicCompletion (maximalIdeal S) S
  have : IsDomain R := regularLocal_isDomain
  have : IsRegularLocalRing D := regular_completion
  have : IsNoetherianRing T := completion_noetherian _
  have hn := (Fact.out : l.Prime).ne_zero
  have hl1 : (l : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_natCast]; exact CharP.cast_eq_zero _ l
  obtain ⟨hd1,hd2⟩ := unramified_ascends (S := D) AdicCompletion.maximalIdeal_eq_map.symm l hl1 hl2
  have : CharP (ResidueField T) l := CharP.of_ringHom_of_ne_zero
    ((ResidueField.map (algebraMap S T)).comp (ResidueField.map f)) l hn
  obtain ⟨k,_,_,_,_,_,hmk,n,⟨e⟩⟩ := unramified_DVR_presentation l hd1 hd2
  let A := MvPowerSeries (Fin n) k
  obtain ⟨h,hh⟩ := completion_map_exists f _ _ (map_maximalIdeal_le f)
  have : IsLocalHom h := ((local_hom_TFAE h).out 2 0).mp (by
    rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hh, ← Ideal.map_map, AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_mono (map_maximalIdeal_le f))
  let v : A →+* T := h.comp e.symm.toRingHom
  have : IsLocalHom e.symm.toRingHom := IsLocalHom.of_surjective _ e.symm.surjective
  have : IsLocalHom v := RingHom.isLocalHom_comp _ _
  let i : k →+* T := v.comp C
  have : IsLocalHom (C : k →+* A) := ⟨fun x hx ↦ (constantCoeff_C (σ := Fin n) x) ▸ hx.map constantCoeff⟩
  have : IsLocalHom i := RingHom.isLocalHom_comp _ _
  obtain ⟨U,_,_,_,t,ht,hu1,hu2⟩ := unramified_target_presentation (S := T) l
  obtain ⟨a,ha⟩ := lift_coefficient_presentation l hmk t ht i
  have : IsDomain U := regularLocal_isDomain
  have hinj : Function.Injective a := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hn
    have he := eq_maximalIdeal ((RingHom.ker_isPrime a).isMaximal hn)
    have H : a (l : k) = 0 := (show (l : k) ∈ RingHom.ker a from he ▸ hmk ▸ Ideal.mem_span_singleton_self _)
    rw [map_natCast] at H
    exact hu2 (H ▸ Ideal.zero_mem _)
  let : Algebra k U := a.toAlgebra
  have : Module.IsTorsionFree k U := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  obtain ⟨g,gC,gv⟩ := extend_powerSeries_coeff k U n v t ha (fun j ↦ map_nonunit v (X j) (fun hx ↦
    not_isUnit_zero (M₀ := k) ((constantCoeff_X (R := k) j) ▸ hx.map (constantCoeff (R := k) (σ := Fin n)))))
  let B := MvPowerSeries (Fin n) U
  let φ : A →+* B := map (algebraMap k U)
  let ψ := φ.comp (e.toRingHom.comp (algebraMap R D))
  let : Algebra R B := ψ.toAlgebra
  have hfR : (algebraMap R D).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have hψ : ψ.Flat := (hfR.comp (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)).comp
    (flat_series_coeff_local (R := k) (S := U) n)
  have : Module.Flat R B := hψ
  have : IsRegularLocalRing B := mvPowerSeries_regular n
  apply height_bound_from_flat_extension f p hp B g
  · ext1 x
    change g (φ (e (algebraMap R D x))) = _
    rw [show g (φ (e (algebraMap R D x))) = _ from DFunLike.congr_fun gv _]
    change h (e.symm (e (algebraMap R D x))) = _
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun hh x
  · have hg : Function.Surjective g := fun z ↦ by
      obtain ⟨w, rfl⟩ := ht z
      exact ⟨C w, DFunLike.congr_fun gC w⟩
    let d : B →+* U := constantCoeff
    have hd : Function.Surjective d := fun v ↦ ⟨C v,constantCoeff_C _⟩
    have : IsLocalHom d := IsLocalHom.of_surjective d hd
    have hb1 : (l : B) ∈ maximalIdeal B := by
      rw [← maximalIdeal_comap d]; change d (l:B) ∈ maximalIdeal U; rwa [map_natCast]
    have hb2 : (l : B) ∉ maximalIdeal B ^ 2 := fun h ↦ hu2 (by
      have H := Ideal.mem_map_of_mem d h
      rwa [Ideal.map_pow,map_maximalIdeal_of_surjective d hd,map_natCast] at H)
    exact fun q _ hq ↦ surjective_height_unramified l hb1 hb2 g hg q hq

lemma height_map_le_of_unramified_lift {D : Type} [CommRing D] [IsRegularLocalRing D]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing S] (g : D →+* R) [IsLocalHom g]
    (l : ℕ) [Fact l.Prime] [CharP (ResidueField D) l] (hl : (l : D) ∉ maximalIdeal D ^ 2)
    (f : R →+* S) [IsLocalHom f] (p : Ideal R) (hp : HasDimensionLift g p) :
    (p.map f).height ≤ p.height := by
  obtain ⟨Q,_,hQ,hd⟩ := hp
  let h := f.comp g
  have : IsLocalHom h := RingHom.isLocalHom_comp _ _
  have hproper : Q.map h ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top
    ((Ideal.map_mono (le_maximalIdeal ‹Q.IsPrime›.ne_top)).trans (map_maximalIdeal_le h))
  have hi := (Ideal.map_mono (f := f) hQ).trans (Ideal.map_radical_le f)
  rw [Ideal.map_map] at hi
  refine (Ideal.height_mono hi).trans ?_
  have he : (Q.map h).radical.height = (Q.map h).height := by
    rw [Ideal.height_eq_inf_minimalPrimes,Ideal.radical_minimalPrimes,← Ideal.height_eq_inf_minimalPrimes]
  exact he.le.trans ((height_map_le_unramified l hl h Q hproper).trans hd)

lemma intersection_height_add_one [IsRegularLocalRing R] (a p : Ideal R)
    [a.IsPrime] [p.IsPrime] {b : Ideal R} (hb : b ∈ (a ⊔ p).minimalPrimes) :
    b.height ≤ a.height + p.height + 1 := by
  let T := AdicCompletion (maximalIdeal R) R
  have : IsRegularLocalRing T := regular_completion
  obtain ⟨A,P,B,hA,hP,H,ea,ep,eb⟩ := lift_intersection_component (S := T) a p hb
  rw [← eb,← ea,← ep]
  obtain ⟨l,hc⟩ := CharP.exists (ResidueField T)
  rcases CharP.char_is_prime_or_zero (ResidueField T) l with hl | rfl
  · have : Fact l.Prime := ⟨hl⟩
    exact intersection_height_positive_residue_upper l A P H
  · have : CharZero (ResidueField T) := CharP.charP_to_charZero _
    exact (intersection_height_of_model model_of_charZero_residue A P H).trans (by simp)

lemma height_map_le_vertical_nilpotent [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (l : ℕ) [Fact l.Prime] (f : R →+* S) [IsLocalHom f] (p : Ideal R) [p.IsPrime]
    (hlp : (l:R) ∈ p) (hls : IsNilpotent (l:S)) (hp : p.map f ≠ ⊤) : (p.map f).height ≤ p.height := by
  let T := AdicCompletion (maximalIdeal S) S
  have hzero : ¬ CharZero (ResidueField R) := fun h ↦ by
    have H := (residue_eq_zero_iff _).mpr (le_maximalIdeal ‹p.IsPrime›.ne_top hlp)
    rw [map_natCast] at H
    exact (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero) H
  obtain ⟨A,_,_,_,_,g,hg,hc⟩ := regular_factorization_mixed f hzero
  have : IsNoetherianRing T := completion_noetherian _
  obtain ⟨e,he⟩ := hls
  have hT : (l:T)^e = 0 := by simpa only [map_pow,map_natCast,map_zero] using congrArg (algebraMap S T) he
  suffices H : (p.map f).height ≤ p.height+0 by simpa only [add_zero] using H
  apply height_bound_from_flat_extension_over_prime 0 f p hp A g hc
  intro q _ hQ hq
  have hqv : (l:A) ∈ q := hQ (by simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap R A) hlp)
  obtain ⟨b,hb⟩ := Ideal.nonempty_minimalPrimes hq
  apply (Ideal.height_mono hb.le).trans (surjective_component_height_above_kernel 0 g hg q hb ?_)
  intro a ha hk H
  have hav : (l:A) ∈ a := ha.mem_of_pow_mem e (hk (show (l:A)^e ∈ RingHom.ker g by
    change g ((l:A)^e) = 0; rw [map_pow,map_natCast]; exact hT))
  simpa only [add_zero] using intersection_height_vertical l a q hav hqv H

lemma height_map_le_add_one [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] (p : Ideal R) [p.IsPrime] (hp : p.map f ≠ ⊤) :
    (p.map f).height ≤ p.height + 1 := by
  by_cases hzero : CharZero (ResidueField R)
  · exact (height_map_le_charZero_residue f p hp).trans (by simp)
  obtain ⟨A,_,_,_,_,g,hg,hc⟩ := regular_factorization_mixed f hzero
  have := completion_noetherian (maximalIdeal S)
  apply height_bound_from_flat_extension_add 1 f p hp A g hc
  intro q _ hq
  obtain ⟨b,hb⟩ := Ideal.nonempty_minimalPrimes hq
  refine (Ideal.height_mono hb.le).trans (surjective_component_height_add 1 g hg q hb ?_)
  intro a _ ha
  simpa only [add_assoc] using intersection_height_add_one a q ha

end OMA.P420702

theorem OMA.solution : type_of% @OMA.S_mo_420702.main := by
  intro R S _ _ _ _ _ f _ p _ hp
  by_cases hzero : CharZero (IsLocalRing.ResidueField R)
  · exact OMA.P420702.height_map_le_charZero_residue f p hp
  by_cases hhor : ∃ (q : Ideal S) (hq : q ∈ (p.map f).minimalPrimes),
      letI := hq.isPrime; CharZero (q.comap f).ResidueField
  · obtain ⟨q,hq,hc⟩ := hhor
    have := hq.isPrime
    exact (Ideal.height_mono hq.le).trans (OMA.P420702.component_height_charZero f p q hq)
  by_cases heq : ∃ (l : ℕ) (_ : Fact l.Prime), CharP R l
  · obtain ⟨l, _, _⟩ := heq
    exact OMA.P420702.height_map_le_charP l f p hp
  by_cases hver : ∃ (l : ℕ) (_ : Fact l.Prime), (l:R) ∈ p ∧ IsNilpotent (l:S)
  · obtain ⟨l,_,hlp,hls⟩ := hver
    exact OMA.P420702.height_map_le_vertical_nilpotent l f p hlp hls hp
  by_cases hun : ∃ (l : ℕ) (_ : Fact l.Prime), CharP (IsLocalRing.ResidueField R) l ∧
      (l : R) ∉ IsLocalRing.maximalIdeal R ^ 2
  · obtain ⟨l,_,_,h2⟩ := hun
    exact OMA.P420702.height_map_le_unramified l h2 f p hp
  by_cases hc : (p.map f).comap f = p
  · exact OMA.P420702.height_map_le_of_contraction f p hc
  by_cases hgen : ∃ s : Finset R, (Ideal.span (s : Set R)).radical = p ∧ s.card ≤ p.height
  · obtain ⟨s, hs, hn⟩ := hgen
    exact OMA.P420702.height_map_le_of_radical_generators f p hp s hs hn
  by_cases hshared : ∃ (k : Type) (_ : Field k) (c : k →+* R),
      Function.Surjective ((IsLocalRing.residue R).comp c) ∧ Function.Surjective ((IsLocalRing.residue S).comp f)
  · obtain ⟨k, _, c, hc, hf⟩ := hshared
    exact OMA.P420702.height_map_le_shared_residue_field k c hc f hf p hp
  by_cases hsur : Function.Surjective f
  · exact OMA.P420702.surjective_height_bound f hsur p hp
  obtain ⟨A, _, _, _, _, g, hg, hcomp⟩ := OMA.P420702.regular_factorization_mixed f hzero
  have := OMA.P420702.completion_noetherian (IsLocalRing.maximalIdeal S)
  exact OMA.P420702.height_bound_from_flat_extension f p hp A g hcomp
    (fun q _ hq ↦ OMA.P420702.surjective_height_bound g hg q hq)
