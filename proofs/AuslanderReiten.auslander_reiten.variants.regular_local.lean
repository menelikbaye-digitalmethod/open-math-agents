import FormalConjectures.Paper.AuslanderReiten

/-!
Shortened proof. Argument: by strong induction on `d = dim (m/m^2)` show a regular local ring
is a domain and every finite module has finite projective dimension; then Ext-vanishing against
`R` plus finite projective dimension forces freeness.
Reused from the incumbent: the overall plan; the Ext-vanishing-to-free induction (syzygy,
dimension shift of Ext, extension of coordinate functionals to split the syzygy sequence);
`lift_projective_dimension` (adapted from Nailin Guan, Mathlib/RingTheory/Regular/
ProjectiveDimension.lean, Apache 2.0) with its base case via `free_quotSMulTop_iff_free`;
the prime-avoidance choice of a parameter `x` (outside `m^2` and all minimal primes); the
domain argument via `p = (x) p` and Nakayama; the cotangent map `m/m^2 -> m'/m'^2`, its
surjectivity and the rank comparison through the bijective residue field map
(ideas from Nailin Guan, Mathlib SpanRankOperations / RegularLocalRing, Apache 2.0).
New: induction on the cotangent rank (rank-nullity instead of computing the kernel), a merged
induction, and a shorter injectivity proof through the four-term exactness lemma.
-/

universe u

open CategoryTheory Abelian IsLocalRing

namespace OMA.RegularLocal

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem free_of_ext (n : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M]
    (hPd : HasProjectiveDimensionLT M (n + 1))
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i)) : Module.Free R M := by
  induction n generalizing M with
  | zero =>
    have := projective_iff_hasProjectiveDimensionLT_one.mpr hPd
    exact Module.free_of_flat_of_isLocalRing
  | succ n ih =>
    obtain ⟨_, _, _, _, _, f, surjf⟩ := Module.exists_finite_presentation R M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer surjf
    let Z := ModuleCat.of R R
    have hK (i : ℕ) (hi : 0 < i) : Subsingleton (Ext S.X₁ Z i) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      have : Subsingleton (Ext M Z (1 + (k + 1))) := hMR _ (by omega)
      have : Subsingleton (Ext S.X₂ Z (k + 1)) := Ext.subsingleton_of_projective _ _ _
      refine subsingleton_of_forall_eq 0 fun a => ?_
      obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hS Z a rfl (Subsingleton.eq_zero _)
      simpa [Subsingleton.eq_zero b] using hb.symm
    have := ih S.X₁ ((hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hPd) hK
    have := hMR 1 one_pos
    let b := Module.Free.chooseBasis R S.X₁
    have : ∀ i, ∃ c : S.X₂ ⟶ Z, CategoryStruct.comp S.f c = ModuleCat.ofHom (b.coord i) := fun i => by
      obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hS Z (Ext.mk₀ (ModuleCat.ofHom
        (b.coord i))) (show 1 + 0 = 1 by rfl) (Subsingleton.eq_zero _)
      obtain ⟨c, rfl⟩ := (Ext.mk₀_bijective S.X₂ Z).surjective v
      rw [Ext.mk₀_comp_mk₀, (Ext.mk₀_bijective _ _).injective.eq_iff] at hv
      exact ⟨c, hv⟩
    choose c hc using this
    have hc' i x : (c i).hom (S.f.hom x) = b.coord i x := congr(($(hc i)).hom x)
    have := (Retract.mk (ShortComplex.Splitting.ofExactOfRetraction S hS.exact
      (ModuleCat.ofHom (∑ i, (c i).hom.smulRight (b i))) (by ext; simp [hc']) hS.epi_g).s S.g
      (ShortComplex.Splitting.s_g _)).projective
    exact Module.free_of_flat_of_isLocalRing

-- Adapted from Nailin Guan, Mathlib/RingTheory/Regular/ProjectiveDimension.lean,
-- commit 2fcfef815a43b0b3da78b7493d8e286107a50a3f, Apache 2.0 (via the incumbent).
theorem lift_projective_dimension {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (regR : IsSMulRegular R x) (mem : x ∈ maximalIdeal R) (n : ℕ)
    (M : ModuleCat.{u} R) [Module.Finite R M] (regM : IsSMulRegular M x)
    (hQ : HasProjectiveDimensionLT
      (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) (n + 1)) :
    HasProjectiveDimensionLT M (n + 1) := by
  induction n generalizing M with
  | zero =>
    have := projective_iff_hasProjectiveDimensionLT_one.mpr hQ
    have : Module.Projective (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      ModuleCat.projective_of_module_projective (.of _ (QuotSMulTop x M))
    have := Module.finitePresentation_of_finite R M
    have := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x M)
    have := (Module.free_quotSMulTop_iff_free R M (maximalIdeal_le_jacobson _ mem) regM).mp
      Module.free_of_flat_of_isLocalRing
    exact projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  | succ n ih =>
    obtain ⟨P, _, _, _, _, f, surjf⟩ := Module.exists_finite_presentation R M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer surjf
    have regP : IsSMulRegular S.X₂ x := (isLeftRegular_iff_isRegular.mp regR).isSMulRegular
    have surj := Ideal.Quotient.mk_surjective (I := Ideal.span {x})
    let g := (QuotSMulTop.map x (LinearMap.ker f).subtype).extendScalarsOfSurjective surj
    let h := (QuotSMulTop.map x f).extendScalarsOfSurjective surj
    have hExact : Function.Exact g h :=
      QuotSMulTop.map_exact x f.exact_subtype_ker_map surjf
    have inj : Function.Injective (QuotSMulTop.map x (LinearMap.ker f).subtype) := by
      have := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
        ((LinearMap.exact_zero_iff_injective R _).mpr (LinearMap.ker f).injective_subtype)
        f.exact_subtype_ker_map regM
      rwa [map_zero, LinearMap.exact_zero_iff_injective] at this
    have hSQ := ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero g h hExact.linearMap_comp_eq_zero) hExact inj
      (QuotSMulTop.map_surjective x surjf)
    have := Module.finitePresentation_of_finite R P
    exact (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mpr (ih S.X₁ (regP.submodule _ _)
      ((hSQ.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hQ))

theorem main (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (hd : Module.finrank (ResidueField R) (CotangentSpace R) = d) :
    IsDomain R ∧ ∀ M : ModuleCat.{u} R, Module.Finite R M →
      ∃ n, HasProjectiveDimensionLT M (n + 1) := by
  induction d using Nat.strong_induction_on generalizing R with
  | _ d ih =>
  have reg := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hd] at reg
  rcases d with _ | d
  · have h := finrank_cotangentSpace_eq_zero_iff.mp hd
    letI := h.toField
    exact ⟨h.isDomain, fun M _ => ⟨0, inferInstance⟩⟩
  have hne : ringKrullDim R ≠ 0 := by rw [← reg]; exact_mod_cast d.succ_ne_zero
  have hlt := maximalIdeal_sq_lt_of_ringKrullDim_ne_zero hne
  obtain ⟨x, mem, nmem, avoid⟩ : ∃ x ∈ maximalIdeal R,
      x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
    suffices h : ∃ x ∈ maximalIdeal R,
        x ∉ ⋃ I ∈ (insert ((maximalIdeal R) ^ 2) (minimalPrimes R)), I by
      simpa using h
    by_contra! h
    absurd (Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite
      ((minimalPrimes.finite_of_isNoetherianRing R).insert _) _ _
      (fun I hI ne _ => (Set.mem_of_mem_insert_of_ne hI ne).1.1) hlt.ne_top hlt.ne_top).mp h
    simp only [Set.mem_insert_iff, hlt.ne.symm, ← Ideal.height_eq_zero_iff, false_or]
    rwa [← WithBot.coe_inj, maximalIdeal_height_eq_ringKrullDim]
  let Q := R ⧸ Ideal.span {x}
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).mpr mem))
  have : IsLocalHom (algebraMap R Q) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalRing Q := IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
  let φ := ResidueField.map (algebraMap R Q)
  letI : Module (ResidueField R) (CotangentSpace Q) := Module.compHom _ φ
  let f := (maximalIdeal R).mapCotangent (maximalIdeal Q) (Algebra.ofId R Q) fun _ _ => by simpa
  let g : CotangentSpace R →ₗ[ResidueField R] CotangentSpace Q :=
    { f with
      map_smul' := fun c v => by
        obtain ⟨c, rfl⟩ := residue_surjective c
        exact (map_smul f c v).trans (algebraMap_smul Q c _).symm }
  have e : Module.finrank (ResidueField R) (CotangentSpace Q) =
      Module.finrank (ResidueField Q) (CotangentSpace Q) :=
    congrArg Cardinal.toNat (rank_eq_of_equiv_equiv φ (AddEquiv.refl _) ⟨φ.injective,
      Ideal.Quotient.lift_surjective_of_surjective _ _
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)⟩ fun _ _ => rfl)
  have vk : f ((maximalIdeal R).toCotangent ⟨x, mem⟩) = 0 := by
    simp [f, Ideal.toCotangent_eq_zero, Q, Ideal.Quotient.eq_zero_iff_mem]
  have := LinearMap.finrank_range_add_finrank_ker g
  rw [(LinearMap.range_eq_top (f := g)).mpr
    (Ideal.mapCotangent_surjective_of_comap_eq Ideal.Quotient.mk_surjective
      (by rw [maximalIdeal_comap, sup_eq_right.mpr (le_maximalIdeal (RingHom.ker_ne_top _))])),
    finrank_top, e, hd] at this
  have := (Module.finrank_pos_iff_exists_ne_zero (R := ResidueField R)).mpr
    ⟨(⟨_, vk⟩ : LinearMap.ker g), fun h => nmem ((Ideal.toCotangent_eq_zero _ _).mp congr(($h).1))⟩
  have : IsRegularLocalRing Q := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    have krull := Ideal.height_le_ringKrullDim_quotient_add_one (p := maximalIdeal R) mem
    rw [maximalIdeal_height_eq_ringKrullDim, ← reg] at krull
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      ← ENat.WithBot.add_le_add_one_right_iff]
    refine le_trans ?_ krull
    norm_cast
    omega
  obtain ⟨dom, pd⟩ := ih _ (by omega) Q rfl
  have : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp dom
  obtain ⟨p, pmin, hp⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := Ideal.span {x}))
  have self : Ideal.span {x} * p = p := by
    have := pmin.1.1
    refine Ideal.mul_le_right.antisymm fun y hy => ?_
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hp hy)
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      ((Ideal.IsPrime.mul_mem_left_iff (avoid p pmin)).mp hy)
  have hpbot : p = ⊥ := Submodule.eq_bot_of_eq_ideal_smul_of_le_jacobson_annihilator
    (IsNoetherian.noetherian _) self.symm
    (((Ideal.span_singleton_le_iff_mem _).mpr mem).trans (maximalIdeal_le_jacobson _))
  have : IsDomain R := @IsDomain.of_bot_isPrime R _ (hpbot ▸ pmin.1.1)
  have regR : IsSMulRegular R x := fun _ _ => mul_left_cancel₀ fun h => nmem (h ▸ zero_mem _)
  refine ⟨this, fun M _ => ?_⟩
  obtain ⟨_, _, _, _, _, f, surj⟩ := Module.exists_finite_presentation R M
  let S := f.shortComplexKer
  have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer surj
  have regP : IsSMulRegular S.X₂ x := (isLeftRegular_iff_isRegular.mp regR).isSMulRegular
  obtain ⟨k, hk⟩ := pd (.of Q (QuotSMulTop x S.X₁)) (.of_restrictScalars_finite R Q _)
  exact ⟨k + 1, (hS.hasProjectiveDimensionLT_X₃_iff k inferInstance).mpr
    (lift_projective_dimension regR mem k S.X₁ (regP.submodule _ _) hk)⟩

end OMA.RegularLocal

theorem OMA.solution : type_of% @AuslanderReiten.auslander_reiten.variants.regular_local := by
  intro R _ M _ _ _ _ hMR
  obtain ⟨n, hn⟩ := (OMA.RegularLocal.main _ R rfl).2 (ModuleCat.of R M) inferInstance
  exact OMA.RegularLocal.free_of_ext n (ModuleCat.of R M) hn hMR
