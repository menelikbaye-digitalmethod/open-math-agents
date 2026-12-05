import OMAStatements.S_mo_150736

namespace OMA.P_mo_150736

open OMA.S_mo_150736

/-- `K`-algebra homomorphism implementing the matrix base change on `Module.End K (Fin n → K)`. -/
private noncomputable def baseChangeMap (K L : Type) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    Module.End K (Fin n → K) →ₐ[K] Module.End L (Fin n → L) :=
  (Matrix.toLinAlgEquiv'.toAlgHom.restrictScalars K).comp
    (((Algebra.ofId K L).mapMatrix).comp LinearMap.toMatrixAlgEquiv'.toAlgHom)

private lemma baseChangeMap_apply_rep {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {G : Type} [Monoid G] (ρ : Representation K G (Fin n → K)) (g : G) :
    baseChangeMap K L n (ρ g) = baseChange L ρ g := rfl

private lemma finrank_end_fin (K : Type) [Field K] (n : ℕ) :
    Module.finrank K (Module.End K (Fin n → K)) = n ^ 2 := by
  rw [LinearEquiv.finrank_eq LinearMap.toMatrixAlgEquiv'.toLinearEquiv,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

private lemma adjoin_eq_top_iff_finrank {K : Type} [Field K] (n : ℕ)
    (s : Set (Module.End K (Fin n → K))) :
    Algebra.adjoin K s = ⊤ ↔ Module.finrank K (Algebra.adjoin K s) = n ^ 2 := by
  constructor
  · intro h
    rw [h]
    change Module.finrank K (⊤ : Subalgebra K (Module.End K (Fin n → K))).toSubmodule = n ^ 2
    rw [Algebra.top_toSubmodule, finrank_top]
    exact finrank_end_fin K n
  · intro h
    exact Algebra.toSubmodule_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (h.trans (finrank_end_fin K n).symm))

private noncomputable def elemOp (K : Type) [Field K] {n : ℕ} (i j : Fin n) :
    Module.End K (Fin n → K) :=
  { toFun := fun v => v j • Pi.single i (1 : K)
    map_add' := fun u v => by simp [add_smul]
    map_smul' := fun c v => by simp [smul_smul] }

private lemma baseChangeMap_elemOp {K L : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (i j : Fin n) (v : Fin n → L) :
    baseChangeMap K L n (elemOp K i j) v = (v j) • Pi.single i (1 : L) := by
  ext k
  simp [baseChangeMap, Matrix.mulVec, dotProduct, elemOp]
  rw [Finset.sum_eq_single j]
  · by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · intro b _ hb
    simp [Pi.single_apply, hb.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma isIrreducible_baseChange_of_adjoin_eq_top {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) {G : Type} [Group G] (S : Finset G) (ρ : Representation K G (Fin n → K))
    (hA : Algebra.adjoin K (ρ '' (S : Set G)) = ⊤)
    (L : Type) [Field L] [Algebra K L] :
    (baseChange L ρ).IsIrreducible := by
  rw [Representation.IsIrreducible]
  have : Nontrivial (Subrepresentation (baseChange L ρ)) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro hbot
    have hsub : (⊥ : Subrepresentation (baseChange L ρ)).toSubmodule =
        (⊤ : Subrepresentation (baseChange L ρ)).toSubmodule :=
      congrArg Subrepresentation.toSubmodule hbot
    have h0 : (Pi.single (⟨0, hn⟩ : Fin n) (1 : L) : Fin n → L) ∈
        (⊥ : Subrepresentation (baseChange L ρ)).toSubmodule := by
      rw [hsub]
      trivial
    have h0' : (Pi.single (⟨0, hn⟩ : Fin n) (1 : L) : Fin n → L) = 0 := by
      change (Pi.single (⟨0, hn⟩ : Fin n) (1 : L) : Fin n → L) ∈
        (⊥ : Submodule L (Fin n → L)) at h0
      simp at h0
    have h1 : (1 : L) = 0 := by
      have := congrFun h0' (⟨0, hn⟩ : Fin n)
      simp at this
    exact one_ne_zero h1
  refine ⟨?_⟩
  intro W
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    have hne : W.toSubmodule ≠ ⊥ := by
      intro h
      exact hW (Subrepresentation.toSubmodule_injective h)
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hv_coord : ∃ j : Fin n, v j ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    obtain ⟨j, hvj⟩ := hv_coord
    let T : Subalgebra K (Module.End K (Fin n → K)) :=
      { carrier := {f | ∀ u ∈ W.toSubmodule, baseChangeMap K L n f u ∈ W.toSubmodule}
        mul_mem' := fun {f g} hf hg u hu => by
          simpa [map_mul] using hf _ (hg u hu)
        one_mem' := fun u hu => by
          simpa [map_one] using hu
        add_mem' := fun {f g} hf hg u hu => by
          simpa [map_add] using W.toSubmodule.add_mem (hf u hu) (hg u hu)
        zero_mem' := fun u _ => by
          simp [map_zero]
        algebraMap_mem' := fun c u hu => by
          have hsmul : baseChangeMap K L n (algebraMap K (Module.End K (Fin n → K)) c) u =
              algebraMap K L c • u := by
            rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
            change (c • (1 : Module.End L (Fin n → L))) u = algebraMap K L c • u
            simp [algebraMap_smul]
          rw [hsmul]
          exact W.toSubmodule.smul_mem _ hu }
    have hST : Algebra.adjoin K (ρ '' (S : Set G)) ≤ T := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨s, _, rfl⟩ u hu
      rw [baseChangeMap_apply_rep]
      exact W.apply_mem_toSubmodule s hu
    have hT : T = ⊤ := top_unique (hA ▸ hST)
    have hsingle : ∀ i : Fin n, Pi.single i (1 : L) ∈ W.toSubmodule := by
      intro i
      have hmem : elemOp K i j ∈ T := by
        rw [hT]; trivial
      have happly := hmem v hvW
      rw [baseChangeMap_elemOp] at happly
      have := W.toSubmodule.smul_mem (v j)⁻¹ happly
      rwa [smul_smul, inv_mul_cancel₀ hvj, one_smul] at this
    have htop : W.toSubmodule = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : L) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hw]
      exact W.toSubmodule.sum_mem fun i _ => W.toSubmodule.smul_mem (w i) (hsingle i)
    exact Subrepresentation.toSubmodule_injective htop

private lemma end_simple_of_isAlgClosed (L : Type) [Field L] [IsAlgClosed L]
    (A : Type) [Ring A] [Algebra L A] (n : ℕ) [Module A (Fin n → L)]
    [IsScalarTower L A (Fin n → L)] [IsSimpleModule A (Fin n → L)] :
    ∀ T : Module.End L (Fin n → L), ∃ a : A, ∀ v : Fin n → L, a • v = T v := by
  classical
  have hBij : Function.Bijective (algebraMap L (Module.End A (Fin n → L))) :=
    IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed L
  have hFin : Module.Finite (Module.End A (Fin n → L)) (Fin n → L) := by
    refine ⟨⟨Finset.univ.image (fun i : Fin n => (Pi.single i (1 : L) : Fin n → L)), ?_⟩⟩
    rw [eq_top_iff]
    intro w _
    have hw : w = ∑ i : Fin n, algebraMap L (Module.End A (Fin n → L)) (w i) •
        (Pi.single i (1 : L) : Fin n → L) := by
      ext k
      simp [Algebra.smul_def, Finset.sum_apply, Pi.single_apply]
    rw [hw]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hSurj : Function.Surjective (Module.toModuleEnd (Module.End A (Fin n → L)) (Fin n → L)) :=
    Module.Finite.toModuleEnd_moduleEnd_surjective
  intro T
  let T' : Module.End (Module.End A (Fin n → L)) (Fin n → L) :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := fun f v => by
        obtain ⟨c, rfl⟩ := hBij.2 f
        change T ((algebraMap L (Module.End A (Fin n → L)) c) v) =
          (algebraMap L (Module.End A (Fin n → L)) c) (T v)
        rw [Module.algebraMap_end_apply]
        exact T.map_smul c v }
  obtain ⟨a, ha⟩ := hSurj T'
  refine ⟨a, fun v => ?_⟩
  exact congrArg (fun φ : Module.End (Module.End A (Fin n → L)) (Fin n → L) => φ v) ha

private lemma adjoin_eq_top_of_isIrreducible_of_isAlgClosed (L : Type) [Field L] [IsAlgClosed L]
    {n : ℕ} (hn : 0 < n) {G : Type} [Group G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) (ρ : Representation L G (Fin n → L))
    (hIrr : ρ.IsIrreducible) :
    Algebra.adjoin L (ρ '' (S : Set G)) = ⊤ := by
  let AL : Subalgebra L (Module.End L (Fin n → L)) :=
    Algebra.adjoin L (ρ '' (S : Set G))
  have hNontriv : Nontrivial (Fin n → L) :=
    ⟨⟨Pi.single (⟨0, hn⟩ : Fin n) (1 : L), (0 : Fin n → L), fun h =>
      one_ne_zero (α := L) (by simpa using congrFun h (⟨0, hn⟩ : Fin n))⟩⟩
  have hSimple : IsSimpleModule AL (Fin n → L) := by
    rw [isSimpleModule_iff]
    have : Nontrivial (Submodule AL (Fin n → L)) := by
      refine ⟨⟨⊥, ⊤, ?_⟩⟩
      intro hbot
      have hmem : (Pi.single (⟨0, hn⟩ : Fin n) (1 : L) : Fin n → L) ∈
          (⊥ : Submodule AL (Fin n → L)) := by
        rw [hbot]; trivial
      have h0 : (Pi.single (⟨0, hn⟩ : Fin n) (1 : L) : Fin n → L) = 0 := by
        simp at hmem
      exact one_ne_zero (α := L) (by simpa using congrFun h0 (⟨0, hn⟩ : Fin n))
    refine ⟨?_⟩
    intro W
    let W0 : Submodule L (Fin n → L) := W.restrictScalars L
    have hinvS : ∀ s ∈ S, ∀ w ∈ W0, ρ s w ∈ W0 := by
      intro s hs w hw
      have hsAL : ρ s ∈ AL := Algebra.subset_adjoin ⟨s, hs, rfl⟩
      exact W.smul_mem ⟨ρ s, hsAL⟩ hw
    have hinvG : ∀ g : G, ∀ w ∈ W0, ρ g w ∈ W0 := by
      intro g
      have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
      induction hg using Subgroup.closure_induction with
      | mem s hs => exact hinvS s hs
      | one => intro w hw; simp [hw]
      | mul a b _ _ ha hb =>
          intro w hw
          simpa [map_mul, Module.End.mul_apply] using ha _ (hb w hw)
      | inv a _ ha =>
          intro w hw
          let f : W0 →ₗ[L] W0 :=
            { toFun := fun x => ⟨ρ a x.1, ha x.1 x.2⟩
              map_add' := fun x y => Subtype.ext ((ρ a).map_add x.1 y.1)
              map_smul' := fun c x => Subtype.ext ((ρ a).map_smul c x.1) }
          have hinj : Function.Injective f := by
            intro x y hxy
            have h1 : ρ a x.1 = ρ a y.1 := congrArg Subtype.val hxy
            have h2 := congrArg (ρ a⁻¹) h1
            simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
              Module.End.one_apply] at h2
            exact Subtype.ext h2
          have hsurj : Function.Surjective f := LinearMap.surjective_of_injective hinj
          obtain ⟨x, hx⟩ := hsurj ⟨w, hw⟩
          have h1 : ρ a x.1 = w := congrArg Subtype.val hx
          have h2 := congrArg (ρ a⁻¹) h1
          simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Module.End.one_apply] at h2
          rw [← h2]
          exact x.2
    let Wrep : Subrepresentation ρ := ⟨W0, fun g _ hv => hinvG g _ hv⟩
    have hIrr' := hIrr
    rw [Representation.IsIrreducible] at hIrr'
    rcases eq_bot_or_eq_top Wrep with hbot | htop
    · left
      have hbot' : W0 = ⊥ := congrArg Subrepresentation.toSubmodule hbot
      ext x
      change x ∈ W0 ↔ x ∈ (⊥ : Submodule AL (Fin n → L))
      rw [hbot']
      simp
    · right
      have htop' : W0 = ⊤ := congrArg Subrepresentation.toSubmodule htop
      ext x
      change x ∈ W0 ↔ x ∈ (⊤ : Submodule AL (Fin n → L))
      rw [htop']
      simp
  rw [eq_top_iff]
  intro T _
  obtain ⟨⟨a, ha⟩, ha_eq⟩ := end_simple_of_isAlgClosed L AL n T
  have hEq : a = T := LinearMap.ext fun v => ha_eq v
  simpa [hEq] using ha

private lemma adjoin_eq_top_of_isIrreducible_algClosure {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) {G : Type} [Group G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) (ρ : Representation K G (Fin n → K))
    (hIrr : (baseChange (AlgebraicClosure K) ρ).IsIrreducible) :
    Algebra.adjoin K (ρ '' (S : Set G)) = ⊤ := by
  let L := AlgebraicClosure K
  have hAL_top : Algebra.adjoin L ((baseChange L ρ) '' (S : Set G)) = ⊤ :=
    adjoin_eq_top_of_isIrreducible_of_isAlgClosed L hn S hS (baseChange L ρ) hIrr
  let AK : Subalgebra K (Module.End K (Fin n → K)) := Algebra.adjoin K (ρ '' (S : Set G))
  let spanAK : Submodule L (Module.End L (Fin n → L)) :=
    Submodule.span L (baseChangeMap K L n '' (AK : Set (Module.End K (Fin n → K))))
  let subalgAK : Subalgebra L (Module.End L (Fin n → L)) :=
    { carrier := (spanAK : Set (Module.End L (Fin n → L)))
      one_mem' := Submodule.subset_span ⟨1, AK.one_mem, map_one _⟩
      mul_mem' := fun {x y} hx hy => by
        change x ∈ spanAK at hx
        change y ∈ spanAK at hy
        change x * y ∈ spanAK
        induction hx using Submodule.span_induction with
        | mem u hu =>
            obtain ⟨u0, hu0, rfl⟩ := hu
            induction hy using Submodule.span_induction with
            | mem v hv =>
                obtain ⟨v0, hv0, rfl⟩ := hv
                refine Submodule.subset_span ⟨u0 * v0, AK.mul_mem hu0 hv0, map_mul _ _ _⟩
            | zero => simp
            | add a b _ _ ha hb => simpa [mul_add] using spanAK.add_mem ha hb
            | smul c a _ ha => simpa [Algebra.mul_smul_comm] using spanAK.smul_mem c ha
        | zero => simp
        | add a b _ _ ha hb => simpa [add_mul] using spanAK.add_mem ha hb
        | smul c a _ ha => simpa [Algebra.smul_mul_assoc] using spanAK.smul_mem c ha
      add_mem' := fun hx hy => spanAK.add_mem hx hy
      zero_mem' := spanAK.zero_mem
      algebraMap_mem' := fun c => by
        have h1 : (1 : Module.End L (Fin n → L)) ∈ spanAK :=
          Submodule.subset_span ⟨1, AK.one_mem, map_one _⟩
        change algebraMap L (Module.End L (Fin n → L)) c ∈ spanAK
        simpa [Algebra.algebraMap_eq_smul_one] using spanAK.smul_mem c h1 }
  have hAL_le : Algebra.adjoin L ((baseChange L ρ) '' (S : Set G)) ≤ subalgAK := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨s, hs, rfl⟩
    refine Submodule.subset_span ⟨ρ s, Algebra.subset_adjoin ⟨s, hs, rfl⟩, ?_⟩
    exact baseChangeMap_apply_rep ρ s
  have hspan_top : spanAK = ⊤ := by
    rw [eq_top_iff]
    intro T _
    have hT : T ∈ Algebra.adjoin L ((baseChange L ρ) '' (S : Set G)) := by
      rw [hAL_top]; trivial
    exact hAL_le hT
  have : Module.Free K AK.toSubmodule := Module.Free.of_divisionRing K AK.toSubmodule
  have : Module.Finite K AK.toSubmodule := inferInstance
  let b := Module.finBasis K AK.toSubmodule
  have hrange_top :
      Submodule.span L (Set.range (fun i : Fin (Module.finrank K AK.toSubmodule) =>
        baseChangeMap K L n (b i).1)) = ⊤ := by
    rw [← hspan_top]
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(b i).1, (b i).2, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      have hxb : (⟨x, hx⟩ : AK.toSubmodule) = ∑ i, b.repr ⟨x, hx⟩ i • b i :=
        (b.sum_repr ⟨x, hx⟩).symm
      have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i).1 := by
        have hval := congrArg Subtype.val hxb
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hval
      rw [hx', map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, ← algebraMap_smul L (b.repr ⟨x, hx⟩ i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle1 : n ^ 2 ≤ Module.finrank K ↥AK := by
    have h1 : Module.finrank L (Module.End L (Fin n → L)) = n ^ 2 := finrank_end_fin L n
    have h2 := finrank_range_le_card (R := L)
      (fun i : Fin (Module.finrank K AK.toSubmodule) => baseChangeMap K L n (b i).1)
    rw [Set.finrank, hrange_top, finrank_top, h1, Fintype.card_fin] at h2
    exact h2
  have hle2 : Module.finrank K ↥AK ≤ n ^ 2 := by
    have h := Submodule.finrank_le (AK.toSubmodule)
    simpa [finrank_end_fin K n] using h
  exact (adjoin_eq_top_iff_finrank n (ρ '' (S : Set G))).mpr (le_antisymm hle2 hle1)

theorem main_aux : type_of% @OMA.S_mo_150736.main := by
  intro K _ n hn G _ S _ ρ
  refine ⟨⟨fun h => h (AlgebraicClosure K), fun h L _ _ => ?_⟩,
    ⟨adjoin_eq_top_of_isIrreducible_algClosure hn S ‹_› ρ,
      fun h => isIrreducible_baseChange_of_adjoin_eq_top hn S ρ h (AlgebraicClosure K)⟩,
    adjoin_eq_top_iff_finrank n (ρ '' (S : Set G))⟩
  exact isIrreducible_baseChange_of_adjoin_eq_top hn S ρ
    (adjoin_eq_top_of_isIrreducible_algClosure hn S ‹_› ρ h) L

end OMA.P_mo_150736

theorem OMA.solution : type_of% @OMA.S_mo_150736.main :=
  OMA.P_mo_150736.main_aux
