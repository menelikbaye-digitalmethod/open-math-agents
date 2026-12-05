import OMAStatements.S_mo_13136
import Mathlib

open CategoryTheory Opposite AlgebraicGeometry
open scoped Polynomial

private abbrev kQ : CommRingCat.{0} := CommRingCat.of ℚ

private noncomputable def opensPresheaf : OMA.S_mo_13136.Presheaf kQ where
  obj X := X.unop.left.Opens
  map g := TypeCat.ofHom (fun V => g.unop.left ⁻¹ᵁ V)
  map_id X := ConcreteCategory.hom_ext _ _ fun V => Scheme.Hom.id_preimage V
  map_comp f g := ConcreteCategory.hom_ext _ _ fun V =>
    Scheme.Hom.comp_preimage g.unop.left f.unop.left V

private noncomputable def topSubfunctor : Subfunctor opensPresheaf where
  obj X := {V : X.unop.left.Opens | V = ⊤}
  map {X Y} g V hV := by
    let V' : X.unop.left.Opens := V
    change g.unop.left ⁻¹ᵁ V' = (⊤ : Y.unop.left.Opens)
    rw [show V' = ⊤ from hV]
    exact Scheme.Hom.preimage_top _

private lemma topSubfunctor_isOpen : OMA.S_mo_13136.IsOpenSubfunctor topSubfunctor := by
  intro X V
  let V' : X.left.Opens := V
  let W : OMA.S_mo_13136.OverField kQ := Over.mk (V'.ι ≫ X.hom)
  let i : W ⟶ X := Over.homMk V'.ι rfl
  refine ⟨W, i, inferInstanceAs (IsOpenImmersion V'.ι), ?_⟩
  intro Y g
  constructor
  · intro hg
    change g.left ⁻¹ᵁ V' = ⊤ at hg
    have hrange : Set.range g.left.base ⊆ Set.range V'.ι.base := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      have hy : y ∈ g.left ⁻¹ᵁ V' := by rw [hg]; trivial
      exact hy
    let h_left : Y.left ⟶ W.left := IsOpenImmersion.lift V'.ι g.left hrange
    have hfac : h_left ≫ V'.ι = g.left := IsOpenImmersion.lift_fac V'.ι g.left hrange
    refine ⟨Over.homMk h_left ?_, ?_⟩
    · dsimp [W]
      rw [← Category.assoc, hfac, g.w]
    · ext
      exact hfac
  · rintro ⟨h, hh⟩
    change g.left ⁻¹ᵁ V' = ⊤
    have hleft : g.left = h.left ≫ V'.ι := by
      rw [← hh]
      rfl
    rw [hleft, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_13136.main) := by
  intro hmain
  obtain ⟨Z, hZ_closed, hZ_field⟩ :=
    hmain kQ (Field.toIsField ℚ) opensPresheaf topSubfunctor topSubfunctor_isOpen
  -- 1. ⊥ ∈ Z(Spec ℚ)
  let pt : OMA.S_mo_13136.OverField kQ := Over.mk (𝟙 (Spec kQ))
  have hbot_mem : ((⊥ : (Spec kQ).Opens) : opensPresheaf.obj (op pt)) ∈ Z.obj (op pt) := by
    have hiff := hZ_field kQ (Field.toIsField ℚ) (𝟙 (Spec kQ)) (⊥ : (Spec kQ).Opens)
    refine hiff.mpr ?_
    intro htop
    change (⊥ : (Spec kQ).Opens) = ⊤ at htop
    have hne : Nonempty (Spec kQ) := inferInstance
    obtain ⟨p⟩ := hne
    have hp : p ∈ (⊥ : (Spec kQ).Opens) := by rw [htop]; trivial
    exact hp
  -- 2. Affine line A = Spec ℚ[X] over Spec ℚ, with section a = D(X)
  let ARing : CommRingCat.{0} := CommRingCat.of ℚ[X]
  let cHom : kQ ⟶ ARing := CommRingCat.ofHom Polynomial.C
  let A : OMA.S_mo_13136.OverField kQ := Over.mk (Spec.map cHom)
  let a : A.left.Opens := PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X])
  obtain ⟨W, i, hi_closed, hi_rep⟩ := hZ_closed A a
  have : IsClosedImmersion i.left := hi_closed
  -- 3. For every n ≥ 1, the n-th thickening Spec (ℚ[X]/(X^n)) factors through W
  have hthick : ∀ n : ℕ, 1 ≤ n →
      ∃ h : Over.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n}))) ≫ A.hom) ⟶ W,
        h ≫ i = Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n})))) rfl := by
    intro n hn
    let I : Ideal ℚ[X] := Ideal.span {Polynomial.X ^ n}
    let q : ARing ⟶ CommRingCat.of (ℚ[X] ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let Tn : OMA.S_mo_13136.OverField kQ := Over.mk (Spec.map q ≫ A.hom)
    let jn : Tn ⟶ A := Over.homMk (Spec.map q) rfl
    rw [← hi_rep Tn jn]
    have hpre : opensPresheaf.map jn.op a = (⊥ : Tn.left.Opens) := by
      change jn.left ⁻¹ᵁ a = ⊥
      ext p
      change (Spec.map q).base p ∈ PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X]) ↔ False
      rw [iff_false]
      intro hp
      have hX_not : (Ideal.Quotient.mk I) Polynomial.X ∉ p.asIdeal := hp
      have hXn : ((Ideal.Quotient.mk I) Polynomial.X) ^ n = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl
      have h0 : ((Ideal.Quotient.mk I) Polynomial.X) ^ n ∈ p.asIdeal := by
        rw [hXn]; exact p.asIdeal.zero_mem
      exact hX_not (p.isPrime.mem_of_pow_mem n h0)
    rw [hpre]
    let toPt : Tn ⟶ pt := Over.homMk Tn.hom (Category.comp_id _)
    have hpull : opensPresheaf.map toPt.op (⊥ : (Spec kQ).Opens) ∈ Z.obj (op Tn) :=
      Z.map toPt.op hbot_mem
    have hbot_eq : opensPresheaf.map toPt.op (⊥ : (Spec kQ).Opens) = (⊥ : Tn.left.Opens) := by
      change toPt.left ⁻¹ᵁ (⊥ : (Spec kQ).Opens) = ⊥
      ext p
      simp
    rwa [hbot_eq] at hpull
  -- 4. i.left.appTop is injective, hence i.left is an isomorphism
  have hinj : Function.Injective i.left.appTop := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    let f : ℚ[X] := (Scheme.ΓSpecIso ARing).hom s
    have hs_eq : s = (Scheme.ΓSpecIso ARing).inv f := by
      simp [f]
    have hf0 : f = 0 := by
      by_contra hfne
      let n : ℕ := f.natDegree + 1
      obtain ⟨h, hh⟩ := hthick n (Nat.succ_le_succ (Nat.zero_le _))
      let I : Ideal ℚ[X] := Ideal.span {Polynomial.X ^ n}
      let q : ARing ⟶ CommRingCat.of (ℚ[X] ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
      have hleft : h.left ≫ i.left = Spec.map q := by
        have := congr_arg CommaMorphism.left hh
        exact this
      have happ : (Spec.map q).appTop s = 0 := by
        rw [← hleft, Scheme.Hom.comp_appTop]
        change h.left.appTop (i.left.appTop s) = 0
        rw [hs, map_zero]
      have hq0 : q f = 0 := by
        have hnat := Scheme.ΓSpecIso_inv_naturality q
        have h1 : (Scheme.ΓSpecIso (CommRingCat.of (ℚ[X] ⧸ I))).inv (q f) =
            (Spec.map q).appTop ((Scheme.ΓSpecIso ARing).inv f) := by
          have := congr_arg (fun m => m f) hnat
          exact this
        rw [← hs_eq, happ] at h1
        have h2 := congr_arg (Scheme.ΓSpecIso (CommRingCat.of (ℚ[X] ⧸ I))).hom h1
        simpa using h2
      have hmem : f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hq0
      have hdvd : Polynomial.X ^ n ∣ f := Ideal.mem_span_singleton.mp hmem
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd hfne
      rw [Polynomial.natDegree_X_pow] at hdeg
      omega
    rw [hs_eq, hf0, map_zero]
  have : IsAffine A.left := inferInstanceAs (IsAffine (Spec ARing))
  have : IsIso i.left := IsClosedImmersion.isIso_of_injective_of_isAffine hinj
  -- 5. Evaluate at X = 1: factors through W, so e⁻¹ D(X) ∈ Z(Spec ℚ), contradicting e⁻¹ D(X) = ⊤
  let ev1 : ARing ⟶ kQ := CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℚ))
  have hcomp : cHom ≫ ev1 = 𝟙 kQ := by
    ext x
    simp [cHom, ev1]
  let e : pt ⟶ A := Over.homMk (Spec.map ev1) (by
    dsimp [pt, A]
    rw [← Spec.map_comp, hcomp, Spec.map_id])
  have he_mem : opensPresheaf.map e.op a ∈ Z.obj (op pt) := by
    rw [hi_rep pt e]
    refine ⟨Over.homMk (e.left ≫ inv i.left) ?_, ?_⟩
    · rw [← i.w, ← Category.assoc, Category.assoc e.left, IsIso.inv_hom_id, Category.comp_id, e.w]
    · ext
      simp
  rw [hZ_field kQ (Field.toIsField ℚ) (𝟙 (Spec kQ)) (opensPresheaf.map e.op a)] at he_mem
  apply he_mem
  change e.left ⁻¹ᵁ a = ⊤
  ext p
  change (Spec.map ev1).base p ∈ PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X]) ↔ True
  rw [iff_true]
  change (Polynomial.evalRingHom (1 : ℚ)) Polynomial.X ∉ p.asIdeal
  intro h1
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_X] at h1
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
