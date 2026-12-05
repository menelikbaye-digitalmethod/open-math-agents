import OMAStatements.S_mo_142920
import Mathlib
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry
namespace OMA.P_mo_142920

noncomputable section

universe u

/-- Two copies of the base, with the second copy restricted to an open subscheme. -/
private abbrev double {S : Scheme.{u}} (U : S.Opens) : Over S :=
  Over.mk (coprod.desc (𝟙 S) U.ι)

private def label {S : Scheme.{u}} {U : S.Opens} (x : (double U).left) : Bool :=
  ((coprodMk S U.toScheme).symm x).elim (fun _ => false) (fun _ => true)

private theorem label_inl {S : Scheme.{u}} {U : S.Opens} (x : S) :
    label (U := U) ((coprod.inl : S ⟶ (double U).left) x) = false := by
  unfold label
  rw [← coprodMk_inl, Homeomorph.symm_apply_apply] <;> rfl

private theorem label_inr {S : Scheme.{u}} {U : S.Opens} (x : U.toScheme) :
    label (U := U) ((coprod.inr : U.toScheme ⟶ (double U).left) x) = true := by
  unfold label
  rw [← coprodMk_inr, Homeomorph.symm_apply_apply] <;> rfl

private theorem label_continuous {S : Scheme.{u}} {U : S.Opens} :
    Continuous (label (U := U)) := by
  exact (continuous_const.sumElim continuous_const).comp (coprodMk S U.toScheme).symm.continuous

private theorem hom_mem_of_label {S : Scheme.{u}} {U : S.Opens} {x : (double U).left}
    (hx : label (U := U) x = true) : (double U).hom x ∈ U := by
  obtain ⟨p | p, rfl⟩ := (coprodMk S U.toScheme).surjective x
  · simp [label_inl] at hx
  · rw [coprodMk_inr]
    have he : (double U).hom ((coprod.inr : U.toScheme ⟶ (double U).left) p) = U.ι p :=
      congrArg (fun f : U.toScheme ⟶ S => f p) (coprod.inr_desc (𝟙 S) U.ι)
    rw [he]
    exact p.property

private def labelOpen {T : Scheme.{u}} (χ : T → Bool) (hχ : Continuous χ) (b : Bool) : T.Opens :=
  ⟨χ ⁻¹' {b}, (isOpen_discrete {b}).preimage hχ⟩

private def labelColimit {T : Scheme.{u}} (χ : T → Bool) (hχ : Continuous χ) :
    IsColimit (BinaryCofan.mk (labelOpen χ hχ false).ι (labelOpen χ hχ true).ι) :=
  (nonempty_isColimit_binaryCofanMk_of_isCompl _ _ (by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    constructor
    · rw [disjoint_iff]
      ext x
      cases h : χ x <;> simp [labelOpen, h]
    · rw [codisjoint_iff]
      ext x
      cases h : χ x <;> simp [labelOpen, h])).some

private def labelled {S : Scheme.{u}} {U : S.Opens} (T : Over S)
    (χ : T.left → Bool) (hχ : Continuous χ) (hU : ∀ x, χ x = true → T.hom x ∈ U) :
    { f : T ⟶ double U // ∀ x, label (U := U) (f.left x) = χ x } := by
  let A := labelOpen χ hχ false
  let B := labelOpen χ hχ true
  let b : B.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (B.ι ≫ T.hom) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨T.hom (B.ι x), hU (B.ι x) x.property⟩, rfl⟩)
  let fA : A.toScheme ⟶ (double U).left := A.ι ≫ T.hom ≫ coprod.inl
  let fB : B.toScheme ⟶ (double U).left := b ≫ coprod.inr
  let d : BinaryCofan A.toScheme B.toScheme := BinaryCofan.mk fA fB
  let e : T.left ⟶ (double U).left := (labelColimit χ hχ).desc d
  have hl : A.ι ≫ e = fA := (labelColimit χ hχ).fac d ⟨WalkingPair.left⟩
  have hr : B.ι ≫ e = fB := (labelColimit χ hχ).fac d ⟨WalkingPair.right⟩
  refine ⟨Over.homMk e ?_, ?_⟩
  · apply BinaryCofan.IsColimit.hom_ext (labelColimit χ hχ)
    · change A.ι ≫ (e ≫ (double U).hom) = A.ι ≫ T.hom
      rw [← Category.assoc, hl]
      have hA : (coprod.inl : S ⟶ (double U).left) ≫ (double U).hom = 𝟙 S :=
        coprod.inl_desc (𝟙 S) U.ι
      simp only [fA, Category.assoc, hA, Category.comp_id]
    · change B.ι ≫ (e ≫ (double U).hom) = B.ι ≫ T.hom
      rw [← Category.assoc, hr]
      have hB : (coprod.inr : U.toScheme ⟶ (double U).left) ≫ (double U).hom = U.ι :=
        coprod.inr_desc (𝟙 S) U.ι
      simpa only [fB, Category.assoc, hB, b] using IsOpenImmersion.lift_fac U.ι (B.ι ≫ T.hom) _
  · intro x
    change label (U := U) (e x) = χ x
    cases hx : χ x
    · let y : A.toScheme := ⟨x, hx⟩
      have he : e x = fA y :=
        congrArg (fun k : A.toScheme ⟶ (double U).left => k y) hl
      rw [he]
      simpa only [fA, Scheme.Hom.comp_apply] using
        label_inl (U := U) (T.hom (A.ι y))
    · let y : B.toScheme := ⟨x, hx⟩
      have he : e x = fB y :=
        congrArg (fun k : B.toScheme ⟶ (double U).left => k y) hr
      rw [he]
      simpa only [fB, Scheme.Hom.comp_apply] using label_inr (U := U) (b y)

private theorem eq_of_same_branch {A S Y T : Scheme.{u}} (j : A ⟶ Y) (π : Y ⟶ S)
    [IsOpenImmersion j] [Mono (j ≫ π)] (f g : T ⟶ Y)
    (hf : Set.range f ⊆ Set.range j) (hg : Set.range g ⊆ Set.range j)
    (h : f ≫ π = g ≫ π) : f = g := by
  let a := IsOpenImmersion.lift j f hf
  let b := IsOpenImmersion.lift j g hg
  have ha : a ≫ j = f := IsOpenImmersion.lift_fac j f hf
  have hb : b ≫ j = g := IsOpenImmersion.lift_fac j g hg
  have hab : a = b := by
    rw [← cancel_mono (j ≫ π), ← Category.assoc, ← Category.assoc, ha, hb, h]
  rw [← ha, ← hb, hab]

private theorem mem_inl_of_label {S : Scheme.{u}} {U : S.Opens} {x : (double U).left}
    (h : label (U := U) x = false) : x ∈ Set.range (coprod.inl : S ⟶ (double U).left) := by
  obtain ⟨p | p, rfl⟩ := (coprodMk S U.toScheme).surjective x
  · exact ⟨p, (coprodMk_inl S U.toScheme p).symm⟩
  · simp [label_inr] at h

private theorem mem_inr_of_label {S : Scheme.{u}} {U : S.Opens} {x : (double U).left}
    (h : label (U := U) x = true) : x ∈ Set.range (coprod.inr : U.toScheme ⟶ (double U).left) := by
  obtain ⟨p | p, rfl⟩ := (coprodMk S U.toScheme).surjective x
  · simp [label_inl] at h
  · exact ⟨p, (coprodMk_inr S U.toScheme p).symm⟩

private theorem label_ext {S : Scheme.{u}} {U : S.Opens} {T : Over S}
    (f g : T ⟶ double U) (h : ∀ x, label (U := U) (f.left x) = label (U := U) (g.left x)) :
    f = g := by
  apply Over.OverMorphism.ext
  let χ : T.left → Bool := fun x => label (U := U) (f.left x)
  have hχ : Continuous χ := label_continuous.comp f.left.continuous
  have hbranch (b : Bool) (k : T ⟶ double U)
      (hk : ∀ x, label (U := U) (k.left x) = χ x)
      (x : (labelOpen χ hχ b).toScheme) :
      label (U := U) (((labelOpen χ hχ b).ι ≫ k.left) x) = b := by
    rw [Scheme.Hom.comp_apply, hk]
    exact x.property
  have hw (b : Bool) :
      ((labelOpen χ hχ b).ι ≫ f.left) ≫ (double U).hom =
        ((labelOpen χ hχ b).ι ≫ g.left) ≫ (double U).hom := by
    rw [Category.assoc, Category.assoc, f.w, g.w]
  apply (labelColimit χ hχ).hom_ext
  rintro ⟨⟨⟩⟩
  · let l : S ⟶ (double U).left := coprod.inl
    haveI : IsOpenImmersion l := by dsimp [l]; infer_instance
    haveI : Mono (l ≫ (double U).hom) := by
      change Mono ((coprod.inl : S ⟶ S ⨿ U.toScheme) ≫ coprod.desc (𝟙 S) U.ι)
      rw [coprod.inl_desc]
      infer_instance
    apply eq_of_same_branch l (double U).hom
    · rintro _ ⟨x, rfl⟩
      exact mem_inl_of_label (hbranch false f (fun _ => rfl) x)
    · rintro _ ⟨x, rfl⟩
      exact mem_inl_of_label (hbranch false g (fun x => (h x).symm) x)
    · exact hw false
  · let r : U.toScheme ⟶ (double U).left := coprod.inr
    haveI : IsOpenImmersion r := by dsimp [r]; infer_instance
    haveI : Mono (r ≫ (double U).hom) := by
      change Mono ((coprod.inr : U.toScheme ⟶ S ⨿ U.toScheme) ≫ coprod.desc (𝟙 S) U.ι)
      rw [coprod.inr_desc]
      infer_instance
    apply eq_of_same_branch r (double U).hom
    · rintro _ ⟨x, rfl⟩
      exact mem_inr_of_label (hbranch true f (fun _ => rfl) x)
    · rintro _ ⟨x, rfl⟩
      exact mem_inr_of_label (hbranch true g (fun x => (h x).symm) x)
    · exact hw true

open Opposite
open scoped MonObj

/-- The locally constant labels permitted over a test scheme. -/
private def profiles {S : Scheme.{u}} (U : S.Opens) (T : Over S) :
    AddSubgroup C(T.left, Bool) where
  carrier := { f | ∀ x, f x = true → T.hom x ∈ U }
  zero_mem' := by simp [Bool.zero_eq_false]
  add_mem' := by
    intro f g hf hg x hx
    by_contra hn
    have hfx : f x = false := by
      cases h : f x <;> simp_all
    have hgx : g x = false := by
      cases h : g x <;> simp_all
    simp [ContinuousMap.add_apply, Bool.add_eq_xor, hfx, hgx] at hx
  neg_mem' := by
    intro f hf x hx
    exact hf x (by simpa [Bool.neg_eq_id] using hx)

private def profileFunctor {S : Scheme.{u}} (U : S.Opens) : (Over S)ᵒᵖ ⥤ GrpCat where
  obj T := GrpCat.of (Multiplicative (profiles U T.unop))
  map {T V} f := GrpCat.ofHom {
    toFun := fun g => Multiplicative.ofAdd
      ⟨g.toAdd.1.comp ⟨f.unop.left, f.unop.left.continuous⟩, fun x hx => by
        have hw := congrArg (fun k : V.unop.left ⟶ S => k x) f.unop.w
        rw [Scheme.Hom.comp_apply] at hw
        rw [← hw]
        exact g.toAdd.2 _ hx⟩
    map_one' := by rfl
    map_mul' := by intros; rfl }
  map_id := by intros; rfl
  map_comp := by intros; rfl

private def representProfiles {S : Scheme.{u}} (U : S.Opens) :
    (profileFunctor U ⋙ forget _).RepresentableBy (double U) where
  homEquiv {T} := Equiv.ofBijective (fun f => Multiplicative.ofAdd
    ⟨⟨fun x => label (U := U) (f.left x), label_continuous.comp f.left.continuous⟩,
      fun x hx => by
        have hw := congrArg (fun k : T.left ⟶ S => k x) f.w
        rw [Scheme.Hom.comp_apply] at hw
        rw [← hw]
        exact hom_mem_of_label hx⟩) (by
    constructor
    · intro f g h
      apply label_ext
      intro x
      exact congrArg (fun p : Multiplicative (profiles U T) => p.toAdd.1 x) h
    · intro p
      let l := labelled (U := U) T p.toAdd.1 p.toAdd.1.continuous p.toAdd.2
      refine ⟨l.1, ?_⟩
      change Multiplicative.ofAdd _ = Multiplicative.ofAdd p.toAdd
      congr 1
      apply Subtype.ext
      ext x
      exact l.2 x)
  homEquiv_comp := by intros; rfl

private abbrev doubleGroup {S : Scheme.{u}} (U : S.Opens) : Grp (Over S) :=
  { X := double U, grp := GrpObj.ofRepresentableBy _ (profileFunctor U) (representProfiles U) }

private abbrev doubleUnit {S : Scheme.{u}} (U : S.Opens) : 𝟙_ (Over S) ⟶ double U :=
  @MonObj.one (Over S) _ _ (double U) (doubleGroup U).grp.toMonObj

private abbrev doubleMul {S : Scheme.{u}} (U : S.Opens) : double U ⊗ double U ⟶ double U :=
  @MonObj.mul (Over S) _ _ (double U) (doubleGroup U).grp.toMonObj

private theorem label_one {S : Scheme.{u}} (U : S.Opens) (x : (𝟙_ (Over S)).left) :
    label (U := U) ((doubleUnit U).left x) = false := by
  let α := representProfiles U
  change ((α.homEquiv (α.homEquiv.symm 1)).toAdd.1 x : Bool) = false
  rw [Equiv.apply_symm_apply]
  rfl

private theorem label_mul {S : Scheme.{u}} (U : S.Opens)
    (x : (double U ⊗ double U).left) :
    label (U := U) ((doubleMul U).left x) =
      label (U := U) ((CartesianMonoidalCategory.fst (double U) (double U)).left x) +
      label (U := U) ((CartesianMonoidalCategory.snd (double U) (double U)).left x) := by
  let α := representProfiles U
  change ((α.homEquiv (α.homEquiv.symm _)).toAdd.1 x : Bool) = _
  rw [Equiv.apply_symm_apply]
  rfl

private def inclusion {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) :
    double U ⟶ double V :=
  Over.homMk (coprod.map (𝟙 S) (S.homOfLE h)) (by
    apply coprod.hom_ext <;> simp [double])

private theorem inclusion_inl {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) (p : S) :
    (inclusion h).left ((coprod.inl : S ⟶ (double U).left) p) =
      (coprod.inl : S ⟶ (double V).left) p := by
  change ((coprod.inl : S ⟶ (double U).left) ≫ coprod.map (𝟙 S) (S.homOfLE h)) p = _
  rw [coprod.inl_map, Category.id_comp]

private theorem inclusion_inr {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) (p : U.toScheme) :
    (inclusion h).left ((coprod.inr : U.toScheme ⟶ (double U).left) p) =
      (coprod.inr : V.toScheme ⟶ (double V).left) (S.homOfLE h p) := by
  change ((coprod.inr : U.toScheme ⟶ (double U).left) ≫ coprod.map (𝟙 S) (S.homOfLE h)) p = _
  rw [coprod.inr_map, Scheme.Hom.comp_apply]

private theorem label_inclusion {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) (x : (double U).left) :
    label (U := V) ((inclusion h).left x) = label (U := U) x := by
  obtain ⟨p | p, rfl⟩ := (coprodMk S U.toScheme).surjective x
  · rw [coprodMk_inl, inclusion_inl, label_inl, label_inl]
  · rw [coprodMk_inr, inclusion_inr, label_inr, label_inr]

private def inclusionGroup {S : Scheme.{u}} {U V : S.Opens} (h : U ≤ V) :
    doubleGroup U ⟶ doubleGroup V :=
  Grp.homMk'' (inclusion h)
    (by
      apply label_ext
      intro x
      change label (U := V) ((inclusion h).left ((doubleUnit U).left x)) =
        label (U := V) ((doubleUnit V).left x)
      rw [label_inclusion, label_one, label_one])
    (by
      apply label_ext
      intro x
      let k := (inclusion h ⊗ₘ inclusion h).left
      change label (U := V) ((inclusion h).left ((doubleMul U).left x)) =
        label (U := V) ((doubleMul V).left (k x))
      rw [label_inclusion, label_mul, label_mul]
      rw [Over.fst_left, Over.snd_left, Over.fst_left, Over.snd_left]
      change _ + _ = label (U := V) ((k ≫ pullback.fst (double V).hom (double V).hom) x) +
        label (U := V) ((k ≫ pullback.snd (double V).hom (double V).hom) x)
      have hf : k ≫ pullback.fst (double V).hom (double V).hom =
          pullback.fst (double U).hom (double U).hom ≫ (inclusion h).left :=
        Over.tensorHom_left_fst (double V).hom (double V).hom (inclusion h) (inclusion h)
      have hs : k ≫ pullback.snd (double V).hom (double V).hom =
          pullback.snd (double U).hom (double U).hom ≫ (inclusion h).left :=
        Over.tensorHom_left_snd (double V).hom (double V).hom (inclusion h) (inclusion h)
      rw [hf, hs]
      simp only [Scheme.Hom.comp_apply, label_inclusion])

private abbrev R := MvPolynomial ℕ (ULift.{u} ℚ)
private abbrev base := Spec (CommRingCat.of R)

private def evaluationPoint (a : ℕ → ULift ℚ) : PrimeSpectrum R :=
  PrimeSpectrum.comap (MvPolynomial.eval a) ⟨⊥, Ideal.isPrime_bot⟩

private def origin : PrimeSpectrum R := evaluationPoint 0

private theorem origin_maximal : origin.asIdeal.IsMaximal := by
  change (Ideal.comap (MvPolynomial.eval (0 : ℕ → ULift ℚ)) (⊥ : Ideal (ULift ℚ))).IsMaximal
  apply Ideal.comap_isMaximal_of_surjective
  intro x
  exact ⟨MvPolynomial.C x, MvPolynomial.eval_C _⟩

private def punctured : base.Opens :=
  ⟨({origin} : Set (PrimeSpectrum R))ᶜ,
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal origin).mpr origin_maximal).isOpen_compl⟩

private theorem mem_evaluationPoint_X (a : ℕ → ULift ℚ) (n : ℕ) :
    MvPolynomial.X n ∈ (evaluationPoint a).asIdeal ↔ a n = 0 := by
  change MvPolynomial.eval a (MvPolynomial.X n) ∈ (⊥ : Ideal (ULift ℚ)) ↔ a n = 0
  simp

private theorem origin_le_of_vars (p : PrimeSpectrum R)
    (h : ∀ n : ℕ, MvPolynomial.X n ∈ p.asIdeal) : origin.asIdeal ≤ p.asIdeal := by
  let q := Ideal.Quotient.mk p.asIdeal
  have he : q = (q.comp MvPolynomial.C).comp (MvPolynomial.eval 0) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [RingHom.comp_apply]
    · intro n
      simp [RingHom.comp_apply, q, Ideal.Quotient.eq_zero_iff_mem, h n]
  intro x hx
  have hx' : MvPolynomial.eval (0 : ℕ → ULift ℚ) x = 0 := hx
  have he' := DFunLike.congr_fun he x
  rw [RingHom.comp_apply, hx', map_zero] at he'
  exact Ideal.Quotient.eq_zero_iff_mem.mp he'

/-- The basic opens of the variables have no finite subcover of the punctured spectrum. -/
private theorem punctured_not_compact : ¬ IsCompact (punctured : Set base) := by
  intro hc
  change IsCompact (({origin} : Set (PrimeSpectrum R))ᶜ) at hc
  let V (i : ℕ) := (PrimeSpectrum.basicOpen (MvPolynomial.X i : R) : Set (PrimeSpectrum R))
  have hcover : ({origin} : Set (PrimeSpectrum R))ᶜ ⊆ ⋃ i, V i := by
    intro p hp
    by_contra hm
    have hvars : ∀ n : ℕ, MvPolynomial.X n ∈ p.asIdeal := fun n => by
      by_contra hx
      exact hm (Set.mem_iUnion.mpr ⟨n, hx⟩)
    have hpe : origin.asIdeal = p.asIdeal :=
      origin_maximal.eq_of_le p.isPrime.ne_top (origin_le_of_vars p hvars)
    apply hp
    exact PrimeSpectrum.ext hpe.symm
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover V (fun i => (PrimeSpectrum.basicOpen _).isOpen) hcover
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
  let a (i : ℕ) : ULift ℚ := if i = n then 1 else 0
  have hpn : evaluationPoint a ≠ origin := by
    intro hp
    have hm : MvPolynomial.X n ∈ origin.asIdeal :=
      (mem_evaluationPoint_X 0 n).mpr rfl
    rw [← hp, mem_evaluationPoint_X] at hm
    simp [a] at hm
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs (show evaluationPoint a ∈ {origin}ᶜ from hpn))
  obtain ⟨hjs, hjV⟩ := Set.mem_iUnion.mp hj
  have hjn : j ≠ n := fun h => hn (h ▸ hjs)
  exact hjV ((mem_evaluationPoint_X a j).mpr (if_neg hjn))

private theorem groupCounterexample :
    ∃ (S : Scheme.{u}) (G H : Grp (Over S)) (g : G.X.left) (i : H ⟶ G),
      IsFinite G.X.hom ∧
        IsOpenImmersion i.hom.hom.left ∧
        Set.range i.hom.hom.left = ({g} : Set G.X.left)ᶜ ∧
        ¬ IsAffineHom H.X.hom := by
  let top : (base.{u}).Opens := ⊤
  let g : (double top).left := (coprod.inr : top.toScheme ⟶ (double top).left) ⟨origin.{u}, trivial⟩
  refine ⟨base.{u}, doubleGroup top, doubleGroup punctured.{u}, g, inclusionGroup le_top, ?_, ?_, ?_, ?_⟩
  · change IsFinite (coprod.desc (𝟙 base.{u}) top.ι)
    have : IsIso top.ι := (show IsIso (base.{u}).topIso.hom by infer_instance)
    infer_instance
  · change IsOpenImmersion (coprod.map (𝟙 base.{u}) ((base.{u}).homOfLE (show punctured.{u} ≤ top from le_top)))
    exact IsZariskiLocalAtTarget.coprodMap (P := @IsOpenImmersion) _ _ (by infer_instance)
      (by infer_instance)
  · change Set.range (inclusion (show punctured.{u} ≤ top from le_top)).left = {g}ᶜ
    ext x
    obtain ⟨p | p, rfl⟩ := (coprodMk base.{u} top.toScheme).surjective x
    · rw [coprodMk_inl]
      constructor
      · intro _ hEq
        exact inl_ne_inr _ _ _ _ hEq
      · intro _
        exact ⟨(coprod.inl : base.{u} ⟶ (double punctured.{u}).left) p, inclusion_inl _ _⟩
    · rw [coprodMk_inr]
      have hr (u : (punctured.{u}).toScheme) :
          (inclusion (show punctured.{u} ≤ top from le_top)).left
              ((coprod.inr : (punctured.{u}).toScheme ⟶ (double punctured.{u}).left) u) =
            (coprod.inr : top.toScheme ⟶ (double top).left) ⟨u.1, trivial⟩ := by
        rw [inclusion_inr]
        congr 1
        apply Subtype.ext
        exact Scheme.homOfLE_apply _ _
      constructor
      · rintro ⟨y, hy⟩
        have hlabel := label_inclusion (show punctured.{u} ≤ top from le_top) y
        rw [hy, label_inr] at hlabel
        obtain ⟨z | z, rfl⟩ := (coprodMk base.{u} (punctured.{u}).toScheme).surjective y
        · simp [label_inl] at hlabel
        · rw [coprodMk_inr, hr] at hy
          have he := ((coprod.inr : top.toScheme ⟶ (double top).left).isOpenEmbedding).injective hy
          have hneq : p.1 ≠ origin.{u} := by
            rw [← he]
            exact z.2
          intro he'
          apply hneq
          exact congrArg Subtype.val
            (((coprod.inr : top.toScheme ⟶ (double top).left).isOpenEmbedding).injective he')
      · intro hp
        have hneq : p.1 ≠ origin.{u} := fun h => hp (congrArg (coprod.inr : top.toScheme ⟶ _) (Subtype.ext h))
        exact ⟨(coprod.inr : (punctured.{u}).toScheme ⟶ (double punctured.{u}).left) ⟨p.1, hneq⟩, hr _⟩
  · change ¬ IsAffineHom (coprod.desc (𝟙 base.{u}) (punctured.{u}).ι)
    intro hf
    haveI := hf
    have : IsAffine (base.{u} ⨿ (punctured.{u}).toScheme) :=
      isAffine_of_isAffineHom (coprod.desc (𝟙 base.{u}) (punctured.{u}).ι)
    have hcl : IsClosed (Set.range (coprod.inr : (punctured.{u}).toScheme ⟶ base.{u} ⨿ (punctured.{u}).toScheme)) := by
      rw [← (isCompl_range_inl_inr base.{u} (punctured.{u}).toScheme).compl_eq]
      exact (IsOpenImmersion.isOpen_range (coprod.inl : base.{u} ⟶ base.{u} ⨿ (punctured.{u}).toScheme)).isClosed_compl
    have hc := hcl.isCompact.image (coprod.desc (𝟙 base.{u}) (punctured.{u}).ι).continuous
    rw [← Set.range_comp] at hc
    have hc' : IsCompact (Set.range ((coprod.inr : (punctured.{u}).toScheme ⟶
        base.{u} ⨿ (punctured.{u}).toScheme) ≫ coprod.desc (𝟙 base.{u}) (punctured.{u}).ι)) := hc
    rw [coprod.inr_desc, Scheme.Opens.range_ι] at hc'
    exact punctured_not_compact hc'

end
end OMA.P_mo_142920

theorem OMA.solution : type_of% @OMA.S_mo_142920.main := by
  exact OMA.P_mo_142920.groupCounterexample
