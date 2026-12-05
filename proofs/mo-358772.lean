import OMAStatements.S_mo_358772

namespace OMA.S_mo_358772

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped MonoidalCategory

private inductive Rows
  | apex
  | point (i j : ℕ)

private instance : TopologicalSpace Rows where
  IsOpen U :=
    Rows.apex ∈ U → ∃ n : ℕ, ∀ i : ℕ, n ≤ i → ∀ j : ℕ, Rows.point i j ∈ U
  isOpen_univ := fun _ => ⟨0, fun _ _ _ => trivial⟩
  isOpen_inter U V hu hv h := by
    obtain ⟨m, hm⟩ := hu h.1
    obtain ⟨n, hn⟩ := hv h.2
    exact ⟨max m n, fun i hi j =>
      ⟨hm i ((le_max_left _ _).trans hi) j, hn i ((le_max_right _ _).trans hi) j⟩⟩
  isOpen_sUnion U hU h := by
    obtain ⟨V, hV, hx⟩ := mem_sUnion.mp h
    obtain ⟨n, hn⟩ := hU V hV hx
    exact ⟨n, fun i hi j => mem_sUnion.mpr ⟨V, hV, hn i hi j⟩⟩

private def tail (n : ℕ) : Set Rows :=
  {x | match x with
    | .apex => True
    | .point i _ => n ≤ i}

private theorem open_tail (n : ℕ) : IsOpen (tail n) :=
  fun _ => ⟨n, fun _ hi _ => hi⟩

private theorem open_row_point (i j : ℕ) : IsOpen ({Rows.point i j} : Set Rows) := by
  intro h
  cases h

private abbrev Branches := ℕ × OnePoint ℕ

private inductive Fan
  | apex
  | point (i j : ℕ)

private def collapse (x : Branches) : Fan :=
  match x.2 with
  | .infty => .apex
  | .some j => .point x.1 j

private instance : TopologicalSpace Fan := TopologicalSpace.coinduced collapse inferInstance

private theorem collapse_surjective : Function.Surjective collapse := by
  intro x
  cases x with
  | apex => exact ⟨(0, OnePoint.infty), rfl⟩
  | point i j => exact ⟨(i, OnePoint.some j), rfl⟩

private theorem collapse_quotient : IsQuotientMap collapse :=
  ⟨⟨rfl⟩, collapse_surjective⟩

private def cut : Set (Rows × Fan) :=
  {p | ∃ i j : ℕ, p = (Rows.point i j, Fan.point i j)}ᶜ

private theorem cut_not_open : ¬ IsOpen cut := by
  intro h
  have hxy : (Rows.apex, Fan.apex) ∈ cut := by
    rintro ⟨i, j, hj⟩
    cases congrArg Prod.fst hj
  obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := isOpen_prod_iff.mp h _ _ hxy
  obtain ⟨i, hi⟩ := hU hx
  have hcont : Continuous (fun j : OnePoint ℕ => collapse (i, j)) :=
    collapse_quotient.continuous.comp (continuous_const.prodMk continuous_id)
  have ht := (OnePoint.continuous_iff_from_nat _).mp hcont
  have he := ht.eventually_mem (hV.mem_nhds hy)
  obtain ⟨j, hj⟩ := he.exists
  exact hUV ⟨hi i le_rfl j, hj⟩ ⟨i, j, rfl⟩

private theorem cut_preimage_open :
    IsOpen ((fun p : Rows × Branches => (p.1, collapse p.2)) ⁻¹' cut) := by
  rw [isOpen_prod_iff]
  rintro x ⟨i, y⟩ h
  cases x with
  | apex =>
    refine ⟨tail (i + 1), {i} ×ˢ univ,
      open_tail _, (isOpen_discrete _).prod isOpen_univ, trivial, ⟨rfl, trivial⟩, ?_⟩
    rintro ⟨a, b, z⟩ ⟨ha, hb, _⟩ ⟨k, j, hkj⟩
    have hab : a = Rows.point k j := congrArg Prod.fst hkj
    subst a
    have hi : i + 1 ≤ k := ha
    have hbi : b = i := hb
    subst b
    cases z with
    | infty => cases congrArg Prod.snd hkj
    | coe l =>
      have hz : Fan.point i l = Fan.point k j := congrArg Prod.snd hkj
      cases hz
      omega
  | point k j =>
    let z : Branches := (k, OnePoint.some j)
    have hy : (i, y) ∈ ({z} : Set Branches)ᶜ := by
      intro hy
      have he : (i, y) = z := hy
      apply h
      exact ⟨k, j, congrArg (fun w => (Rows.point k j, collapse w)) he⟩
    refine ⟨{Rows.point k j}, {z}ᶜ, open_row_point k j,
      isClosed_singleton.isOpen_compl, rfl, hy, ?_⟩
    rintro ⟨a, b, w⟩ ⟨ha, hb⟩ ⟨l, t, hlt⟩
    have ha' : a = Rows.point k j := ha
    subst a
    have he : Rows.point k j = Rows.point l t := congrArg Prod.fst hlt
    cases he
    cases w with
    | infty => cases congrArg Prod.snd hlt
    | coe s =>
      have hh : Fan.point b s = Fan.point k j := congrArg Prod.snd hlt
      cases hh
      exact hb rfl

/-- Adjoin a point whose only open neighborhood is the whole space. -/
private inductive Adjoin (X : Type)
  | extra
  | incl (x : X)

private instance {X : Type} [TopologicalSpace X] : TopologicalSpace (Adjoin X) where
  IsOpen U := U = univ ∨ (Adjoin.extra ∉ U ∧ IsOpen (Adjoin.incl ⁻¹' U : Set X))
  isOpen_univ := Or.inl rfl
  isOpen_inter U V hu hv := by
    rcases hu with rfl | hU
    · simpa using hv
    rcases hv with rfl | hV
    · simpa using Or.inr hU
    exact Or.inr ⟨fun h => hU.1 h.1, hU.2.inter hV.2⟩
  isOpen_sUnion S hS := by
    by_cases h : Adjoin.extra ∈ ⋃₀ S
    · obtain ⟨U, hU, hu⟩ := mem_sUnion.mp h
      rcases hS U hU with rfl | hU'
      · exact Or.inl (eq_univ_of_forall fun _ => mem_sUnion.mpr ⟨_, hU, trivial⟩)
      · exact (hU'.1 hu).elim
    · refine Or.inr ⟨h, ?_⟩
      rw [preimage_sUnion]
      refine isOpen_iUnion fun U => isOpen_iUnion fun hU => ?_
      rcases hS U hU with rfl | hU'
      · exact isOpen_univ
      · exact hU'.2

private theorem adjoin_open_of_extra {X : Type} [TopologicalSpace X] {U : Set (Adjoin X)}
    (ho : IsOpen U) (h : Adjoin.extra ∈ U) : U = univ :=
  ho.resolve_right (fun hn => hn.1 h)

private instance {X : Type} [TopologicalSpace X] : CompactSpace (Adjoin X) where
  isCompact_univ := isCompact_iff_finite_subcover.mpr fun U hU hcover => by
    classical
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ (Adjoin.extra : Adjoin X)))
    have hui := adjoin_open_of_extra (hU i) hi
    exact ⟨{i}, by simp [hui]⟩

private theorem adjoin_incl_continuous {X : Type} [TopologicalSpace X] :
    Continuous (Adjoin.incl : X → Adjoin X) := by
  rw [continuous_def]
  intro U hU
  rcases hU with rfl | hU
  · exact isOpen_univ
  · exact hU.2

private theorem adjoin_incl_open {X : Type} [TopologicalSpace X] :
    IsOpenMap (Adjoin.incl : X → Adjoin X) := by
  intro U hU
  refine Or.inr ⟨?_, ?_⟩
  · rintro ⟨x, _, h⟩
    cases h
  · have hp : Adjoin.incl ⁻¹' (Adjoin.incl '' U) = U :=
      preimage_image_eq _ (fun _ _ => Adjoin.incl.inj)
    rwa [hp]

private def adjoinMap {X Y : Type} (f : X → Y) : Adjoin X → Adjoin Y
  | .extra => .extra
  | .incl x => .incl (f x)

private theorem adjoinMap_quotient {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsQuotientMap f) : IsQuotientMap (adjoinMap f) := by
  have hs : Function.Surjective (adjoinMap f) := by
    intro y
    cases y with
    | extra => exact ⟨Adjoin.extra, rfl⟩
    | incl y =>
      obtain ⟨x, rfl⟩ := hf.surjective y
      exact ⟨Adjoin.incl x, rfl⟩
  refine ⟨⟨TopologicalSpace.ext (funext fun U => propext ?_)⟩, hs⟩
  change IsOpen U ↔ IsOpen (adjoinMap f ⁻¹' U)
  constructor
  · intro hU
    rcases hU with rfl | hU
    · exact isOpen_univ
    · exact Or.inr ⟨hU.1, hU.2.preimage hf.continuous⟩
  · intro hU
    rcases hU with hU | hU
    · refine Or.inl (eq_univ_of_forall fun y => ?_)
      obtain ⟨x, rfl⟩ := hs y
      exact show x ∈ adjoinMap f ⁻¹' U from hU ▸ mem_univ x
    · exact Or.inr ⟨hU.1, hf.isCoinducing.isOpen_preimage.mp hU.2⟩

private def calcCut : Set (Adjoin Rows × Adjoin Fan) :=
  Prod.map Adjoin.incl Adjoin.incl '' cut

private theorem calcCut_not_open : ¬ IsOpen calcCut := by
  intro h
  have hc : Continuous (Prod.map Adjoin.incl Adjoin.incl :
      Rows × Fan → Adjoin Rows × Adjoin Fan) :=
    adjoin_incl_continuous.prodMap adjoin_incl_continuous
  have hi : Function.Injective (Prod.map Adjoin.incl Adjoin.incl :
      Rows × Fan → Adjoin Rows × Adjoin Fan) :=
    Function.Injective.prodMap (fun _ _ => Adjoin.incl.inj) (fun _ _ => Adjoin.incl.inj)
  exact cut_not_open (by simpa only [calcCut, preimage_image_eq _ hi] using h.preimage hc)

private theorem calcCut_preimage_open : IsOpen
    (Prod.map id (adjoinMap collapse) ⁻¹' calcCut : Set (Adjoin Rows × Adjoin Branches)) := by
  have hmap : IsOpenMap (Prod.map Adjoin.incl Adjoin.incl :
      Rows × Branches → Adjoin Rows × Adjoin Branches) :=
    adjoin_incl_open.prodMap adjoin_incl_open
  convert hmap _ cut_preimage_open using 1
  ext ⟨x, y⟩
  cases x <;> cases y <;> simp [calcCut, adjoinMap, Prod.map]

private theorem generated_of_test {test : TopCat.{0} → Prop} {X : TopCat.{0}}
    (h : test (TopCat.of (Set.univ : Set X))) : Generated test X := by
  intro A
  refine ⟨fun hA K _ => hA.preimage continuous_subtype_val, fun hA => ?_⟩
  let incl : C(X, (Set.univ : Set X)) := ⟨fun x => ⟨x, trivial⟩,
    continuous_id.subtype_mk _⟩
  exact (hA univ h).preimage incl.continuous

section Category

variable {P : ObjectProperty TopCat.{0}}

private def compactObject (hc : ∀ X : TopCat.{0}, CompactSpace X → P X)
    (X : Type) [TopologicalSpace X] [CompactSpace X] : P.FullSubcategory :=
  ⟨TopCat.of X, hc _ inferInstance⟩

private theorem morphism_ext {A B : P.FullSubcategory} {f g : A ⟶ B}
    (h : ∀ x : A.obj, f.hom x = g.hom x) : f = g := by
  apply ObjectProperty.hom_ext
  apply TopCat.hom_ext
  exact ContinuousMap.ext h

open CartesianMonoidalCategory MonoidalClosed

variable [CartesianMonoidalCategory P.FullSubcategory]

private def pairCoordinates (A B : P.FullSubcategory) : C((A ⊗ B).obj, A.obj × B.obj) :=
  (fst A B).hom.hom.prodMk (snd A B).hom.hom

private theorem pairCoordinates_whisker (A : P.FullSubcategory) {B D : P.FullSubcategory}
    (f : B ⟶ D) (x : (A ⊗ B).obj) :
    pairCoordinates A D ((A ◁ f).hom x) =
      Prod.map id f.hom (pairCoordinates A B x) := by
  have hfst := whiskerLeft_fst A f
  have hsnd := whiskerLeft_snd A f
  exact Prod.ext
    (congrArg (fun g : A ⊗ B ⟶ A => g.hom x) hfst)
    (congrArg (fun g : A ⊗ B ⟶ D => g.hom x) hsnd)

variable (hc : ∀ X : TopCat.{0}, CompactSpace X → P X)

private noncomputable def pairLift (A B : P.FullSubcategory) [CompactSpace A.obj]
    [CompactSpace B.obj] : compactObject hc (A.obj × B.obj) ⟶ A ⊗ B :=
  lift (ObjectProperty.homMk TopCat.prodFst) (ObjectProperty.homMk TopCat.prodSnd)

private theorem pairCoordinates_lift (A B : P.FullSubcategory) [CompactSpace A.obj]
    [CompactSpace B.obj] (x : A.obj × B.obj) :
    pairCoordinates A B ((pairLift hc A B).hom x) = x := by
  have hf : pairLift hc A B ≫ fst A B = ObjectProperty.homMk TopCat.prodFst :=
    lift_fst _ _
  have hs : pairLift hc A B ≫ snd A B = ObjectProperty.homMk TopCat.prodSnd :=
    lift_snd _ _
  exact Prod.ext
    (congrArg (fun g : compactObject hc (A.obj × B.obj) ⟶ A => g.hom x) hf)
    (congrArg (fun g : compactObject hc (A.obj × B.obj) ⟶ B => g.hom x) hs)

include hc
private theorem coordinates_inj (A B : P.FullSubcategory) [CompactSpace A.obj]
    [CompactSpace B.obj] : Function.Injective (pairCoordinates A B) := by
  let r : A ⊗ B ⟶ compactObject hc (A.obj × B.obj) :=
    ObjectProperty.homMk (TopCat.ofHom (pairCoordinates A B))
  have hf : r ≫ pairLift hc A B = 𝟙 (A ⊗ B) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, show pairLift hc A B ≫ fst A B =
          ObjectProperty.homMk TopCat.prodFst from lift_fst _ _]
      apply morphism_ext
      intro x
      rfl
    · rw [Category.assoc, show pairLift hc A B ≫ snd A B =
          ObjectProperty.homMk TopCat.prodSnd from lift_snd _ _]
      apply morphism_ext
      intro x
      rfl
  have hinv (x : (A ⊗ B).obj) :
      (pairLift hc A B).hom (pairCoordinates A B x) = x :=
    congrArg (fun g : A ⊗ B ⟶ A ⊗ B => g.hom x) hf
  intro x y h
  rw [← hinv x, ← hinv y, h]

private theorem quotient_product_open [MonoidalClosed P.FullSubcategory]
    {A B D : P.FullSubcategory} [CompactSpace A.obj] [CompactSpace B.obj]
    [CompactSpace D.obj] (q : B ⟶ D) (hq : IsQuotientMap q.hom)
    {L : P.FullSubcategory} (r s : L ⟶ B) (hrs : r ≫ q = s ≫ q)
    (hrel : ∀ b c : B.obj, q.hom b = q.hom c → ∃ x : L.obj, r.hom x = b ∧ s.hom x = c)
    (V : Set (A.obj × D.obj)) (hV : IsOpen (Prod.map id q.hom ⁻¹' V)) : IsOpen V := by
  let S := compactObject hc Prop
  let f : A ⊗ B ⟶ S := ObjectProperty.homMk <| TopCat.ofHom
    ⟨fun x => Prod.map id q.hom (pairCoordinates A B x) ∈ V,
      continuous_Prop.mpr (hV.preimage (pairCoordinates A B).continuous)⟩
  have heq : A ◁ r ≫ f = A ◁ s ≫ f := by
    apply morphism_ext
    intro x
    change (Prod.map id q.hom (pairCoordinates A B ((A ◁ r).hom x)) ∈ V) =
      (Prod.map id q.hom (pairCoordinates A B ((A ◁ s).hom x)) ∈ V)
    rw [pairCoordinates_whisker, pairCoordinates_whisker]
    have hh := congrArg (fun g : L ⟶ D => g.hom (pairCoordinates A L x).2) hrs
    change q.hom (r.hom (pairCoordinates A L x).2) =
      q.hom (s.hom (pairCoordinates A L x).2) at hh
    simp only [Prod.map, id_eq, hh]
  let g := curry f
  have hgs : r ≫ g = s ≫ g := by
    rw [← curry_natural_left, ← curry_natural_left, heq]
  have hg (b c : B.obj) (h : q.hom b = q.hom c) : g.hom b = g.hom c := by
    obtain ⟨x, hx, hy⟩ := hrel b c h
    exact hx ▸ hy ▸ congrArg (fun k : L ⟶ _ => k.hom x) hgs
  let choose := Function.surjInv hq.surjective
  have hchoose (x : D.obj) : q.hom (choose x) = x := Function.surjInv_eq hq.surjective x
  have hgq (x : B.obj) : g.hom (choose (q.hom x)) = g.hom x := hg _ _ (hchoose _)
  let G : D ⟶ _ := ObjectProperty.homMk <| TopCat.ofHom
    ⟨fun x => g.hom (choose x), hq.continuous_iff.mpr (by
      have he : (fun x : B.obj => g.hom (choose (q.hom x))) = g.hom := funext hgq
      simpa only [Function.comp_def, he] using g.hom.hom.continuous)⟩
  have hG : q ≫ G = g := morphism_ext hgq
  have huncurry : A ◁ q ≫ uncurry G = f := by
    rw [← uncurry_natural_left, hG, uncurry_curry]
  let pullback : C(A.obj × D.obj, Prop) :=
    (uncurry G).hom.hom.comp (pairLift hc A D).hom.hom
  suffices he : (fun x : A.obj × D.obj => x ∈ V) = pullback by
    apply continuous_Prop.mp
    change Continuous (fun x : A.obj × D.obj => x ∈ V)
    rw [he]
    exact pullback.continuous
  funext ⟨a, d⟩
  obtain ⟨b, rfl⟩ := hq.surjective d
  let x := (pairLift hc A B).hom (a, b)
  have hx : pairCoordinates A B x = (a, b) := pairCoordinates_lift hc A B _
  have hy : (A ◁ q).hom x = (pairLift hc A D).hom (a, q.hom b) := by
    apply coordinates_inj hc A D
    rw [pairCoordinates_whisker, hx, pairCoordinates_lift]
    rfl
  have hu := congrArg (fun k : A ⊗ B ⟶ S => k.hom x) huncurry
  change (uncurry G).hom ((A ◁ q).hom x) =
    (Prod.map id q.hom (pairCoordinates A B x) ∈ V) at hu
  rw [hy, hx] at hu
  exact hu.symm

end Category

open CartesianMonoidalCategory MonoidalClosed

variable {P : ObjectProperty TopCat.{0}} in
private theorem not_cartesian_closed_of_compact (hc : ∀ X : TopCat.{0}, CompactSpace X → P X) :
    ¬ IsCartesianClosed P.FullSubcategory := by
  rintro ⟨_, ⟨_⟩⟩
  let A := compactObject hc (Adjoin Rows)
  let B := compactObject hc (Adjoin Branches)
  let D := compactObject hc (Adjoin Fan)
  have hq := adjoinMap_quotient collapse_quotient
  let q : B ⟶ D := ObjectProperty.homMk (TopCat.ofHom ⟨adjoinMap collapse, hq.continuous⟩)
  let Rel := {p : Branches × Branches // collapse p.1 = collapse p.2}
  let : TopologicalSpace Rel := ⊥
  let : DiscreteTopology Rel := ⟨rfl⟩
  let L := compactObject hc (Adjoin Rel)
  have hcon (f : Rel → Branches) : Continuous (adjoinMap f) := by
    rw [continuous_def]
    intro U hU
    rcases hU with rfl | hU
    · exact isOpen_univ
    · exact Or.inr ⟨hU.1, isOpen_discrete _⟩
  let r : L ⟶ B := ObjectProperty.homMk (TopCat.ofHom ⟨_, hcon fun p => p.1.1⟩)
  let s : L ⟶ B := ObjectProperty.homMk (TopCat.ofHom ⟨_, hcon fun p => p.1.2⟩)
  have hrs : r ≫ q = s ≫ q := morphism_ext fun x => by
    cases x with
    | extra => rfl
    | incl p => exact congrArg Adjoin.incl p.property
  have hrel : ∀ b c : B.obj, q.hom b = q.hom c → ∃ x : L.obj, r.hom x = b ∧ s.hom x = c := by
    intro b c h
    cases b <;> cases c
    · exact ⟨Adjoin.extra, rfl, rfl⟩
    · cases h
    · cases h
    · exact ⟨Adjoin.incl ⟨(_, _), Adjoin.incl.inj h⟩, rfl, rfl⟩
  have : CompactSpace A.obj := show CompactSpace (Adjoin Rows) from inferInstance
  have : CompactSpace B.obj := show CompactSpace (Adjoin Branches) from inferInstance
  have : CompactSpace D.obj := show CompactSpace (Adjoin Fan) from inferInstance
  exact calcCut_not_open
    (quotient_product_open hc (A := A) q hq r s hrs hrel calcCut calcCut_preimage_open)


private theorem not_cartesian_closed_of_test {test : TopCat.{0} → Prop}
    (h : ∀ X : TopCat.{0}, CompactSpace X → test X) :
    ¬ IsCartesianClosed (Generated test).FullSubcategory := by
  apply not_cartesian_closed_of_compact
  intro X hX
  apply generated_of_test
  have : CompactSpace (Set.univ : Set X) := isCompact_iff_compactSpace.mp isCompact_univ
  exact h _ inferInstance

/-- The same obstruction applies to the usual countable-compactness test. -/
theorem not_cartesian_closed_countably_compact :
    ¬ IsCartesianClosed (Generated (fun X => CountablyCompactSpace X)).FullSubcategory :=
  not_cartesian_closed_of_test (fun _ _ => inferInstance)

end OMA.S_mo_358772

open OMA.S_mo_358772

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358772.main) :=
  not_cartesian_closed_of_test (fun _ _ => inferInstance)
