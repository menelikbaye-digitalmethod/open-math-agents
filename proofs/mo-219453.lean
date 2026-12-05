import OMAStatements.S_mo_219453

namespace OMA.S_mo_219453

open CategoryTheory MulAction

universe u v w t

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- The stabilizer formulation of the fixed-point/orbit comparison. -/
private def ContainsFactor (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  ∀ L : Subgroup (G × H), (∀ h : H, ∃ g : G, (g, h) ∈ L) →
    ∀ h : H, ((1, h) : G × H) ∈ L

private theorem commute_iff_contains :
    FixedOrbitsCommute G H ↔ ContainsFactor G H := by
  constructor
  · intro comm L covers
    let x : (G × H) ⧸ L := QuotientGroup.mk 1
    have orbit_eq (h : H) : ∃ g : G, ((1, h) : G × H) • x = ((g, 1) : G × H) • x := by
      obtain ⟨g, hg⟩ := covers h
      refine ⟨g⁻¹, Eq.symm ?_⟩
      simp only [x, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      exact QuotientGroup.eq.mpr (by simpa [Prod.mul_def] using hg)
    intro h
    have hh := (comm _ x orbit_eq h).symm
    simp only [x, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at hh
    simpa using QuotientGroup.eq.mp hh
  · intro rect X _ x stable h
    let L := stabilizer (G × H) x
    apply rect L _ h
    intro k
    obtain ⟨g, hg⟩ := stable k
    refine ⟨g⁻¹, ?_⟩
    change ((g⁻¹, k) : G × H) • x = x
    calc
      _ = ((g⁻¹, 1) : G × H) • (((1, k) : G × H) • x) := by
        rw [← mul_smul]; simp
      _ = x := by
        rw [hg, ← mul_smul]
        simp only [Prod.mk_mul_mk, inv_mul_cancel, mul_one]
        exact one_smul (G × H) x

private theorem contains_iff_noCommon :
    ContainsFactor G H ↔ NoCommonQuotient G H := by
  constructor
  · intro rect K N _ f hf
    let D := f.graph.comap ((MonoidHom.id K).prodMap (QuotientGroup.mk' N))
    let L := D.map (K.subtype.prodMap (MonoidHom.id H))
    have covers (h : H) : ∃ g : G, (g, h) ∈ L := by
      obtain ⟨k, hk⟩ := hf (QuotientGroup.mk' N h)
      exact ⟨k, (k, h), hk, rfl⟩
    apply top_unique
    intro h _
    obtain ⟨⟨k, y⟩, hk, he⟩ := rect L covers h
    change f k = QuotientGroup.mk' N y at hk
    change ((k : G), y) = (1, h) at he
    have h1 : k = 1 := Subtype.ext (congrArg Prod.fst he)
    have h2 : y = h := congrArg Prod.snd he
    simpa [h1, h2, QuotientGroup.eq_one_iff] using hk.symm
  · intro free L covers
    let K := L.map (MonoidHom.fst G H)
    let D := L.comap (K.subtype.prodMap (MonoidHom.id H))
    have hfst : Function.Surjective (Prod.fst ∘ D.subtype) := by
      rintro ⟨k, ⟨⟨a, b⟩, hab, rfl⟩⟩
      exact ⟨⟨(⟨a, ⟨(a, b), hab, rfl⟩⟩, b), hab⟩, rfl⟩
    have hsnd : Function.Surjective (Prod.snd ∘ D.subtype) := by
      intro h
      obtain ⟨g, hg⟩ := covers h
      exact ⟨⟨(⟨g, ⟨(g, h), hg, rfl⟩⟩, h), hg⟩, rfl⟩
    let := Subgroup.normal_goursatFst hfst
    let := Subgroup.normal_goursatSnd hsnd
    obtain ⟨e, _⟩ := Subgroup.goursat_surjective hfst hsnd
    have htop := free K D.goursatSnd (e.toMonoidHom.comp (QuotientGroup.mk' _))
      (e.surjective.comp (QuotientGroup.mk'_surjective _))
    intro h
    have hh : h ∈ D.goursatSnd := htop.symm ▸ Subgroup.mem_top h
    exact (Subgroup.mem_goursatSnd (I := D)).mp hh

private theorem coprime_noCommon [Finite G] [Finite H]
    (cop : (Nat.card G).Coprime (Nat.card H)) : NoCommonQuotient G H := by
  intro K N _ f hf
  have hcard : Nat.card (H ⧸ N) = 1 := Nat.eq_one_of_dvd_coprimes cop
    ((Subgroup.card_dvd_of_surjective f hf).trans K.card_subgroup_dvd_card)
    N.card_quotient_dvd_card
  have := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact top_unique fun h _ => (QuotientGroup.eq_one_iff h).mp (Subsingleton.elim _ _)

/-- Apply the commutation result to the second projection of L, so it acts
transitively on that projection's coordinates even when L does not project onto H. -/
private theorem split_of_coprime [Finite G] [Finite H]
    (cop : (Nat.card G).Coprime (Nat.card H)) (L : Subgroup (G × H)) :
    L = (L.map (MonoidHom.fst G H)).prod (L.map (MonoidHom.snd G H)) := by
  let B := L.map (MonoidHom.snd G H)
  have comm : FixedOrbitsCommute G B := (commute_iff_contains.trans contains_iff_noCommon).2
    (coprime_noCommon (cop.coprime_dvd_right B.card_subgroup_dvd_card))
  let D := L.comap ((MonoidHom.id G).prodMap B.subtype)
  have covers (b : B) : ∃ a : G, (a, b) ∈ D := by
    obtain ⟨⟨a, y⟩, ha, hy⟩ := b.property
    change y = (b : H) at hy
    exact ⟨a, show (a, (b : H)) ∈ L from hy ▸ ha⟩
  have axis (h : H) (hh : h ∈ B) : ((1, h) : G × H) ∈ L :=
    commute_iff_contains.mp comm D covers ⟨h, hh⟩
  apply le_antisymm
  · intro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  · rintro ⟨g, h⟩ ⟨⟨⟨a, b⟩, hab, rfl⟩, hh⟩
    have hb : b ∈ B := ⟨(a, b), hab, rfl⟩
    have ha : (a, (1 : H)) ∈ L := by
      simpa [Prod.mul_def] using L.mul_mem hab (L.inv_mem (axis b hb))
    simpa using L.mul_mem ha (axis h hh)

private theorem finite_orbits_limit (G : Type u) [Group G] [Finite G] :
    OrbitsCommuteWithCofilteredLimits.{u,v,w,t} G := by
  intro J _ _ F _ equiv q compat
  let S : Subfunctor F :=
    { obj := fun j => {x | Quotient.mk _ x = q j}
      map := fun f _ hx => compat f _ hx }
  have (j : J) : Nonempty (S.toFunctor.obj j) :=
    ⟨⟨(q j).out, Quotient.out_eq _⟩⟩
  have (j : J) : Finite (S.toFunctor.obj j) := by
    let x := (q j).out
    let f (g : G) : S.toFunctor.obj j :=
      ⟨g • x, orbitRel.Quotient.quotient_smul_eq.trans (Quotient.out_eq _)⟩
    apply Finite.of_surjective f
    intro y
    have hy : Quotient.mk (orbitRel G _) y.val = Quotient.mk _ x :=
      y.property.trans (Quotient.out_eq _).symm
    obtain ⟨g, hg⟩ := Quotient.exact hy
    exact ⟨g, Subtype.ext hg⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system S.toFunctor
  let a : F.sections := ⟨fun j => (s j).val, fun f => congrArg Subtype.val (hs f)⟩
  refine ⟨a, fun j => (s j).property, ?_⟩
  intro r hr
  -- Transporters form a subfunctor of the constant functor on the finite group.
  let T : Subfunctor ((Functor.const J).obj G) :=
    { obj := fun j => {g : G | g • a.val j = r.val j}
      map := by
        intro i j f g hg
        change G at g
        change g • a.val j = r.val j
        change g • a.val i = r.val i at hg
        rw [← a.property f, ← r.property f, ← equiv, hg] }
  have (j : J) : Finite (T.toFunctor.obj j) :=
    inferInstanceAs (Finite {g : G // g • a.val j = r.val j})
  have (j : J) : Nonempty (T.toFunctor.obj j) := by
    obtain ⟨g, hg⟩ := Quotient.exact ((hr j).trans (s j).property.symm)
    exact ⟨⟨g, hg⟩⟩
  obtain ⟨b, hb⟩ := nonempty_sections_of_finite_cofiltered_system T.toFunctor
  let : Nonempty J := IsCofiltered.nonempty
  let i := Classical.arbitrary J
  refine ⟨(b i).val, fun j => ?_⟩
  obtain ⟨k, fi, fj, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  have hi : (b k).val = (b i).val := congrArg Subtype.val (hb fi)
  have hj : (b k).val = (b j).val := congrArg Subtype.val (hb fj)
  rw [← hi, hj]
  exact (b j).property

private theorem profinite_orbits (G : Type u) [Group G] [Finite G] (X : Type w)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    CompactSpace (orbitRel.Quotient G X) ∧ T2Space (orbitRel.Quotient G X) ∧
      TotallyDisconnectedSpace (orbitRel.Quotient G X) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  refine @TotallySeparatedSpace.totallyDisconnectedSpace _ _ ?_
  apply totallySeparatedSpace_of_t0_of_basis_clopen
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun U hU => (show IsClopen U from hU).isOpen)
  let p := Quotient.mk (orbitRel G X)
  have hp := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)
  rintro ⟨x⟩ U hx hU
  obtain ⟨V, hV, hxV, hVU⟩ :=
    compact_exists_isClopen_in_isOpen (hU.preimage hp.continuous) (show x ∈ p ⁻¹' U from hx)
  exact ⟨p '' V, ⟨(hV.isClosed.isCompact.image hp.continuous).isClosed,
    hp.isOpenMap V hV.isOpen⟩, ⟨x, hxV, rfl⟩, Set.image_subset_iff.mpr hVU⟩

end OMA.S_mo_219453

open OMA.S_mo_219453 in
theorem OMA.solution : type_of% @OMA.S_mo_219453.main :=
  ⟨fun _ _ _ _ => commute_iff_contains.trans contains_iff_noCommon,
   fun _ _ _ _ _ _ => split_of_coprime, finite_orbits_limit, profinite_orbits⟩
