import OMAStatements.S_mo_473788

open CategoryTheory CategoryTheory.Limits OMA.S_mo_473788

theorem OMA.solution : type_of% @OMA.S_mo_473788.main := by
  intro I J _ _ X Y _ _ c d hc hd
  let e := boxCocone c d
  have hx := isColimitOfPreserves (forget TopCat) hc
  have hy := isColimitOfPreserves (forget TopCat) hd
  have hset : IsColimit ((forget TopCat).mapCocone e) := by
    apply Types.FilteredColimit.isColimitOf
    · intro p
      obtain ⟨i, a, ha⟩ := Types.jointly_surjective_of_isColimit hx p.1
      obtain ⟨j, b, hb⟩ := Types.jointly_surjective_of_isColimit hy p.2
      exact ⟨(i, j), (a, b), Prod.ext ha.symm hb.symm⟩
    · intro i j a b hab
      obtain ⟨k, f, g, h⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hx).mp
        (congrArg Prod.fst hab)
      obtain ⟨l, r, s, t⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hy).mp
        (congrArg Prod.snd hab)
      exact ⟨(k,l), (f,r), (g,s), Prod.ext h t⟩
  have iffTest : Nonempty (IsColimit e) ↔ rectangleTest c d := by
    constructor
    · rintro ⟨he⟩ W hW x y hxy
      have ho : IsOpen W := (TopCat.isOpen_iff_of_isColimit e he W).2
        (fun s ↦ hW s.1 s.2)
      obtain ⟨U,V,hU,hV,hxU,hyV,hsub⟩ := isOpen_prod_iff.mp ho x y hxy
      exact ⟨U,V,(TopCat.isOpen_iff_of_isColimit c hc U).1 hU,
        (TopCat.isOpen_iff_of_isColimit d hd V).1 hV,hxU,hyV,hsub⟩
    · intro ht
      apply (TopCat.nonempty_isColimit_iff_eq_coinduced e hset).2
      apply TopologicalSpace.ext
      funext W
      apply propext
      rw [isOpen_iSup_iff]
      constructor
      · intro ho s
        exact (e.ι.app s).hom.continuous.isOpen_preimage W ho
      · intro ho
        apply isOpen_prod_iff.mpr
        intro x y hxy
        obtain ⟨U,V,hU,hV,hxU,hyV,hsub⟩ := ht W (fun i j ↦ ho (i,j)) x y hxy
        exact ⟨U,V,(TopCat.isOpen_iff_of_isColimit c hc U).2 hU,
          (TopCat.isOpen_iff_of_isColimit d hd V).2 hV,hxU,hyV,hsub⟩
  refine ⟨iffTest, ?_⟩
  rintro ⟨i,s,hs⟩ ⟨j,t,ht⟩
  apply iffTest.2
  intro W hW x y hxy
  have h := (s.prodMap t).continuous.isOpen_preimage _ (hW i j)
  have heq : (s.prodMap t) ⁻¹' (Prod.map (c.ι.app i) (d.ι.app j) ⁻¹' W) = W := by
    apply Set.ext
    rintro ⟨a,b⟩
    change (c.ι.app i (s a), d.ι.app j (t b)) ∈ W ↔ (a,b) ∈ W
    rw [hs a, ht b]
  rw [heq] at h
  obtain ⟨U,V,hU,hV,hxU,hyV,hsub⟩ := isOpen_prod_iff.mp h x y hxy
  exact ⟨U,V,(TopCat.isOpen_iff_of_isColimit c hc U).1 hU,
    (TopCat.isOpen_iff_of_isColimit d hd V).1 hV,hxU,hyV,hsub⟩
