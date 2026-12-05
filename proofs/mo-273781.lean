import OMAStatements.S_mo_273781

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.S_mo_273781

noncomputable section

private abbrev Integers := ULift.{u, 0} ℤ
private abbrev Residues := ULift.{u, 0} (ZMod 2)

private abbrev R : CommRingCat.{u} := CommRingCat.of Integers
private abbrev F : CommRingCat.{u} := CommRingCat.of Residues
private abbrev P : CommRingCat.{u} := CommRingCat.of (Residues.{u} × Residues.{u})

private def reduce : R ⟶ F :=
  CommRingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp ((Int.castRingHom (ZMod 2)).comp
      ULift.ringEquiv.toRingHom))

private def diagonal : R ⟶ P :=
  CommRingCat.ofHom (reduce.hom.prod reduce.hom)

private def first : P ⟶ F := CommRingCat.ofHom (RingHom.fst _ _)
private def second : P ⟶ F := CommRingCat.ofHom (RingHom.snd _ _)

private abbrev base : Scheme.{u} := Spec R
private abbrev Y : Over base := Over.mk (Spec.map reduce)
private abbrev Z : Over base := Over.mk (Spec.map diagonal)

private def f : Y.{u} ⟶ Z :=
  Over.homMk (Spec.map first) (by
    change Spec.map first ≫ Spec.map diagonal = Spec.map reduce
    rw [← Spec.map_comp]
    rfl)

private def g : Y.{u} ⟶ Z :=
  Over.homMk (Spec.map second) (by
    change Spec.map second ≫ Spec.map diagonal = Spec.map reduce
    rw [← Spec.map_comp]
    rfl)

private lemma f_ne_g : f.{u} ≠ g := by
  intro h
  have hSpec : Spec.map first.{u} = Spec.map second :=
    congrArg (fun a : Y.{u} ⟶ Z => a.left) h
  have hRing := Spec.map_injective hSpec
  have hValues := congrArg (fun a : P.{u} ⟶ F => a.hom (0, 1)) hRing
  exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg ULift.down hValues)

/-- A map over Spec ℤ from an étale test scheme to the fiber at 2 forces an empty source. -/
private lemma empty_of_map_to_fiber (T : (base.{u}).Etale)
    (a : (Scheme.Etale.forget base).obj T ⟶ Y) : IsEmpty T.left := by
  refine ⟨fun t => ?_⟩
  have : IsDomain Integers.{u} := ULift.ringEquiv.toMulEquiv.isDomain ℤ
  let η : PrimeSpectrum Integers.{u} := ⊥
  have hη : IsGenericPoint (α := base.{u}) η Set.univ := by
    change closure ({η} : Set (PrimeSpectrum Integers.{u})) = Set.univ
    dsimp only [η]
    rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.asIdeal_bot, PrimeSpectrum.zeroLocus_bot]
  let π : T.left ⟶ base := T.hom
  have : Etale π := T.prop
  have hopen : IsOpen (Set.range π) := π.isOpenMap.isOpen_range
  obtain ⟨s, hs⟩ := (hη.mem_open_set_iff hopen).2 ⟨π t, Set.mem_univ _, ⟨t, rfl⟩⟩
  let b : T.left ⟶ Spec F := a.left
  have hcomp : b ≫ Spec.map reduce = π := a.w
  have hpoint : Spec.map reduce (b s) = η := by
    rw [← Scheme.Hom.comp_apply b (Spec.map reduce) s, hcomp]
    exact hs
  have htwo : (2 : Integers.{u}) ∈ η.asIdeal := by
    rw [← hpoint]
    change reduce.{u}.hom 2 ∈ (b s).asIdeal
    have hzero : reduce.{u}.hom 2 = 0 := by
      apply ULift.down_injective
      change ((2 : ℤ) : ZMod 2) = 0
      decide
    rw [hzero]
    exact (b s).asIdeal.zero_mem
  have heq : (2 : Integers.{u}) = 0 := Ideal.mem_bot.mp htwo
  exact (by decide : (2 : ℤ) ≠ 0) (congrArg ULift.down heq)

private lemma big_subcanonical (X : Scheme.{u}) :
    (X.overGrothendieckTopology @Etale).Subcanonical := by
  have : Scheme.etaleTopology.{u}.Subcanonical := by
    refine GrothendieckTopology.Subcanonical.of_le (K := Scheme.fppfTopology) ?_
    exact Precoverage.toGrothendieck_mono
      (Scheme.precoverage_mono fun _ _ h hh => by
        have : Etale h := hh
        exact ⟨inferInstance, inferInstance⟩)
  exact GrothendieckTopology.subcanonical_over Scheme.etaleTopology X

private lemma not_all_equivalences : ¬ (∀ X : Scheme.{u}, (restrict X).IsEquivalence) := by
  intro h
  have := h base.{u}
  let J := base.{u}.overGrothendieckTopology @Etale
  have : J.Subcanonical := big_subcanonical base.{u}
  apply f_ne_g.{u}
  apply J.yoneda.map_injective
  apply (restrict base.{u}).map_injective
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  apply TypeCat.homEquiv.injective
  funext a
  change a ≫ f = a ≫ g
  have := empty_of_map_to_fiber T.unop a
  have hInitial : IsInitial T.unop.left := isInitialOfIsEmpty
  apply (Over.forget base.{u}).map_injective
  exact hInitial.hom_ext _ _

end
end OMA.S_mo_273781

open OMA.S_mo_273781 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273781.main) :=
  not_all_equivalences
