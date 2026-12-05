import OMAStatements.S_mo_286293

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.HasZeroObject HomotopicalAlgebra
open scoped ZeroObject

namespace OMA.S_mo_286293

universe u v

variable {M : Type u} [Category.{v} M] [ModelCategory M]

private theorem replacementExists (S : Square M) : Nonempty (SquareReplacement S) := by
  let a := MorphismProperty.factorizationData (cofibrations M) (trivialFibrations M)
    (initial.to S.X')
  let b := MorphismProperty.factorizationData (cofibrations M) (trivialFibrations M)
    (a.p ≫ S.f')
  let c := MorphismProperty.factorizationData (cofibrations M) (trivialFibrations M)
    (a.p ≫ S.u₀)
  have compatible : b.i ≫ (b.p ≫ S.u₁) = c.i ≫ (c.p ≫ S.f) := by
    rw [b.fac_assoc, c.fac_assoc, Category.assoc, Category.assoc, S.comm.w]
  let d := MorphismProperty.factorizationData (cofibrations M) (trivialFibrations M)
    (pushout.desc (b.p ≫ S.u₁) (c.p ≫ S.f) compatible)
  let T : Square M :=
    { X' := a.Z
      Y' := b.Z
      X := c.Z
      Y := d.Z
      f' := b.i
      u₀ := c.i
      u₁ := pushout.inl b.i c.i ≫ d.i
      f := pushout.inr b.i c.i ≫ d.i
      comm := ⟨pushout.condition_assoc _⟩ }
  have latching : T.latchingMap = d.i := by
    change pushout.desc (pushout.inl b.i c.i ≫ d.i) (pushout.inr b.i c.i ≫ d.i) _ = d.i
    exact pushout.hom_ext (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
  refine ⟨{
    model := T
    toX' := a.p
    toY' := b.p
    toX := c.p
    toY := d.p
    weakX' := ⟨a.hp.2⟩
    weakY' := ⟨b.hp.2⟩
    weakX := ⟨c.hp.2⟩
    weakY := ⟨d.hp.2⟩
    topComm := b.fac
    leftComm := c.fac
    rightComm := ?_
    bottomComm := ?_
    cofX' := ?_
    cofTop := ⟨b.hi⟩
    cofLeft := ⟨c.hi⟩
    cofLatching := latching.symm ▸ (show Cofibration d.i from ⟨d.hi⟩) }⟩
  · change (pushout.inl b.i c.i ≫ d.i) ≫ d.p = b.p ≫ S.u₁
    rw [Category.assoc, d.fac, pushout.inl_desc]
  · change (pushout.inr b.i c.i ≫ d.i) ≫ d.p = c.p ≫ S.f
    rw [Category.assoc, d.fac, pushout.inr_desc]
  · change Cofibration (initial.to a.Z)
    rw [Subsingleton.elim (initial.to a.Z) a.i]
    exact ⟨a.hi⟩

variable [HasZeroObject M]

private noncomputable abbrev cofiber {A B : M} (i : A ⟶ B) : M :=
  pushout i (zeroIsTerminal.from A)

private noncomputable abbrev cofiberι {A B : M} (i : A ⟶ B) : B ⟶ cofiber i :=
  pushout.inl i (zeroIsTerminal.from A)

private theorem cofiberPushout {A B : M} (i : A ⟶ B) :
    IsPushout i (zeroIsTerminal.from A) (cofiberι i) (zeroIsInitial.to (cofiber i)) := by
  rw [Subsingleton.elim (zeroIsInitial.to (cofiber i)) (pushout.inr i (zeroIsTerminal.from A))]
  exact IsPushout.of_hasPushout _ _

private theorem modeledCofiber {A B : M} (i : A ⟶ B) [IsCofibrant A] [Cofibration i] :
    CofiberSequenceModel i (cofiberι i) :=
  ⟨inferInstance, inferInstance, cofiberPushout i⟩

private theorem cofiberCofibrant {A B : M} (i : A ⟶ B) [Cofibration i] :
    IsCofibrant (cofiber i) := by
  have : IsCofibrant (0 : M) :=
    (isCofibrant_iff_of_isInitial (𝟙 (0 : M)) zeroIsInitial).2 inferInstance
  exact isCofibrant_of_cofibration (pushout.inr i (zeroIsTerminal.from A))

-- P is the pushout of the two edges out of A. The cofiber of k is the total cofiber.
-- Cancel the pushout squares in succession to get the cofiber sequence on the right.
private theorem iteratedCofiber {A B C D P : M}
    {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D}
    {iB : B ⟶ P} {iC : C ⟶ P} (p : IsPushout t l iB iC)
    {k : P ⟶ D} (hB : iB ≫ k = r) (hC : iC ≫ k = b) (hk : Cofibration k) :
    ∃ (u : cofiber t ⟶ cofiber b) (v : cofiber b ⟶ cofiber k),
      CommSq (cofiberι t) r u (cofiberι b) ∧ Cofibration u ∧
        IsPushout u (zeroIsTerminal.from (cofiber t)) v (zeroIsInitial.to (cofiber k)) ∧
          cofiberι b ≫ v = cofiberι k := by
  have outerTop : IsPushout t (l ≫ zeroIsTerminal.from C) (cofiberι t)
      (zeroIsInitial.to (cofiber t)) := by
    rw [Subsingleton.elim (l ≫ zeroIsTerminal.from C) (zeroIsTerminal.from A)]
    exact cofiberPushout t
  obtain ⟨a, ha, haB⟩ : ∃ a : P ⟶ cofiber t,
      IsPushout iC (zeroIsTerminal.from C) a (zeroIsInitial.to (cofiber t)) ∧
        iB ≫ a = cofiberι t := by
    refine ⟨_, outerTop.of_top' p, ?_⟩
    exact p.inl_desc _ _ _
  have outerBottom : IsPushout (iC ≫ k) (zeroIsTerminal.from C) (cofiberι b)
      (zeroIsInitial.to (cofiber b)) := by
    rw [hC]
    exact cofiberPushout b
  obtain ⟨u, hu⟩ : ∃ u : cofiber t ⟶ cofiber b,
      IsPushout k a (cofiberι b) u :=
    ⟨_, outerBottom.of_left' ha⟩
  have naturality : CommSq (cofiberι t) r u (cofiberι b) := by
    constructor
    simpa only [← Category.assoc, hB, haB] using congrArg (iB ≫ ·) hu.w.symm
  have outerTotal : IsPushout k (a ≫ zeroIsTerminal.from (cofiber t)) (cofiberι k)
      (zeroIsInitial.to (cofiber k)) := by
    rw [Subsingleton.elim (a ≫ zeroIsTerminal.from (cofiber t)) (zeroIsTerminal.from P)]
    exact cofiberPushout k
  refine ⟨u, _, naturality, ⟨(cofibrations M).of_isPushout hu.flip hk.mem⟩,
    outerTotal.of_top' hu, ?_⟩
  exact hu.inl_desc _ _ _

private theorem completionExists {S : Square M} (R : SquareReplacement S) :
    Nonempty (CofiberCompletion R.model) := by
  let T := R.model
  let k := T.latchingMap
  let p := IsPushout.of_hasPushout T.f' T.u₀
  have hB : pushout.inl T.f' T.u₀ ≫ k = T.u₁ := pushout.inl_desc _ _ _
  have hC : pushout.inr T.f' T.u₀ ≫ k = T.f := pushout.inr_desc _ _ _
  have hk : Cofibration k := R.cofLatching
  have : IsCofibrant T.X' := R.cofX'
  have : Cofibration T.f' := R.cofTop
  have : Cofibration T.u₀ := R.cofLeft
  have : IsCofibrant T.Y' := isCofibrant_of_cofibration T.f'
  have : IsCofibrant T.X := isCofibrant_of_cofibration T.u₀
  have : Cofibration T.u₁ := by
    rw [← hB]
    infer_instance
  have : Cofibration T.f := by
    rw [← hC]
    infer_instance
  obtain ⟨u₂, v₂, upperRight, hu₂, rightPushout, rightComp⟩ := iteratedCofiber p hB hC hk
  obtain ⟨f'', g'', lowerLeft, hf'', bottomPushout, bottomComp⟩ :=
    iteratedCofiber p.flip hC hB hk
  exact ⟨{
    C' := cofiber T.f'
    C := cofiber T.f
    X'' := cofiber T.u₀
    Y'' := cofiber T.u₁
    C'' := cofiber k
    g' := cofiberι T.f'
    g := cofiberι T.f
    u₂ := u₂
    v₀ := cofiberι T.u₀
    v₁ := cofiberι T.u₁
    f'' := f''
    g'' := g''
    v₂ := v₂
    upperRight := upperRight
    lowerLeft := ⟨lowerLeft.w.symm⟩
    lowerRight := ⟨rightComp.trans bottomComp.symm⟩
    topRow := modeledCofiber T.f'
    middleRow := modeledCofiber T.f
    bottomRow := ⟨cofiberCofibrant T.u₀, hf'', bottomPushout⟩
    leftColumn := modeledCofiber T.u₀
    middleColumn := modeledCofiber T.u₁
    rightColumn := ⟨cofiberCofibrant T.f', hu₂, rightPushout⟩ }⟩

end OMA.S_mo_286293

theorem OMA.solution : type_of% @OMA.S_mo_286293.main := by
  intro M _ _ _ S
  obtain ⟨R⟩ := OMA.S_mo_286293.replacementExists S
  exact ⟨R, OMA.S_mo_286293.completionExists R⟩
