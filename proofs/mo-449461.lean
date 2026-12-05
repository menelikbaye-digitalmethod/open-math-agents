import OMAStatements.S_mo_449461
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_449461
universe w v u
private theorem transportCompact {C D : Type u} [Category.{v} C] [Category.{v} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (hr : ContinuousSums.{w} R)
    {a : C} (ha : Compact.{w} a) : Compact.{w} (L.obj a) := by
  intro I Y c hc f
  let d := Cofan.mk (R.obj c.pt) (fun i => R.map (c.inj i))
  obtain ⟨s, hs⟩ := ha I _ d (hr I Y c hc).some (adj.homEquiv _ _ f)
  refine ⟨s, fun T g h e => (adj.homEquiv _ _).injective ?_⟩
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
  apply hs
  intro i hi
  change R.map _ ≫ R.map g = R.map _ ≫ R.map h
  simpa only [← R.map_comp] using congrArg R.map (e i hi)

private theorem joinCompact {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
    {a b : C} (ha : Compact.{w} a) (hb : Compact.{w} b) : Compact.{w} (a ⊞ b) := by
  classical
  intro I Y c hc f
  obtain ⟨s, hs⟩ := ha I Y c hc (biprod.inl ≫ f)
  obtain ⟨t, ht⟩ := hb I Y c hc (biprod.inr ≫ f)
  refine ⟨s ∪ t, fun T g h e => ?_⟩
  apply biprod.hom_ext'
  · simpa using hs T g h (fun i hi => e i (Finset.mem_union_left _ hi))
  · simpa using ht T g h (fun i hi => e i (Finset.mem_union_right _ hi))

private theorem restrictZero {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (shiftIso : ∀ (M : D) (n : ℤ), R.obj (M⟦n⟧) ≅ (R.obj M)⟦n⟧)
    {a : C} (ga : Generates a) (M : D) (van : ∀ n : ℤ, Subsingleton (L.obj a ⟶ M⟦n⟧)) : IsZero (R.obj M) := by
  apply ga
  intro n
  haveI := van n
  let e := (adj.homEquiv a (M⟦n⟧)).trans (Iso.homCongr (Iso.refl a) (shiftIso M n))
  exact e.symm.injective.subsingleton

theorem OMA.solution : type_of% @OMA.S_mo_449461.main := by
  intro U Z X _ _ _ _ _ _ _ _ _ _ _ _ _ J R I S aj ai hj hi sj si detect a b ca cb ga gb
  refine ⟨joinCompact (transportCompact aj hj ca) (transportCompact ai hi cb), ?_⟩
  intro M h
  apply detect
  · apply restrictZero aj sj ga
    intro n
    constructor
    intro f g
    have e := (h n).elim (biprod.desc f (0 : I.obj b ⟶ M⟦n⟧)) (biprod.desc g 0)
    simpa using congrArg (fun k => biprod.inl ≫ k) e
  · apply restrictZero ai si gb
    intro n
    constructor
    intro f g
    have e := (h n).elim (biprod.desc (0 : J.obj a ⟶ M⟦n⟧) f) (biprod.desc 0 g)
    simpa using congrArg (fun k => biprod.inr ≫ k) e
