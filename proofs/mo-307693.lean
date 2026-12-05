import OMAStatements.S_mo_307693
import Mathlib

open CategoryTheory Limits Opposite

namespace OMA.MO307693

abbrev Gp : Type := Multiplicative (ZMod 2)

def toG {x y : SingleObj Gp} (f : x ⟶ y) : Gp := f
def ofG {x y : SingleObj Gp} (g : Gp) : x ⟶ y := g

theorem toG_comp {x y z : SingleObj Gp} (f : x ⟶ y) (g : y ⟶ z) :
    toG (f ≫ g) = toG g * toG f := rfl

theorem toG_id (x : SingleObj Gp) : toG (𝟙 x) = 1 := rfl

theorem toG_ofG {x y : SingleObj Gp} (g : Gp) : toG (ofG g : x ⟶ y) = g := rfl

theorem hom_ext' {x y : SingleObj Gp} (f g : x ⟶ y) (h : toG f = toG g) : f = g := h

theorem par {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ SingleObj Gp)
    {j k : J} (f g : j ⟶ k) : toG (F.map f) = toG (F.map g) := by
  have h := congrArg (fun t => toG (F.map t)) (IsFiltered.coeq_condition f g)
  simp only [Functor.map_comp, toG_comp] at h
  exact mul_left_cancel h

theorem indep {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ SingleObj Gp)
    {a j k k' : J} (u : a ⟶ k) (v : j ⟶ k) (u' : a ⟶ k') (v' : j ⟶ k') :
    (toG (F.map u))⁻¹ * toG (F.map v) = (toG (F.map u'))⁻¹ * toG (F.map v') := by
  have h1 := par F (u ≫ IsFiltered.leftToMax k k') (u' ≫ IsFiltered.rightToMax k k')
  have h2 := par F (v ≫ IsFiltered.leftToMax k k') (v' ≫ IsFiltered.rightToMax k k')
  simp only [Functor.map_comp, toG_comp] at h1 h2
  calc (toG (F.map u))⁻¹ * toG (F.map v)
      = (toG (F.map (IsFiltered.leftToMax k k')) * toG (F.map u))⁻¹ *
          (toG (F.map (IsFiltered.leftToMax k k')) * toG (F.map v)) := by group
    _ = (toG (F.map (IsFiltered.rightToMax k k')) * toG (F.map u'))⁻¹ *
          (toG (F.map (IsFiltered.rightToMax k k')) * toG (F.map v')) := by rw [h1, h2]
    _ = (toG (F.map u'))⁻¹ * toG (F.map v') := by group

noncomputable def j0 (J : Type) [SmallCategory J] [IsFiltered J] : J :=
  (IsFiltered.nonempty (C := J)).some

noncomputable def alpha {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ SingleObj Gp)
    (j : J) : Gp :=
  (toG (F.map (IsFiltered.leftToMax (j0 J) j)))⁻¹ * toG (F.map (IsFiltered.rightToMax (j0 J) j))

theorem alpha_nat {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ SingleObj Gp)
    {j k : J} (f : j ⟶ k) : alpha F k * toG (F.map f) = alpha F j := by
  unfold alpha
  rw [mul_assoc]
  have := indep F (IsFiltered.leftToMax (j0 J) k) (f ≫ IsFiltered.rightToMax (j0 J) k)
    (IsFiltered.leftToMax (j0 J) j) (IsFiltered.rightToMax (j0 J) j)
  simpa only [Functor.map_comp, toG_comp] using this

theorem alpha_j0 {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ SingleObj Gp) :
    alpha F (j0 J) = 1 := by
  unfold alpha
  have := indep F (IsFiltered.leftToMax (j0 J) (j0 J)) (IsFiltered.rightToMax (j0 J) (j0 J))
    (𝟙 (j0 J)) (𝟙 (j0 J))
  rw [this]
  simp [toG_id]

noncomputable def coc {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ SingleObj Gp) :
    Cocone F where
  pt := SingleObj.star Gp
  ι :=
    { app := fun j => ofG (alpha F j)
      naturality := by
        intro j k f
        apply hom_ext'
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          toG_comp, toG_ofG]
        exact alpha_nat F f }

noncomputable def cocIsColimit {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ SingleObj Gp) : IsColimit (coc F) where
  desc s := ofG (toG (s.ι.app (j0 J)) * (alpha F (j0 J))⁻¹)
  fac s j := by
    apply hom_ext'
    have hu := congrArg toG (s.ι.naturality (IsFiltered.leftToMax (j0 J) j))
    have hv := congrArg toG (s.ι.naturality (IsFiltered.rightToMax (j0 J) j))
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
      toG_comp] at hu hv
    show toG (ofG (alpha F j) ≫ ofG (toG (s.ι.app (j0 J)) * (alpha F (j0 J))⁻¹)) = _
    rw [toG_comp, toG_ofG, toG_ofG, alpha_j0, inv_one, mul_one, ← hu, ← hv]
    unfold alpha
    group
  uniq s m hm := by
    apply hom_ext'
    have h := congrArg toG (hm (j0 J))
    show toG m = toG (ofG (toG (s.ι.app (j0 J)) * (alpha F (j0 J))⁻¹) : _ ⟶ s.pt)
    rw [toG_ofG, ← h]
    show toG m = toG (ofG (alpha F (j0 J)) ≫ m) * (alpha F (j0 J))⁻¹
    rw [toG_comp, toG_ofG]
    group


theorem presentable (X : SingleObj Gp) :
    PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op X)) := by
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c _
  refine ⟨Types.FilteredColimit.isColimitOf _ _ ?_ ?_⟩
  · intro x
    refine ⟨j0 J, ofG ((toG (c.ι.app (j0 J)))⁻¹ * toG x), ?_⟩
    apply hom_ext'
    show toG x = toG (ofG ((toG (c.ι.app (j0 J)))⁻¹ * toG x) ≫ c.ι.app (j0 J))
    rw [toG_comp, toG_ofG]
    group
  · intro i j xi xj h
    refine ⟨IsFiltered.max i j, IsFiltered.leftToMax i j, IsFiltered.rightToMax i j, ?_⟩
    have h' : toG (xi ≫ c.ι.app i) = toG (xj ≫ c.ι.app j) := congrArg toG h
    have hu := congrArg toG (c.ι.naturality (IsFiltered.leftToMax i j))
    have hv := congrArg toG (c.ι.naturality (IsFiltered.rightToMax i j))
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
      toG_comp] at hu hv h'
    apply hom_ext'
    show toG (xi ≫ K.map (IsFiltered.leftToMax i j)) = toG (xj ≫ K.map (IsFiltered.rightToMax i j))
    rw [toG_comp, toG_comp]
    rw [← hu, ← hv, mul_assoc, mul_assoc] at h'
    exact mul_left_cancel h'

theorem fp (X : SingleObj Gp) : IsFinitelyPresentable.{0} X :=
  isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr (presentable X)

theorem hfc : HasFilteredColimitsOfSize.{0, 0} (SingleObj Gp) :=
  ⟨fun J _ _ => ⟨fun F => HasColimit.mk ⟨coc F, cocIsColimit F⟩⟩⟩

end OMA.MO307693

open OMA.MO307693 in
theorem OMA.solution : type_of% @OMA.S_mo_307693.main := by
  refine ⟨SingleObj Gp, inferInstance, ?_, SingleObj.star _, SingleObj.star _,
    ofG 1, ofG (Multiplicative.ofAdd 1), ?_⟩
  · have : Fact Cardinal.aleph0.IsRegular := Cardinal.fact_isRegular_aleph0
    have gen : (⊤ : ObjectProperty (SingleObj Gp)).IsCardinalFilteredGenerator
        Cardinal.aleph0.{0} :=
      { le_isCardinalPresentable := fun X _ => fp X
        exists_colimitsOfShape := fun X =>
          ⟨Discrete PUnit, inferInstance,
            (isCardinalFiltered_aleph0_iff _).mpr inferInstance,
            ⟨{ diag := (Functor.const (Discrete PUnit)).obj X
               ι := (coc ((Functor.const (Discrete PUnit)).obj X)).ι
               isColimit := cocIsColimit _
               prop_diag_obj := fun _ => trivial }⟩⟩ }
    exact
      { toHasCardinalFilteredGenerator := gen.hasCardinalFilteredGenerator
        toHasCardinalFilteredColimits :=
          HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize.mpr hfc }
  · intro h
    have := congrArg toG h
    rw [toG_ofG, toG_ofG] at this
    exact absurd this (by decide)
