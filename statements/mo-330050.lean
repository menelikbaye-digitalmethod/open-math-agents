import Mathlib

/-!
# Tensor-hom adjunction in a general closed monoidal category

Source: https://mathoverflow.net/questions/330050

Question: Let `(C, ⊗, 1)` be a closed (not necessarily symmetric) monoidal category with all
finite limits and colimits and with the internal hom functor `[b, -]` right adjoint to
`(-) ⊗ b`, for any `b ∈ C`. Let `r` and `s` be monoids in `C` and `x` be an `(r, s)`-bimodule.
Does one always have an adjunction
`(-) ⊗_r x : RMod_r ⇄ RMod_s : [x, -]_s`,
where `(-) ⊗_r x` is the coequalizer of `(-) ⊗ r ⊗ x ⇉ (-) ⊗ x` and `[x, -]_s` is the
equalizer of `[x, -] ⇉ [x ⊗ s, -]` (the arrows being naturally defined)?

Conventions taken here:
* `RMod r` is the category of right `r`-module objects in `C` (an object `X : C` with an action
  `act : X ⊗ r.X ⟶ X` satisfying the right unit and associativity axioms, and `r`-equivariant
  morphisms).
* The right-closed structure is given by a family of functors `ihom : C → C ⥤ C` together with
  adjunctions `adj : ∀ b : C, MonoidalCategory.tensorRight b ⊣ ihom b`.
* `relativeTensor adj x : RMod r ⥤ RMod s` sends `M` to the coequalizer of
  `M.act ▷ x.X` and `(α_ M.X r.X x.X).hom ≫ (M.X ◁ x.actLeft)`, with right `s`-action
  descended via colimit preservation of `tensorRight s.X`.
* `rightHom adj x : RMod s ⥤ RMod r` sends `N` to the equalizer of the mates under
  `adj (x.X ⊗ s.X)` of `(α_ _ x.X s.X).inv ≫ ((adj x.X).counit.app N.X ▷ s.X) ≫ N.act` and
  `(_ ◁ x.actRight) ≫ (adj x.X).counit.app N.X`, with right `r`-action lifted via `x.actLeft`.
-/

namespace OMA.S_mo_330050

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits MonObj

noncomputable section

universe v u

/-- A right module object over a monoid object `r` in a monoidal category `C`. -/
structure RMod {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] (r : Mon C) where
  /-- The underlying object in `C`. -/
  X : C
  /-- The right action morphism. -/
  act : X ⊗ r.X ⟶ X
  /-- Right unitality of the action. -/
  act_one : (X ◁ η[r.X]) ≫ act = (ρ_ X).hom
  /-- Right associativity of the action. -/
  act_assoc : (X ◁ μ[r.X]) ≫ act = (α_ X r.X r.X).inv ≫ (act ▷ r.X) ≫ act

/-- A morphism of right `r`-module objects. -/
structure RMod.Hom {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] {r : Mon C}
    (M N : RMod r) where
  /-- The underlying morphism in `C`. -/
  hom : M.X ⟶ N.X
  /-- Equivariance with respect to the right `r`-action. -/
  act_hom : M.act ≫ hom = (hom ▷ r.X) ≫ N.act

instance instCategoryRMod {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] (r : Mon C) :
    Category.{v} (RMod r) where
  Hom M N := RMod.Hom M N
  id M := ⟨𝟙 M.X, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [← Category.assoc, f.act_hom, Category.assoc, g.act_hom, ← Category.assoc,
      ← comp_whiskerRight]⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [Category.assoc]

section RelativeTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [HasFiniteColimits C]
  {ihom : C → C ⥤ C} (adj : ∀ b : C, tensorRight b ⊣ ihom b)
  {r s : Mon C} (x : Bimod r s)

/-- First parallel arrow `(M ⊗ r) ⊗ x ⟶ M ⊗ x`, acting on `M`. -/
abbrev relativeTensorLeft (M : RMod r) : (M.X ⊗ r.X) ⊗ x.X ⟶ M.X ⊗ x.X :=
  M.act ▷ x.X

/-- Second parallel arrow `(M ⊗ r) ⊗ x ⟶ M ⊗ x`, acting on `x`. -/
abbrev relativeTensorRight (M : RMod r) : (M.X ⊗ r.X) ⊗ x.X ⟶ M.X ⊗ x.X :=
  (α_ M.X r.X x.X).hom ≫ (M.X ◁ x.actLeft)

/-- Underlying object of `M ⊗_r x`, the coequalizer of the two `r`-action arrows. -/
abbrev relativeTensorX (M : RMod r) : C :=
  coequalizer (relativeTensorLeft x M) (relativeTensorRight x M)

/-- Canonical coequalizer projection `M ⊗ x ⟶ M ⊗_r x`. -/
abbrev relativeTensorπ (M : RMod r) : M.X ⊗ x.X ⟶ relativeTensorX x M :=
  coequalizer.π (relativeTensorLeft x M) (relativeTensorRight x M)

/-- Right `s`-action on `M ⊗_r x`, descended using preservation of coequalizers by `(-) ⊗ s`. -/
def relativeTensorAct (M : RMod r) : relativeTensorX x M ⊗ s.X ⟶ relativeTensorX x M :=
  haveI : PreservesColimitsOfSize.{0, 0} (tensorRight s.X) :=
    (adj s.X).leftAdjoint_preservesColimits
  (PreservesCoequalizer.iso (tensorRight s.X)
      (relativeTensorLeft x M) (relativeTensorRight x M)).inv ≫
    coequalizer.desc
      ((α_ M.X x.X s.X).hom ≫ (M.X ◁ x.actRight) ≫ relativeTensorπ x M)
      (by
        dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
        have hcond := coequalizer.condition (M.act ▷ x.X)
          ((α_ M.X r.X x.X).hom ≫ (M.X ◁ x.actLeft))
        slice_lhs 1 2 => rw [associator_naturality_left]
        slice_lhs 2 3 => rw [← whisker_exchange]
        slice_lhs 3 4 => rw [hcond]
        slice_lhs 2 3 => rw [associator_naturality_right]
        slice_rhs 1 1 => rw [comp_whiskerRight]
        slice_rhs 2 3 => rw [associator_naturality_middle]
        slice_rhs 3 4 =>
          rw [← whiskerLeft_comp, x.middle_assoc, whiskerLeft_comp, whiskerLeft_comp]
        simp only [Category.assoc, pentagon_assoc])

/-- Object map of the relative tensor functor `(-) ⊗_r x : RMod r ⥤ RMod s`. -/
abbrev relativeTensorObj (M : RMod r) : RMod s where
  X := relativeTensorX x M
  act := relativeTensorAct adj x M
  act_one := by
    have : PreservesColimitsOfSize.{0, 0} (tensorRight s.X) :=
      (adj s.X).leftAdjoint_preservesColimits
    have : PreservesColimitsOfSize.{0, 0} (tensorRight (𝟙_ C)) :=
      (adj (𝟙_ C)).leftAdjoint_preservesColimits
    have hπ : (relativeTensorπ x M ▷ s.X) ≫ relativeTensorAct adj x M =
        (α_ M.X x.X s.X).hom ≫ (M.X ◁ x.actRight) ≫ relativeTensorπ x M :=
      map_π_preserves_coequalizer_inv_desc (tensorRight s.X) _ _ _ _
    refine (cancel_epi ((tensorRight (𝟙_ C)).map (relativeTensorπ x M))).1 ?_
    dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
    slice_lhs 1 2 => rw [← whisker_exchange]
    slice_lhs 2 3 => rw [hπ]
    slice_lhs 1 2 => rw [associator_naturality_right]
    slice_lhs 2 3 => rw [← whiskerLeft_comp, x.actRight_one]
    simp
  act_assoc := by
    have : PreservesColimitsOfSize.{0, 0} (tensorRight s.X) :=
      (adj s.X).leftAdjoint_preservesColimits
    have : PreservesColimitsOfSize.{0, 0} (tensorRight (s.X ⊗ s.X)) :=
      (adj (s.X ⊗ s.X)).leftAdjoint_preservesColimits
    have hπ : (relativeTensorπ x M ▷ s.X) ≫ relativeTensorAct adj x M =
        (α_ M.X x.X s.X).hom ≫ (M.X ◁ x.actRight) ≫ relativeTensorπ x M :=
      map_π_preserves_coequalizer_inv_desc (tensorRight s.X) _ _ _ _
    refine (cancel_epi ((tensorRight (s.X ⊗ s.X)).map (relativeTensorπ x M))).1 ?_
    dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
    slice_lhs 1 2 => rw [← whisker_exchange]
    slice_lhs 2 3 => rw [hπ]
    slice_lhs 1 2 => rw [associator_naturality_right]
    slice_lhs 2 3 => rw [← whiskerLeft_comp, x.right_assoc, whiskerLeft_comp, whiskerLeft_comp]
    slice_rhs 1 2 => rw [associator_inv_naturality_left]
    slice_rhs 2 3 => rw [← comp_whiskerRight, hπ, comp_whiskerRight, comp_whiskerRight]
    slice_rhs 4 5 => rw [hπ]
    simp

/-- The relative tensor product functor `(-) ⊗_r x : RMod r ⥤ RMod s`. -/
def relativeTensor : RMod r ⥤ RMod s where
  obj M := relativeTensorObj adj x M
  map {M M'} f :=
    { hom := coequalizer.desc ((f.hom ▷ x.X) ≫ relativeTensorπ x M') (by
        slice_lhs 1 2 => rw [← comp_whiskerRight, f.act_hom, comp_whiskerRight]
        slice_lhs 2 3 => rw [coequalizer.condition]
        slice_rhs 2 3 => rw [whisker_exchange]
        simp)
      act_hom := by
        have : PreservesColimitsOfSize.{0, 0} (tensorRight s.X) :=
          (adj s.X).leftAdjoint_preservesColimits
        have hπM : (relativeTensorπ x M ▷ s.X) ≫ relativeTensorAct adj x M =
            (α_ M.X x.X s.X).hom ≫ (M.X ◁ x.actRight) ≫ relativeTensorπ x M :=
          map_π_preserves_coequalizer_inv_desc (tensorRight s.X) _ _ _ _
        have hπM' : (relativeTensorπ x M' ▷ s.X) ≫ relativeTensorAct adj x M' =
            (α_ M'.X x.X s.X).hom ≫ (M'.X ◁ x.actRight) ≫ relativeTensorπ x M' :=
          map_π_preserves_coequalizer_inv_desc (tensorRight s.X) _ _ _ _
        refine (cancel_epi ((tensorRight s.X).map (relativeTensorπ x M))).1 ?_
        dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
        slice_lhs 1 2 => rw [hπM]
        slice_lhs 3 4 => rw [coequalizer.π_desc]
        slice_lhs 2 3 => rw [whisker_exchange]
        slice_rhs 1 2 => rw [← comp_whiskerRight, coequalizer.π_desc, comp_whiskerRight]
        slice_rhs 2 3 => rw [hπM']
        simp }
  map_id M := by
    dsimp only [CategoryStruct.id]
    congr 1
    apply coequalizer.hom_ext
    simp
  map_comp {M₁ M₂ M₃} f g := by
    dsimp only [CategoryStruct.comp]
    congr 1
    apply coequalizer.hom_ext
    rw [coequalizer.π_desc, ← Category.assoc, coequalizer.π_desc, Category.assoc,
      coequalizer.π_desc, comp_whiskerRight_assoc]

end RelativeTensor

section RightHom

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [HasFiniteLimits C]
  {ihom : C → C ⥤ C} (adj : ∀ b : C, tensorRight b ⊣ ihom b)
  {r s : Mon C} (x : Bimod r s)

/-- First parallel arrow `[x, N] ⟶ [x ⊗ s, N]`, evaluating then acting on `N`. -/
def rightHomLeft (N : RMod s) :
    (ihom x.X).obj N.X ⟶ (ihom (x.X ⊗ s.X)).obj N.X :=
  (adj (x.X ⊗ s.X)).homEquiv _ _
    ((α_ ((ihom x.X).obj N.X) x.X s.X).inv ≫ ((adj x.X).counit.app N.X ▷ s.X) ≫ N.act)

/-- Second parallel arrow `[x, N] ⟶ [x ⊗ s, N]`, acting on `x` then evaluating. -/
def rightHomRight (N : RMod s) :
    (ihom x.X).obj N.X ⟶ (ihom (x.X ⊗ s.X)).obj N.X :=
  (adj (x.X ⊗ s.X)).homEquiv _ _
    (((ihom x.X).obj N.X ◁ x.actRight) ≫ (adj x.X).counit.app N.X)

/-- Underlying object of `[x, N]_s`, the equalizer of the two `s`-action arrows. -/
abbrev rightHomX (N : RMod s) : C :=
  equalizer (rightHomLeft adj x N) (rightHomRight adj x N)

/-- Canonical equalizer inclusion `[x, N]_s ⟶ [x, N]`. -/
abbrev rightHomι (N : RMod s) : rightHomX adj x N ⟶ (ihom x.X).obj N.X :=
  equalizer.ι (rightHomLeft adj x N) (rightHomRight adj x N)

/-- Right `r`-action on `[x, N]_s`, lifted through the equalizer via precomposition with
`x.actLeft`. -/
def rightHomAct (N : RMod s) : rightHomX adj x N ⊗ r.X ⟶ rightHomX adj x N :=
  let inc := rightHomι adj x N
  let evi : rightHomX adj x N ⊗ x.X ⟶ N.X := ((adj x.X).homEquiv _ _).symm inc
  let k : rightHomX adj x N ⊗ r.X ⟶ (ihom x.X).obj N.X :=
    (adj x.X).homEquiv _ _ ((α_ (rightHomX adj x N) r.X x.X).hom ≫
      (rightHomX adj x N ◁ x.actLeft) ≫ evi)
  equalizer.lift k (by
    have hieq : inc ≫ rightHomLeft adj x N = inc ≫ rightHomRight adj x N :=
      equalizer.condition _ _
    have hi : (evi ▷ s.X) ≫ N.act =
        (α_ (rightHomX adj x N) x.X s.X).hom ≫ (rightHomX adj x N ◁ x.actRight) ≫ evi := by
      have h1 := congrArg ((adj (x.X ⊗ s.X)).homEquiv _ _).symm hieq
      simp only [rightHomLeft, rightHomRight, Adjunction.homEquiv_naturality_left_symm,
        Equiv.symm_apply_apply, Functor.flip_obj_map, curriedTensor_map_app] at h1
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
        ← whisker_exchange_assoc] at h1
      have hev : (inc ▷ x.X) ≫ (adj x.X).counit.app N.X = evi := by
        rw [show evi = ((adj x.X).homEquiv _ _).symm inc from rfl, Adjunction.homEquiv_counit]
        rfl
      rw [hev] at h1
      rw [← Iso.inv_comp_eq]
      exact h1
    apply ((adj (x.X ⊗ s.X)).homEquiv _ _).symm.injective
    simp only [rightHomLeft, rightHomRight, Adjunction.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply, Functor.flip_obj_map, curriedTensor_map_app]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
    have hk : (k ▷ x.X) ≫ (adj x.X).counit.app N.X =
        (α_ (rightHomX adj x N) r.X x.X).hom ≫ (rightHomX adj x N ◁ x.actLeft) ≫ evi := by
      change ((adj x.X).homEquiv _ _).symm k = _
      exact ((adj x.X).homEquiv _ _).symm_apply_apply _
    rw [hk, Iso.inv_comp_eq]
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 3 4 => rw [hi]
    slice_lhs 2 3 => rw [associator_naturality_middle]
    slice_lhs 3 4 => rw [← whiskerLeft_comp, x.middle_assoc, whiskerLeft_comp, whiskerLeft_comp]
    slice_rhs 2 3 => rw [associator_naturality_right]
    simp only [Category.assoc, pentagon_assoc])

/-- Object map of the right-module internal hom functor `[x, -]_s : RMod s ⥤ RMod r`. -/
abbrev rightHomObj (N : RMod s) : RMod r where
  X := rightHomX adj x N
  act := rightHomAct adj x N
  act_one := by
    apply equalizer.hom_ext
    apply ((adj x.X).homEquiv _ _).symm.injective
    simp only [Category.assoc, Adjunction.homEquiv_naturality_left_symm,
      Functor.flip_obj_map, curriedTensor_map_app]
    have hact : (rightHomAct adj x N ▷ x.X) ≫
        ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) =
        (α_ (rightHomX adj x N) r.X x.X).hom ≫ (rightHomX adj x N ◁ x.actLeft) ≫
          ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) := by
      change ((tensorRight x.X).map (rightHomAct adj x N)) ≫ _ = _
      rw [← Adjunction.homEquiv_naturality_left_symm]
      dsimp only [rightHomAct]
      rw [equalizer.lift_ι, Equiv.symm_apply_apply]
    rw [hact]
    slice_lhs 1 2 => rw [associator_naturality_middle]
    slice_lhs 2 3 => rw [← whiskerLeft_comp, x.one_actLeft]
    simp
  act_assoc := by
    apply equalizer.hom_ext
    apply ((adj x.X).homEquiv _ _).symm.injective
    simp only [Category.assoc, Adjunction.homEquiv_naturality_left_symm,
      Functor.flip_obj_map, curriedTensor_map_app]
    have hact : (rightHomAct adj x N ▷ x.X) ≫
        ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) =
        (α_ (rightHomX adj x N) r.X x.X).hom ≫ (rightHomX adj x N ◁ x.actLeft) ≫
          ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) := by
      change ((tensorRight x.X).map (rightHomAct adj x N)) ≫ _ = _
      rw [← Adjunction.homEquiv_naturality_left_symm]
      dsimp only [rightHomAct]
      rw [equalizer.lift_ι, Equiv.symm_apply_apply]
    slice_lhs 2 3 => rw [hact]
    slice_lhs 1 2 => rw [associator_naturality_middle]
    slice_lhs 2 3 => rw [← whiskerLeft_comp, x.left_assoc, whiskerLeft_comp, whiskerLeft_comp]
    slice_rhs 3 4 => rw [hact]
    slice_rhs 2 3 => rw [associator_naturality_left]
    slice_rhs 3 4 => rw [← whisker_exchange]
    slice_rhs 4 5 => rw [hact]
    slice_rhs 3 4 => rw [associator_naturality_right]
    simp

/-- The right-module internal hom functor `[x, -]_s : RMod s ⥤ RMod r`. -/
def rightHom : RMod s ⥤ RMod r where
  obj N := rightHomObj adj x N
  map {N N'} g :=
    let m : rightHomX adj x N ⟶ rightHomX adj x N' :=
      equalizer.lift (rightHomι adj x N ≫ (ihom x.X).map g.hom) (by
        have hieq : rightHomι adj x N ≫ rightHomLeft adj x N =
            rightHomι adj x N ≫ rightHomRight adj x N := equalizer.condition _ _
        have hi : (((adj x.X).homEquiv _ _).symm (rightHomι adj x N) ▷ s.X) ≫ N.act =
            (α_ (rightHomX adj x N) x.X s.X).hom ≫ (rightHomX adj x N ◁ x.actRight) ≫
              ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) := by
          have h1 := congrArg ((adj (x.X ⊗ s.X)).homEquiv _ _).symm hieq
          simp only [rightHomLeft, rightHomRight, Adjunction.homEquiv_naturality_left_symm,
            Equiv.symm_apply_apply, Functor.flip_obj_map, curriedTensor_map_app] at h1
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
            ← whisker_exchange_assoc] at h1
          have hev : (rightHomι adj x N ▷ x.X) ≫ (adj x.X).counit.app N.X =
              ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) := by
            rw [Adjunction.homEquiv_counit]
            rfl
          rw [hev] at h1
          rw [← Iso.inv_comp_eq]
          exact h1
        apply ((adj (x.X ⊗ s.X)).homEquiv _ _).symm.injective
        simp only [rightHomLeft, rightHomRight, Adjunction.homEquiv_naturality_left_symm,
          Equiv.symm_apply_apply, Functor.flip_obj_map, curriedTensor_map_app]
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
          ← whisker_exchange_assoc]
        have hevg : ((rightHomι adj x N ≫ (ihom x.X).map g.hom) ▷ x.X) ≫
            (adj x.X).counit.app N'.X =
            ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) ≫ g.hom := by
          rw [← Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_counit]
          rfl
        rw [hevg, Iso.inv_comp_eq, comp_whiskerRight_assoc, ← g.act_hom,
          ← Category.assoc, hi, Category.assoc, Category.assoc])
    { hom := m
      act_hom := by
        apply equalizer.hom_ext
        apply ((adj x.X).homEquiv _ _).symm.injective
        dsimp only [rightHomObj]
        have hlift : m ≫ rightHomι adj x N' = rightHomι adj x N ≫ (ihom x.X).map g.hom :=
          equalizer.lift_ι _ _
        have hactN : ((adj x.X).homEquiv _ _).symm (rightHomAct adj x N ≫ rightHomι adj x N) =
            (α_ (rightHomX adj x N) r.X x.X).hom ≫ (rightHomX adj x N ◁ x.actLeft) ≫
              ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) := by
          dsimp only [rightHomAct]
          rw [equalizer.lift_ι, Equiv.symm_apply_apply]
        have hactN' : ((adj x.X).homEquiv _ _).symm
            (rightHomAct adj x N' ≫ rightHomι adj x N') =
            (α_ (rightHomX adj x N') r.X x.X).hom ≫ (rightHomX adj x N' ◁ x.actLeft) ≫
              ((adj x.X).homEquiv _ _).symm (rightHomι adj x N') := by
          dsimp only [rightHomAct]
          rw [equalizer.lift_ι, Equiv.symm_apply_apply]
        rw [Category.assoc, hlift, ← Category.assoc, Adjunction.homEquiv_naturality_right_symm,
          hactN, Category.assoc (m ▷ r.X), Adjunction.homEquiv_naturality_left_symm, hactN']
        dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
        slice_rhs 1 2 => rw [associator_naturality_left]
        slice_rhs 2 3 => rw [← whisker_exchange]
        have hcomp : (m ▷ x.X) ≫ ((adj x.X).homEquiv _ _).symm (rightHomι adj x N') =
            ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) ≫ g.hom := by
          change (tensorRight x.X).map m ≫ _ = _
          rw [← Adjunction.homEquiv_naturality_left_symm, hlift,
            Adjunction.homEquiv_naturality_right_symm]
        slice_rhs 3 4 => rw [hcomp]
        simp only [Category.assoc] }
  map_id N := by
    dsimp only [CategoryStruct.id]
    congr 1
    apply equalizer.hom_ext
    simp
  map_comp {N₁ N₂ N₃} f g := by
    dsimp only [CategoryStruct.comp]
    congr 1
    apply equalizer.hom_ext
    rw [equalizer.lift_ι, Category.assoc, equalizer.lift_ι, ← Category.assoc,
      equalizer.lift_ι, Category.assoc, Functor.map_comp]

end RightHom

/-- For any monoids `r, s` and `(r, s)`-bimodule `x` in a finitely complete and finitely
cocomplete right-closed monoidal category `C`, the relative tensor product `(-) ⊗_r x` is
left adjoint to the right-module internal hom `[x, -]_s`. -/
theorem main :
    ∀ (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
      [HasFiniteLimits C] [HasFiniteColimits C]
      (ihom : C → C ⥤ C) (adj : ∀ b : C, MonoidalCategory.tensorRight b ⊣ ihom b)
      (r s : Mon C) (x : Bimod r s),
      Nonempty (relativeTensor adj x ⊣ rightHom adj x) := by
  sorry

end

end OMA.S_mo_330050
