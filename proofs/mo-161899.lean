import OMAStatements.S_mo_161899

section

open CategoryTheory MonoidalCategory MonoidalOpposite OMA.S_mo_161899

universe u v

private abbrev Obj := ULift.{u} (ZMod 3)

-- The universe lift keeps the witness available at any object and morphism levels.
private structure LabelledArrow (X Y : Obj.{u}) : Type v where
  same : X = Y
  value : ULift.{v} (ZMod 2)

private def LabelledArrow.label {X Y : Obj.{u}} (f : LabelledArrow.{u, v} X Y) : ZMod 2 := f.value.down

private theorem LabelledArrow.label_injective {X Y : Obj.{u}} :
    Function.Injective (LabelledArrow.label (X := X) (Y := Y) : LabelledArrow.{u, v} X Y → ZMod 2) := by
  rintro ⟨h, ⟨a⟩⟩ ⟨k, ⟨b⟩⟩ hab
  change a = b at hab
  cases hab
  rfl

local instance cyclicCategory : Category.{v} Obj.{u} where
  Hom := LabelledArrow.{u, v}
  id _ := ⟨rfl, ⟨0⟩⟩
  comp f g := ⟨f.same.trans g.same, ⟨f.label + g.label⟩⟩
  id_comp _ := LabelledArrow.label_injective (zero_add _)
  comp_id _ := LabelledArrow.label_injective (add_zero _)
  assoc _ _ _ := LabelledArrow.label_injective (add_assoc _ _ _)

private def labelledIso {X Y : Obj.{u}} (h : X = Y) (a : ZMod 2) :
    @Iso Obj.{u} (cyclicCategory : Category.{v} Obj.{u}) X Y where
  hom := ⟨h, ⟨a⟩⟩
  inv := ⟨h.symm, ⟨-a⟩⟩
  hom_inv_id := LabelledArrow.label_injective (add_neg_cancel a)
  inv_hom_id := LabelledArrow.label_injective (neg_add_cancel a)

local instance cyclicMonoidal : MonoidalCategory.{v} Obj.{u} where
  tensorObj := (· + ·)
  whiskerLeft X _ _ f := ⟨congrArg (X + ·) f.same, f.value⟩
  whiskerRight f Y := ⟨congrArg (· + Y) f.same, f.value⟩
  tensorHom f g := ⟨congrArg₂ (· + ·) f.same g.same, ⟨f.label + g.label⟩⟩
  tensorUnit := 0
  associator X Y Z := labelledIso (add_assoc X Y Z) 0
  leftUnitor X := labelledIso (zero_add X) 0
  rightUnitor X := labelledIso (add_zero X) 0
  tensorHom_def _ _ := LabelledArrow.label_injective rfl
  id_tensorHom_id _ _ := LabelledArrow.label_injective (zero_add 0)
  tensorHom_comp_tensorHom f g h k := LabelledArrow.label_injective <| by
    change (f.label + g.label) + (h.label + k.label) =
      (f.label + h.label) + (g.label + k.label)
    abel
  whiskerLeft_id _ _ := LabelledArrow.label_injective rfl
  id_whiskerRight _ _ := LabelledArrow.label_injective rfl
  associator_naturality f g h := LabelledArrow.label_injective <| by
    change (f.label + g.label + h.label) + 0 = 0 + (f.label + (g.label + h.label))
    simp [add_assoc]
  leftUnitor_naturality f := LabelledArrow.label_injective (add_comm _ _)
  rightUnitor_naturality f := LabelledArrow.label_injective (add_comm _ _)
  pentagon _ _ _ _ := LabelledArrow.label_injective rfl
  triangle _ _ := LabelledArrow.label_injective rfl

private def weight (X : Obj.{u}) : ZMod 2 := if X.down = 1 then 1 else 0

-- The tensorator label is the coboundary of weight.
private def offset (X Y : Obj.{u}) : ZMod 2 :=
  weight X + weight Y - weight (X + Y)

private theorem offset_zero_left (X : Obj.{u}) : offset 0 X = 0 := by
  have h : weight (0 : Obj.{u}) = 0 := by decide
  simp [offset, h]

private theorem offset_zero_right (X : Obj.{u}) : offset X 0 = 0 := by
  have h : weight (0 : Obj.{u}) = 0 := by decide
  simp [offset, h]

private theorem offset_assoc (X Y Z : Obj.{u}) :
    offset X Y + offset (X + Y) Z = offset Y Z + offset X (Y + Z) := by
  simp only [offset, add_assoc X Y Z]
  abel

private def reverseTensor : (unmopFunctor.{v, u} Obj.{u}).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := labelledIso (add_comm X.unmop Y.unmop) (offset Y.unmop X.unmop)
  μIso_hom_natural_left {X Y} f Z := LabelledArrow.label_injective <| by
    change f.unmop.label + offset Z.unmop Y.unmop = offset Z.unmop X.unmop + f.unmop.label
    rw [congrArg (offset Z.unmop) f.unmop.same, add_comm]
  μIso_hom_natural_right {X Y} Z f := LabelledArrow.label_injective <| by
    change f.unmop.label + offset Y.unmop Z.unmop = offset X.unmop Z.unmop + f.unmop.label
    rw [congrArg (fun W => offset W Z.unmop) f.unmop.same, add_comm]
  associativity X Y Z := LabelledArrow.label_injective <| by
    change offset Y.unmop X.unmop + (offset Z.unmop (Y.unmop + X.unmop) + -0) =
      0 + (offset Z.unmop Y.unmop + offset (Z.unmop + Y.unmop) X.unmop)
    simpa [add_comm] using (offset_assoc Z.unmop Y.unmop X.unmop).symm
  left_unitality X := LabelledArrow.label_injective <| by
    change 0 = 0 + (offset X.unmop 0 + 0)
    simp [offset_zero_right]
  right_unitality X := LabelledArrow.label_injective <| by
    change 0 = 0 + (offset 0 X.unmop + 0)
    simp [offset_zero_left]

local instance reverseMonoidal : (unmopFunctor.{v, u} Obj.{u}).Monoidal :=
  reverseTensor.toMonoidal

private theorem no_braiding_for_comparison :
    ¬ ∃ B : BraidedCategory.{v} Obj.{u}, ∀ X Y,
      B.braiding X Y = comparison (unmopFunctor.{v, u} Obj.{u}) (fun _ => rfl) X Y := by
  rintro ⟨B, eq⟩
  have hex := B.hexagon_forward 1 1 1
  simp only [eq] at hex
  have labels := congrArg LabelledArrow.label hex
  change 0 + (-offset.{u} 1 (1 + 1) + 0) = -offset.{u} 1 1 + (0 + -offset.{u} 1 1) at labels
  exact (by decide : ¬ (0 + (-offset.{u} 1 (1 + 1) + 0) =
    -offset.{u} 1 1 + (0 + -offset.{u} 1 1))) labels

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161899.main) := by
  intro h
  exact no_braiding_for_comparison
    (h Obj (unmopFunctor Obj) (fun _ => rfl))

end
