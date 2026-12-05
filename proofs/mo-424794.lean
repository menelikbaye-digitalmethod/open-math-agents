import OMAStatements.S_mo_424794

open OMA.S_mo_424794 CategoryTheory MonoidalCategory Opposite

private abbrev Obj := ZMod 2

private structure LabeledHom (X Y : Obj) where
  path : X = Y
  label : ZMod 2

private theorem eq_of_label {X Y : Obj} {f g : LabeledHom X Y}
    (h : f.label = g.label) : f = g := by
  cases f
  cases g
  cases h
  rfl

private instance labelCategory : Category Obj where
  Hom := LabeledHom
  id := fun _ => ⟨rfl, 0⟩
  comp := fun f g => ⟨f.path.trans g.path, f.label + g.label⟩
  id_comp := by
    intro X Y f
    apply eq_of_label
    exact zero_add f.label
  comp_id := by
    intro X Y f
    apply eq_of_label
    exact add_zero f.label
  assoc := by
    intro X Y Z W f g h
    apply eq_of_label
    exact add_assoc f.label g.label h.label

private def identityIso {X Y : Obj} (h : X = Y) : X ≅ Y where
  hom := ⟨h, 0⟩
  inv := ⟨h.symm, 0⟩
  hom_inv_id := by
    apply eq_of_label
    exact zero_add 0
  inv_hom_id := by
    apply eq_of_label
    exact zero_add 0

private instance labelMonoidal : MonoidalCategory Obj where
  tensorObj X Y := X + Y
  tensorUnit := 0
  whiskerLeft X {_ _} f := ⟨congrArg (X + ·) f.path, f.label⟩
  whiskerRight {_ _} f Y := ⟨congrArg (· + Y) f.path, f.label⟩
  tensorHom {_ _ _ _} f g := ⟨congrArg₂ (· + ·) f.path g.path, f.label + g.label⟩
  associator X Y Z := identityIso (add_assoc X Y Z)
  leftUnitor X := identityIso (zero_add X)
  rightUnitor X := identityIso (add_zero X)
  tensorHom_def := by intros; apply eq_of_label; rfl
  id_tensorHom_id := by intros; apply eq_of_label; exact zero_add 0
  tensorHom_comp_tensorHom := by
    intro _ _ _ _ _ _ f₁ f₂ g₁ g₂
    apply eq_of_label
    change (f₁.label + f₂.label) + (g₁.label + g₂.label) =
      (f₁.label + g₁.label) + (f₂.label + g₂.label)
    ac_rfl
  whiskerLeft_id := by intros; apply eq_of_label; rfl
  id_whiskerRight := by intros; apply eq_of_label; rfl
  associator_naturality := by
    intro _ _ _ _ _ _ f₁ f₂ f₃
    apply eq_of_label
    change ((f₁.label + f₂.label) + f₃.label) + 0 = 0 + (f₁.label + (f₂.label + f₃.label))
    simp [add_assoc]
  leftUnitor_naturality := by
    intro _ _ f
    apply eq_of_label
    change f.label + 0 = 0 + f.label
    simp
  rightUnitor_naturality := by
    intro _ _ f
    apply eq_of_label
    change f.label + 0 = 0 + f.label
    simp
  pentagon := by
    intros
    apply eq_of_label
    change (0 : ZMod 2) + 0 + 0 = 0 + 0
    simp
  triangle := by
    intros
    apply eq_of_label
    change (0 : ZMod 2) + 0 = 0
    simp

private def reverseLabel {X Y : Obj} (f : X ⟶ Y) : Y ⟶ X :=
  ⟨f.path.symm, f.label⟩

private def dualFrom : Objᵒᵖ ⥤ Obj where
  obj := Opposite.unop
  map := fun f => reverseLabel f.unop
  map_id := by
    intro X
    apply eq_of_label
    rfl
  map_comp := by
    intro X Y Z f g
    apply eq_of_label
    exact add_comm g.unop.label f.unop.label

private def dualTo : Obj ⥤ Objᵒᵖ where
  obj := Opposite.op
  map := fun f => (reverseLabel f).op
  map_id := by intro X; rfl
  map_comp := by
    intro X Y Z f g
    change (reverseLabel (f ≫ g)).op = (reverseLabel g ≫ reverseLabel f).op
    congr 1
    apply eq_of_label
    exact add_comm f.label g.label

private theorem dualToFrom : dualTo ⋙ dualFrom = 𝟭 Obj := rfl
private theorem dualFromTo : dualFrom ⋙ dualTo = 𝟭 Objᵒᵖ := rfl

private theorem label_transport {X Y : Obj} (e : X = Y) :
    (eqToHom e : X ⟶ Y).label = 0 := by
  cases e
  rfl

private theorem strict_associator (X Y Z : Obj) :
    ∃ h : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z), (α_ X Y Z).hom = eqToHom h := by
  refine ⟨add_assoc X Y Z, ?_⟩
  apply eq_of_label
  exact (label_transport _).symm

private theorem add_self_zero (x : Obj) : x + x = 0 := by
  calc
    _ = (2 : Obj) * x := by rw [two_mul]
    _ = _ := by
      have h : (2 : Obj) = 0 := ZMod.natCast_self 2
      rw [h, zero_mul]

private theorem object_rotation (X Y Z : Obj) : X + Y = Z ↔ X = Y + Z := by
  constructor
  · intro h
    calc
      X = X + (Y + Y) := by rw [add_self_zero, add_zero]
      _ = Y + (X + Y) := by ac_rfl
      _ = Y + Z := by rw [h]
  · intro h
    calc
      X + Y = (Y + Z) + Y := by rw [h]
      _ = Z + (Y + Y) := by ac_rfl
      _ = Z := by rw [add_self_zero, add_zero]

private def rotate (X Y Z : Obj) :
    (X ⊗ Y ⟶ dualFrom.obj (op Z)) ≃ (X ⟶ dualFrom.obj (op (Y ⊗ Z))) where
  toFun := fun f => ⟨(object_rotation X Y Z).mp f.path, f.label + X⟩
  invFun := fun f => ⟨(object_rotation X Y Z).mpr f.path, f.label - X⟩
  left_inv := by
    intro f
    apply eq_of_label
    exact add_sub_cancel_right f.label X
  right_inv := by
    intro f
    apply eq_of_label
    exact sub_add_cancel f.label X

private theorem natural_in_first (X X' Y Z : Obj) (x : X' ⟶ X)
    (f : X ⊗ Y ⟶ dualFrom.obj (op Z)) :
    rotate X' Y Z ((x ▷ Y) ≫ f) = x ≫ rotate X Y Z f := by
  have h : X' = X := x.path
  subst X'
  apply eq_of_label
  exact add_assoc x.label f.label X

private theorem natural_in_second (X Y Y' Z : Obj) (y : Y' ⟶ Y)
    (f : X ⊗ Y ⟶ dualFrom.obj (op Z)) :
    rotate X Y' Z ((X ◁ y) ≫ f) =
      rotate X Y Z f ≫ dualFrom.map (y ▷ Z).op := by
  apply eq_of_label
  change (y.label + f.label) + X = (f.label + X) + y.label
  ac_rfl

private theorem natural_in_third (X Y Z Z' : Obj) (z : Z' ⟶ Z)
    (f : X ⊗ Y ⟶ dualFrom.obj (op Z)) :
    rotate X Y Z' (f ≫ dualFrom.map z.op) =
      rotate X Y Z f ≫ dualFrom.map (Y ◁ z).op := by
  apply eq_of_label
  change (f.label + z.label) + X = (f.label + X) + z.label
  ac_rfl

private theorem label_comp {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).label = f.label + g.label := rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424794.main) := by
  intro main
  obtain ⟨e, he⟩ := main Obj dualFrom dualTo dualToFrom dualFromTo strict_associator
    rotate natural_in_first natural_in_second natural_in_third (1 : Obj) (0 : Obj)
  have hLabel := congrArg (fun f => LabeledHom.label f) he
  rw [label_comp, label_transport] at hLabel
  change (1 : ZMod 2) = 0 at hLabel
  exact one_ne_zero hLabel
