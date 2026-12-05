import OMAStatements.S_mo_277774

open CategoryTheory Limits

universe v u v₁ v₂ v₃ u₁ u₂ u₃

/-- The thin category of a reflexive transitive relation, with morphisms in `Type v`. -/
def thinCat277774 (α : Type u) (le : α → α → Prop) (hrefl : ∀ a, le a a)
    (htrans : ∀ a b c, le a b → le b c → le a c) : Category.{v} α where
  Hom a b := ULift.{v} (PLift (le a b))
  id a := ULift.up (PLift.up (hrefl a))
  comp f g := ULift.up (PLift.up (htrans _ _ _ f.down.down g.down.down))
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Counterexample: `A` and `C` are one-object thin categories, `B` is the two-element chain
`false ≤ true`, `G` picks `true`, and `R : B ⥤ C` is the only functor. Then `R` is a right Kan
extension of `F` along `G`, but it sends the non-invertible arrow `false ⟶ true` to an
isomorphism. -/
theorem counter277774 :
    ¬ ∀ (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B]
      (C : Type u₃) [Category.{v₃} C] (F : A ⥤ C) (G : A ⥤ B) (R : B ⥤ C) (ε : G ⋙ R ⟶ F),
      R.IsRightKanExtension ε → F.ReflectsIsomorphisms → G.ReflectsIsomorphisms →
        R.ReflectsIsomorphisms := by
  intro h
  letI cA : Category.{v₁} (ULift.{u₁} Unit) := thinCat277774 _ (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial)
  letI cB : Category.{v₂} (ULift.{u₂} Bool) := thinCat277774 _ (fun a b => a.down ≤ b.down)
    (fun _ => le_rfl) (fun _ _ _ h1 h2 => le_trans h1 h2)
  letI cC : Category.{v₃} (ULift.{u₃} (Fin 1)) := thinCat277774 _ (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial)
  let F : ULift.{u₁} Unit ⥤ ULift.{u₃} (Fin 1) :=
    { obj := fun _ => ULift.up 0
      map := fun _ => (ULift.up (PLift.up trivial) : ULift.{v₃} (PLift True))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let G : ULift.{u₁} Unit ⥤ ULift.{u₂} Bool :=
    { obj := fun _ => ULift.up true
      map := fun _ => (ULift.up (PLift.up le_rfl) : ULift.{v₂} (PLift (true ≤ true)))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let R : ULift.{u₂} Bool ⥤ ULift.{u₃} (Fin 1) :=
    { obj := fun _ => ULift.up 0
      map := fun _ => (ULift.up (PLift.up trivial) : ULift.{v₃} (PLift True))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let ε : G ⋙ R ⟶ F :=
    { app := fun _ => (ULift.up (PLift.up trivial) : ULift.{v₃} (PLift True))
      naturality := fun _ _ _ => rfl }
  have hKan : R.IsRightKanExtension ε := by
    refine ⟨⟨IsTerminal.ofUniqueHom (fun E => CostructuredArrow.homMk
      { app := fun _ => (ULift.up (PLift.up trivial) : ULift.{v₃} (PLift True))
        naturality := fun _ _ _ => rfl } rfl) (fun E m => ?_)⟩⟩
    exact CostructuredArrow.hom_ext _ _ rfl
  have hF : F.ReflectsIsomorphisms :=
    ⟨fun _ _ => ⟨⟨(ULift.up (PLift.up trivial) : ULift.{v₁} (PLift True)), rfl, rfl⟩⟩⟩
  have hG : G.ReflectsIsomorphisms :=
    ⟨fun _ _ => ⟨⟨(ULift.up (PLift.up trivial) : ULift.{v₁} (PLift True)), rfl, rfl⟩⟩⟩
  have hR := h _ _ _ F G R ε hKan hF hG
  let f : (ULift.up false : ULift.{u₂} Bool) ⟶ ULift.up true :=
    (ULift.up (PLift.up (by decide)) : ULift.{v₂} (PLift (false ≤ true)))
  have hRf : IsIso (R.map f) :=
    ⟨⟨(ULift.up (PLift.up trivial) : ULift.{v₃} (PLift True)), rfl, rfl⟩⟩
  obtain ⟨g, -, -⟩ := (hR.reflects f).out
  have hg : true ≤ false := g.down.down
  exact absurd hg (by decide)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277774.main) := counter277774
