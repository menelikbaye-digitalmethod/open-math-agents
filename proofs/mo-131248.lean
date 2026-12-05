import OMAStatements.S_mo_131248

open CategoryTheory MonoidalCategory

private def twist (a b : Bool) : Bool := a && b

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_131248.main := by
  let cat : SmallCategory Bool :=
    { Hom := fun _ _ => Bool
      id := fun _ => false
      comp := fun f g => f ^^ g
      id_comp := fun f => Bool.false_xor f
      comp_id := fun f => Bool.xor_false f
      assoc := fun f g h => Bool.xor_assoc f g h }
  let iso (a b : Bool) (x : Bool) : a ≅ b :=
    { hom := x
      inv := x
      hom_inv_id := Bool.xor_self x
      inv_hom_id := Bool.xor_self x }
  let tensor : MonoidalCategoryStruct Bool :=
    { tensorObj := fun _ _ => true
      whiskerLeft := fun a {b c} g => g ^^ twist a b ^^ twist a c
      whiskerRight := fun {a b} f c => f ^^ twist a c ^^ twist b c
      tensorHom := fun {a b c d} f g => f ^^ g ^^ twist a c ^^ twist b d
      tensorUnit := true
      associator := fun a b c => iso true true
        (twist a b ^^ twist true c ^^ twist b c ^^ twist a true)
      leftUnitor := fun a => iso true a (twist true a)
      rightUnitor := fun a => iso true a (twist a true) }
  let inst : MonoidalCategory Bool :=
    { tensor with
      tensorHom_def := by
        change ∀ x0 x1 x2 x3 x4 x5 : Bool, @Eq Bool _ _
        decide
      id_tensorHom_id := by
        change ∀ x0 x1 : Bool, @Eq Bool _ _
        decide
      tensorHom_comp_tensorHom := by
        change ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool, @Eq Bool _ _
        decide
      whiskerLeft_id := by
        change ∀ x0 x1 : Bool, @Eq Bool _ _
        decide
      id_whiskerRight := by
        change ∀ x0 x1 : Bool, @Eq Bool _ _
        decide
      associator_naturality := by
        change ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 : Bool, @Eq Bool _ _
        decide
      leftUnitor_naturality := by
        change ∀ x0 x1 x2 : Bool, @Eq Bool _ _
        decide
      rightUnitor_naturality := by
        change ∀ x0 x1 x2 : Bool, @Eq Bool _ _
        decide
      pentagon := by
        change ∀ x0 x1 x2 x3 : Bool, @Eq Bool _ _
        decide
      triangle := by
        change ∀ x0 x1 : Bool, @Eq Bool _ _
        decide }
  let sym : SymmetricCategory Bool :=
    { braiding := fun _ _ => iso true true false
      braiding_naturality_right := by
        change ∀ x0 x1 x2 x3 : Bool, @Eq Bool _ _
        decide
      braiding_naturality_left := by
        change ∀ x0 x1 x2 x3 : Bool, @Eq Bool _ _
        decide
      hexagon_forward := by
        change ∀ x0 x1 x2 : Bool, @Eq Bool _ _
        decide
      hexagon_reverse := by
        change ∀ x0 x1 x2 : Bool, @Eq Bool _ _
        decide
      symmetry := by
        change ∀ x0 x1 : Bool, @Eq Bool _ _
        decide }
  intro hall
  obtain ⟨r, φ, hr, he⟩ := hall Bool
  have same := hr true false ⟨iso true false false⟩
  have test (a b : Bool) : (φ true).hom =
      (((φ b).hom ^^ twist a b ^^ twist a (r b)) ^^ ((φ true).hom ^^ false)) := by
    exact he a b
  have cancel (u v w c : Bool) :
      c = ((u ^^ v ^^ w) ^^ (c ^^ false)) → u = (v ^^ w) := by
    revert u v w c
    decide
  have force (a b : Bool) : (φ b).hom = (twist a b ^^ twist a (r b)) :=
    cancel _ _ _ _ (test a b)
  have cond (b : Bool) : (twist true b ^^ twist true (r b)) = (twist false b ^^ twist false (r b)) :=
    (force true b).symm.trans (force false b)
  have h₁ := cond true
  have h₂ := cond false
  rw [same] at h₁
  cases e : r false <;> simp [e, twist] at h₁ h₂
