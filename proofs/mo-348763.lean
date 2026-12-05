import OMAStatements.S_mo_348763

namespace Mo348763Proof

open OMA.S_mo_348763 CategoryTheory Opposite

local instance : SmallCategory Bool := Preorder.smallCategory Bool

private def ZObj : Bool × Bool → Type
  | (true, true) => Bool
  | _ => PUnit

private def ZMap {p q : (Bool × Bool)ᵒᵖ} (f : p ⟶ q) : ZObj p.unop → ZObj q.unop := by
  rcases p with ⟨⟨a₁, b₁⟩⟩
  rcases q with ⟨⟨a₂, b₂⟩⟩
  cases a₂ <;> cases b₂
  · exact fun _ => PUnit.unit
  · exact fun _ => PUnit.unit
  · exact fun _ => PUnit.unit
  · cases a₁ <;> cases b₁
    · exact absurd f.unop.1.le (by decide)
    · exact absurd f.unop.1.le (by decide)
    · exact absurd f.unop.2.le (by decide)
    · exact id

private def Z : (Bool × Bool)ᵒᵖ ⥤ Type where
  obj p := ZObj p.unop
  map f := TypeCat.ofHom (ZMap f)
  map_id p := by
    rcases p with ⟨⟨a, b⟩⟩
    cases a <;> cases b <;> rfl
  map_comp {p q r} f g := by
    rcases p with ⟨⟨a₁, b₁⟩⟩
    rcases q with ⟨⟨a₂, b₂⟩⟩
    rcases r with ⟨⟨a₃, b₃⟩⟩
    cases a₃ <;> cases b₃
    · rfl
    · rfl
    · rfl
    · cases a₂ <;> cases b₂
      · exact absurd g.unop.1.le (by decide)
      · exact absurd g.unop.1.le (by decide)
      · exact absurd g.unop.2.le (by decide)
      · cases a₁ <;> cases b₁
        · exact absurd f.unop.1.le (by decide)
        · exact absurd f.unop.1.le (by decide)
        · exact absurd f.unop.2.le (by decide)
        · rfl

private lemma not_embeds (X : Boolᵒᵖ ⥤ Type) (Y : Boolᵒᵖ ⥤ Type) : ¬ EmbedsExternal Z X Y := by
  rintro ⟨e, hinj, hnat⟩
  let f₀ : (false : Bool) ⟶ true := homOfLE (by decide)
  have h1t := hnat f₀ (𝟙 true) (true : Z.obj (op (true, true)))
  have h1f := hnat f₀ (𝟙 true) (false : Z.obj (op (true, true)))
  have h2t := hnat (𝟙 true) f₀ (true : Z.obj (op (true, true)))
  have h2f := hnat (𝟙 true) f₀ (false : Z.obj (op (true, true)))
  have heq2 : (e true true true).2 = (e true true false).2 := by
    have hZ : Z.map (Quiver.Hom.op (show (false, true) ⟶ (true, true) from (f₀, 𝟙 true))) true =
        Z.map (Quiver.Hom.op (show (false, true) ⟶ (true, true) from (f₀, 𝟙 true))) false := rfl
    have hpair := h1t.symm.trans ((congrArg (e false true) hZ).trans h1f)
    have hY := congrArg Prod.snd hpair
    simpa using hY
  have heq1 : (e true true true).1 = (e true true false).1 := by
    have hZ : Z.map (Quiver.Hom.op (show (true, false) ⟶ (true, true) from (𝟙 true, f₀))) true =
        Z.map (Quiver.Hom.op (show (true, false) ⟶ (true, true) from (𝟙 true, f₀))) false := rfl
    have hpair := h2t.symm.trans ((congrArg (e true false) hZ).trans h2f)
    have hX := congrArg Prod.fst hpair
    simpa using hX
  have heq : e true true true = e true true false := Prod.ext heq1 heq2
  exact Bool.noConfusion (hinj true true heq)

end Mo348763Proof

open OMA.S_mo_348763 Mo348763Proof in
theorem OMA.solution : type_of% @OMA.S_mo_348763.main :=
  ⟨Bool, Bool, Preorder.smallCategory Bool, Preorder.smallCategory Bool, Z, not_embeds⟩
