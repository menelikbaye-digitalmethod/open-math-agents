import OMAStatements.S_mo_321979

open CategoryTheory Opposite OMA.S_mo_321979

theorem OMA.solution : type_of% @OMA.S_mo_321979.main := by
  intro C _ J G P _ _ _ T U
  have cancel {V : C} (p : P.obj (op V)) : Function.Injective (T.move p) :=
    fun _ _ h => by simpa only [T.diff_move] using congrArg (T.diff p) h
  have dres {V W : C} (f : V ⟶ W) (p q : P.obj (op W)) :
      T.diff (P.map f.op p) (P.map f.op q) = G.map f.op (T.diff p q) := by
    apply cancel _
    rw [T.move_diff, ← T.restrict, T.move_diff]
  have dmul {V : C} (p q : P.obj (op V)) (g : G.obj (op V)) :
      T.diff p (T.move q g) = T.diff p q * g := by
    apply cancel p
    rw [T.move_diff, ← T.move_mul, T.move_diff]
  let toAut (a : AdjointSections T U) : Automorphisms T U := by
    refine ⟨fun I p => T.move p (a.val I p), ?_, ?_, ?_⟩
    · intro I
      let inv (p : P.obj (op I.left)) := T.move p (a.val I p)⁻¹
      have leftInv : Function.LeftInverse inv (fun p => T.move p (a.val I p)) := by
        intro p
        simp [inv, a.property.2, T.move_mul, T.move_one]
      have rightInv : Function.RightInverse inv (fun p => T.move p (a.val I p)) := by
        intro p
        simp [inv, a.property.2, T.move_mul, T.move_one]
      exact ⟨leftInv.injective, rightInv.surjective⟩
    · intro I K h p
      dsimp only
      rw [T.restrict, a.property.1 h]
    · intro I p g
      simp [a.property.2, T.move_mul, mul_assoc]
  have formula (a : AdjointSections T U) (I : Over U) (p) :
      (toAut a).val I p = T.move p (a.val I p) := rfl
  have hbij : Function.Bijective toAut := by
    constructor
    · intro a b h
      apply Subtype.ext
      funext I p
      exact cancel p (congrArg (fun f : Automorphisms T U => f.val I p) h)
    · intro f
      let a : AdjointSections T U := by
        refine ⟨fun I p => T.diff p (f.val I p), ?_, ?_⟩
        · intro I K h p
          dsimp only
          rw [f.property.2.1 h, dres]
        · intro I p g
          dsimp only
          apply cancel (T.move p g)
          rw [T.move_diff, f.property.2.2, T.move_mul]
          rw [show g * (g⁻¹ * T.diff p (f.val I p) * g) = T.diff p (f.val I p) * g by group, ← T.move_mul, T.move_diff]
      refine ⟨a, Subtype.ext ?_⟩
      funext I p
      exact T.move_diff _ _
  let e := Equiv.ofBijective toAut hbij
  refine ⟨e, formula, ?_, ?_⟩
  · intro a b d
    constructor
    · intro h I p
      change T.move p (d.val I p) = (toAut a).val I (T.move p (b.val I p))
      rw [(toAut a).property.2.2, formula, T.move_mul, h]
    · intro h I p
      apply cancel p
      change (e d).val I p = _
      rw [h]
      change (toAut a).val I (T.move p (b.val I p)) = _
      rw [(toAut a).property.2.2, formula, T.move_mul]
  · intro p
    let base (I : Over U) := P.map I.hom.op p
    have base_res {I K : Over U} (h : I ⟶ K) : P.map h.left.op (base K) = base I := by
      dsimp [base]
      rw [← Functor.map_comp_apply, ← op_comp, Over.w h]
    have recover (a : AdjointSections T U) (I : Over U) (x : P.obj (op I.left)) :
        a.val I x = (T.diff (base I) x)⁻¹ *
          G.map I.hom.op (a.val (Over.mk (𝟙 U)) p) * T.diff (base I) x := by
      have hn := a.property.1 (Over.homMk I.hom : I ⟶ Over.mk (𝟙 U)) p
      change a.val I (base I) = G.map I.hom.op (a.val (Over.mk (𝟙 U)) p) at hn
      calc
        _ = a.val I (T.move (base I) (T.diff (base I) x)) := by rw [T.move_diff]
        _ = _ := by rw [a.property.2, hn]
    constructor
    · intro a b h
      apply Subtype.ext
      funext I x
      dsimp only at h
      rw [recover a, recover b, h]
    · intro g
      let a : AdjointSections T U := by
        refine ⟨fun I x => (T.diff (base I) x)⁻¹ * G.map I.hom.op g * T.diff (base I) x, ?_, ?_⟩
        · intro I K h x
          dsimp only
          rw [← base_res h, dres, map_mul, map_mul, map_inv]
          have hh : G.map h.left.op (G.map K.hom.op g) = G.map I.hom.op g := by
            rw [← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp, Over.w h]
          rw [hh]
        · intro I x z
          dsimp only
          rw [dmul]
          group
      refine ⟨a, ?_⟩
      have he : T.diff p p = 1 := by simpa only [T.move_one] using T.diff_move p 1
      change (T.diff (P.map (𝟙 U).op p) p)⁻¹ * G.map (𝟙 U).op g *
        T.diff (P.map (𝟙 U).op p) p = g
      simp [he]
