import OMAStatements.S_mo_155430

namespace OMA.P155430

open OMA.S_mo_155430 CategoryTheory

private inductive V3 : Type
  | zero
  | left
  | right
  deriving DecidableEq

private instance : Preorder V3 where
  le x y := x = V3.zero ∨ x = y
  le_refl x := Or.inr rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact hyz

private instance : PartialOrder V3 where
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact hyx.symm
    · rfl

private lemma v3_le_iff (x y : V3) : x ≤ y ↔ x = V3.zero ∨ x = y :=
  Iff.rfl

private lemma v3_le_left_right {z : V3} (h1 : V3.left ≤ z) (h2 : V3.right ≤ z) : False := by
  rw [v3_le_iff] at h1 h2
  rcases h1 with h1 | h1
  · cases h1
  · rcases h2 with h2 | h2
    · cases h2
    · exact V3.noConfusion (h1.trans h2.symm)

private def sLeft : Fin 1 → Fin 2 := fun _ => 0

private def sRight : Fin 2 → Fin 1 := fun _ => 0

private lemma sGC : GaloisConnection sLeft sRight := by
  intro x y
  fin_cases x
  fin_cases y <;> simp [sLeft, sRight]

private def fSpan : AdjHom (Cat.of (Fin 1)) (Cat.of (Fin 2)) where
  left := sGC.monotone_l.functor
  right := sGC.monotone_u.functor
  adj := sGC.adjunction

private def mTermLeft : Fin 2 → Fin 1 := fun _ => 0

private def mTermRight : Fin 1 → Fin 2 := fun _ => 1

private lemma mTermGC : GaloisConnection mTermLeft mTermRight := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [mTermLeft, mTermRight]

private def mTerm : AdjHom (Cat.of (Fin 2)) (Cat.of (Fin 1)) where
  left := mTermGC.monotone_l.functor
  right := mTermGC.monotone_u.functor
  adj := mTermGC.adjunction

private def mV1Left : Fin 2 → V3 := fun x => if x = 0 then V3.zero else V3.left

private def mV1Right : V3 → Fin 2
  | V3.left => 1
  | _ => 0

private lemma mV1GC : GaloisConnection mV1Left mV1Right := by
  intro x y
  fin_cases x <;> cases y <;> simp [mV1Left, mV1Right, v3_le_iff]

private def mV1 : AdjHom (Cat.of (Fin 2)) (Cat.of V3) where
  left := mV1GC.monotone_l.functor
  right := mV1GC.monotone_u.functor
  adj := mV1GC.adjunction

private def mV2Left : Fin 2 → V3 := fun x => if x = 0 then V3.zero else V3.right

private def mV2Right : V3 → Fin 2
  | V3.right => 1
  | _ => 0

private lemma mV2GC : GaloisConnection mV2Left mV2Right := by
  intro x y
  fin_cases x <;> cases y <;> simp [mV2Left, mV2Right, v3_le_iff]

private def mV2 : AdjHom (Cat.of (Fin 2)) (Cat.of V3) where
  left := mV2GC.monotone_l.functor
  right := mV2GC.monotone_u.functor
  adj := mV2GC.adjunction

private lemma adjHom_eq {C D : Cat.{0, 0}}
    (hC : ∀ x y : C, Subsingleton (x ⟶ y))
    (hD : ∀ x y : D, Subsingleton (x ⟶ y))
    {a b : AdjHom C D}
    (hl : ∀ x : C, a.left.obj x = b.left.obj x)
    (hr : ∀ y : D, a.right.obj y = b.right.obj y) : a = b := by
  rcases a with ⟨l1, r1, adj1⟩
  rcases b with ⟨l2, r2, adj2⟩
  have hl_eq : l1 = l2 := CategoryTheory.Functor.ext hl fun _ _ _ => Subsingleton.elim _ _
  have hr_eq : r1 = r2 := CategoryTheory.Functor.ext hr fun _ _ _ => Subsingleton.elim _ _
  subst hl_eq hr_eq
  congr 1
  cases adj1 with
  | mk u1 c1 _ _ =>
    cases adj2 with
    | mk u2 c2 _ _ =>
      have hu : u1 = u2 := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
      have hc : c1 = c2 := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
      subst hu hc
      rfl

private lemma comp_v_eq : fSpan.comp mV1 = fSpan.comp mV2 := by
  refine adjHom_eq (fun x y => Preorder.subsingleton_hom (α := Fin 1) x y)
    (fun x y => Preorder.subsingleton_hom (α := V3) x y) ?_ ?_
  · intro _
    rfl
  · intro y
    cases (y : V3) <;> rfl

end OMA.P155430

open OMA.P155430 OMA.S_mo_155430 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_155430.main := by
  refine ⟨Cat.of (Fin 1), Cat.of (Fin 2), Cat.of (Fin 2), fSpan, fSpan, ?_⟩
  rintro ⟨P, h1, h2, _, huniv⟩
  let zero1 : Cat.of (Fin 1) := (0 : Fin 1)
  let one2 : Cat.of (Fin 2) := (1 : Fin 2)
  obtain ⟨uTerm, -, -⟩ := huniv (Cat.of (Fin 1)) mTerm mTerm rfl
  let t : P := uTerm.right.obj zero1
  have e1 : h1.left.obj one2 ⟶ t :=
    uTerm.adj.homEquiv (h1.left.obj one2) zero1
      (eqToHom (Subsingleton.elim (α := Fin 1) (uTerm.left.obj (h1.left.obj one2)) zero1))
  have e2 : h2.left.obj one2 ⟶ t :=
    uTerm.adj.homEquiv (h2.left.obj one2) zero1
      (eqToHom (Subsingleton.elim (α := Fin 1) (uTerm.left.obj (h2.left.obj one2)) zero1))
  obtain ⟨uV, ⟨iso1⟩, ⟨iso2⟩⟩ := huniv (Cat.of V3) mV1 mV2 comp_v_eq
  have hL : V3.left ≤ (uV.left.obj t : V3) :=
    leOfHom (X := V3) ((iso1.inv.app one2) ≫ uV.left.map e1)
  have hR : V3.right ≤ (uV.left.obj t : V3) :=
    leOfHom (X := V3) ((iso2.inv.app one2) ≫ uV.left.map e2)
  exact v3_le_left_right hL hR
