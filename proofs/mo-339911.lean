import OMAStatements.S_mo_339911
import Mathlib

namespace MO339911

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u v

structure Obj : Type u where
  val : Bool × Bool

abbrev le' (a b : Bool × Bool) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

lemma le'_refl (a : Bool × Bool) : le' a a := ⟨le_refl _, le_refl _⟩
lemma le'_trans {a b c : Bool × Bool} (h1 : le' a b) (h2 : le' b c) : le' a c :=
  ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩
lemma le'_antisymm : ∀ a b : Bool × Bool, le' a b → le' b a → a = b := by decide

noncomputable def L : Type := Bool × Bool
noncomputable instance : Lattice L := inferInstanceAs (Lattice (Bool × Bool))
noncomputable instance : BoundedOrder L := inferInstanceAs (BoundedOrder (Bool × Bool))

instance : Category.{v} Obj.{u} where
  Hom a b := ULift.{v} (PLift (le' a.val b.val))
  id a := ⟨⟨le'_refl _⟩⟩
  comp f g := ⟨⟨le'_trans f.down.down g.down.down⟩⟩
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

lemma hle {a b : Obj.{u}} (f : a ⟶ b) : le' a.val b.val := f.down.down

def hom {a b : Obj.{u}} (h : le' a.val b.val) : a ⟶ b := ⟨⟨h⟩⟩

instance subs (a b : Obj.{u}) : Subsingleton (a ⟶ b) := ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

noncomputable def FF : Obj.{u} ⥤ L where
  obj a := a.val
  map f := homOfLE (show ((_ : Obj).val : L) ≤ (_ : Obj).val from hle f)

noncomputable def GG : L ⥤ Obj.{u} where
  obj a := ⟨a⟩
  map f := hom (show le' _ _ from leOfHom f)

noncomputable def eqv : Obj.{u} ≌ L :=
  CategoryTheory.Equivalence.mk FF GG (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; exact Subsingleton.elim _ _))
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; exact Subsingleton.elim _ _))

abbrev zz : Bool × Bool := (false, false)
abbrev xx : Bool × Bool := (true, false)
abbrev yy : Bool × Bool := (false, true)

abbrev wq (a b : Bool × Bool) : Prop := a = b ∨ (a = zz ∧ b = xx)
abbrev cq (a b : Bool × Bool) : Prop := ¬ (a = zz ∧ b = xx)

instance : CategoryWithWeakEquivalences Obj.{u} := ⟨fun a b _ => wq a.val b.val⟩
instance : CategoryWithCofibrations Obj.{u} := ⟨fun a b _ => cq a.val b.val⟩
instance : CategoryWithFibrations Obj.{u} := ⟨⊤⟩

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8192 in
lemma w_comp : ∀ a b c : Bool × Bool, le' a b → le' b c → wq a b → wq b c → wq a c := by decide
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8192 in
lemma w_post : ∀ a b c : Bool × Bool, le' a b → le' b c → wq b c → wq a c → wq a b := by decide
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8192 in
lemma w_pre : ∀ a b c : Bool × Bool, le' a b → le' b c → wq a b → wq a c → wq b c := by decide
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8192 in
lemma l4a : ∀ a b c d : Bool × Bool, le' a b → le' a c → le' c d → le' b d → cq a b → wq a b →
    le' b c := by decide
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8192 in
lemma l4b : ∀ a b c d : Bool × Bool, le' a b → le' a c → le' c d → le' b d → cq a b → wq c d →
    le' b c := by decide
lemma cq_refl : ∀ a : Bool × Bool, cq a a := by decide

lemma retract_vals {X Y Z W : Obj.{u}} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g) :
    X.val = Z.val ∧ Y.val = W.val :=
  ⟨le'_antisymm _ _ (hle h.i.left) (hle h.r.left), le'_antisymm _ _ (hle h.i.right) (hle h.r.right)⟩

instance i2 : (weakEquivalences Obj.{u}).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := w_comp _ _ _ (hle f) (hle g) hf hg
  of_postcomp f g hg hfg := w_post _ _ _ (hle f) (hle g) hg hfg
  of_precomp f g hf hfg := w_pre _ _ _ (hle f) (hle g) hf hfg

instance i3a : (weakEquivalences Obj.{u}).IsStableUnderRetracts where
  of_retract {X Y Z W} {f g} h hg := by
    obtain ⟨h1, h2⟩ := retract_vals h
    show wq X.val Y.val
    rw [h1, h2]; exact hg

instance i3b : (fibrations Obj.{u}).IsStableUnderRetracts where
  of_retract _ _ := trivial

instance i3c : (cofibrations Obj.{u}).IsStableUnderRetracts where
  of_retract {X Y Z W} {f g} h hg := by
    obtain ⟨h1, h2⟩ := retract_vals h
    show cq X.val Y.val
    rw [h1, h2]; exact hg

lemma i4a {A B X Y : Obj.{u}} (i : A ⟶ B) (p : X ⟶ Y) [hc : Cofibration i] [hw : WeakEquivalence i]
    [Fibration p] : HasLiftingProperty i p :=
  ⟨fun {f g} _ => ⟨⟨{
    l := hom (l4a _ _ _ _ (hle i) (hle f) (hle p) (hle g) hc.mem hw.mem)
    fac_left := Subsingleton.elim _ _
    fac_right := Subsingleton.elim _ _ }⟩⟩⟩

lemma i4b {A B X Y : Obj.{u}} (i : A ⟶ B) (p : X ⟶ Y) [hc : Cofibration i] [Fibration p]
    [hw : WeakEquivalence p] : HasLiftingProperty i p :=
  ⟨fun {f g} _ => ⟨⟨{
    l := hom (l4b _ _ _ _ (hle i) (hle f) (hle p) (hle g) hc.mem hw.mem)
    fac_left := Subsingleton.elim _ _
    fac_right := Subsingleton.elim _ _ }⟩⟩⟩

instance i5a : MorphismProperty.HasFactorization (trivialCofibrations Obj.{u}) (fibrations Obj.{u}) where
  nonempty_mapFactorizationData {X Y} f := ⟨{
    Z := X
    i := 𝟙 X
    p := f
    fac := Subsingleton.elim _ _
    hi := ⟨cq_refl _, Or.inl rfl⟩
    hp := trivial }⟩

instance i5b : MorphismProperty.HasFactorization (cofibrations Obj.{u}) (trivialFibrations Obj.{u}) where
  nonempty_mapFactorizationData {X Y} f := by
    by_cases hX : X.val = zz ∧ Y.val = xx
    · exact ⟨{
        Z := X
        i := 𝟙 X
        p := f
        fac := Subsingleton.elim _ _
        hi := cq_refl _
        hp := ⟨trivial, Or.inr hX⟩ }⟩
    · exact ⟨{
        Z := Y
        i := f
        p := 𝟙 Y
        fac := Subsingleton.elim _ _
        hi := hX
        hp := ⟨trivial, Or.inl rfl⟩ }⟩

noncomputable instance model : ModelCategory Obj.{u} where
  cm1a := ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence eqv.functor⟩
  cm1b := ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence eqv.functor⟩
  cm4a i p _ _ _ := i4a i p
  cm4b i p _ _ _ := i4b i p

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8192 in
lemma final : ∀ a' b' d' r p : Bool × Bool, le' a' zz → wq a' zz → le' a' b' → cq a' b' →
    le' b' xx → wq b' xx → le' a' d' → cq a' d' → le' d' yy → wq d' yy → (le' b' d' → le' r d') →
    le' d' r → le' r p → le' xx p → le' yy p → wq r p → False := by decide

theorem disc : ¬ (∀ (C : Type u) [Category.{v} C] [ModelCategory C]
        (A B D : C) (f : A ⟶ B) (g : A ⟶ D),
      ∃ (P : C) (i : B ⟶ P) (j : D ⟶ P),
        f ≫ i = g ≫ j ∧
        ∃ (A' B' D' : C) (f' : A' ⟶ B') (g' : A' ⟶ D')
          (a : A' ⟶ A) (b : B' ⟶ B) (d : D' ⟶ D),
          (cofibrations C) (initial.to A') ∧
          (cofibrations C) f' ∧ (cofibrations C) g' ∧
          (weakEquivalences C) a ∧ (weakEquivalences C) b ∧
          (weakEquivalences C) d ∧
          f' ≫ b = a ≫ f ∧ g' ≫ d = a ≫ g ∧
          ∃ (R : C) (s : B' ⟶ R) (t : D' ⟶ R) (h : R ⟶ P),
            IsPushout f' g' s t ∧ s ≫ h = b ≫ i ∧
            t ≫ h = d ≫ j ∧ (weakEquivalences C) h) := by
  intro H
  obtain ⟨P, i, j, -, A', B', D', f', g', a, b, d, -, hf', hg', ha, hb, hd, -, -, R, s, t, h,
    hpo, -, -, hh⟩ := H Obj.{u} (⟨zz⟩ : Obj.{u}) ⟨xx⟩ ⟨yy⟩ (hom (by decide)) (hom (by decide))
  have hRD : B'.val ≤ D'.val → R.val ≤ D'.val := fun hbd =>
    hle (hpo.desc (hom hbd) (𝟙 D') (Subsingleton.elim _ _))
  exact final A'.val B'.val D'.val R.val P.val (hle a) ha (hle f') hf' (hle b) hb (hle g') hg'
    (hle d) hd hRD (hle t) (hle h) (hle i) (hle j) hh

end MO339911

theorem OMA.solution : type_of% @OMA.S_mo_339911.main := MO339911.disc
