import OMAStatements.S_mo_406909
import Mathlib

/-!
Disproof of mo-406909 (is `F (end F, end F)` always isomorphic to `end F`?).

Counterexample: the poset `0 < 1` as a category and `F (c, d) = not c`. Every wedge of `F` maps to
`F (1, 1) = 0`, so the end is `0`; but `F (0, 0) = 1`, and there is no morphism from `1` to `0`.

The statement is universe-polymorphic, so the category is built by hand with objects in an
arbitrary universe `u` and morphisms in an arbitrary universe `v`. It is thin (at most one
morphism between two objects), hence every equation between morphisms holds by `Subsingleton.elim`.
-/

namespace OMA.P_mo_406909

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

/-- The two objects `0` (`val = false`) and `1` (`val = true`), in an arbitrary universe `t`.
The universe `w` is the one the morphisms will live in; it is recorded in the type (the same
device as in Mathlib's `ULiftHom`) so that the category instance below is determined by the
type. -/
def Two.{w, t} : Type t :=
  let _ := PUnit.{w + 1}
  ULift.{t} Bool

/-- The boolean under an object of `Two`. -/
def Two.val (a : Two.{v, u}) : Bool := ULift.down a

/-- The object of `Two` over a boolean. -/
def Two.mk (b : Bool) : Two.{v, u} := ULift.up b

@[simp] lemma Two.val_mk (b : Bool) : (Two.mk.{v, u} b).val = b := rfl

/-- The poset category `0 < 1`: there is exactly one morphism from `a` to `b` when
`a.val ≤ b.val`, and none otherwise. -/
instance : Category.{v} Two.{v, u} where
  Hom a b := ULift.{v} (PLift (a.val ≤ b.val))
  id a := ⟨⟨le_refl _⟩⟩
  comp f g := ⟨⟨le_trans f.down.down g.down.down⟩⟩

instance (a b : Two.{v, u}) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (ULift.{v} (PLift (a.val ≤ b.val))))

/-- A morphism of `Two` from an inequality of the underlying booleans. -/
def homMk {a b : Two.{v, u}} (h : a.val ≤ b.val) : a ⟶ b := ULift.up ⟨h⟩

/-- A morphism of `Two` gives an inequality of the underlying booleans. -/
lemma le_of_hom {a b : Two.{v, u}} (f : a ⟶ b) : a.val ≤ b.val := f.down.down

/-- Negation of booleans is antitone. -/
lemma not_le_not {a b : Bool} (h : a ≤ b) : (!b) ≤ (!a) := by
  revert a b; decide

/-- Negation `c ↦ not c` on objects. -/
def neg (c : Two.{v, u}) : Two.{v, u} := Two.mk (!c.val)

/-- The bifunctor `F (c, d) = not c`: contravariant in `c`, constant in `d`. -/
def F : Two.{v, u}ᵒᵖ ⥤ Two.{v, u} ⥤ Two.{v, u} where
  obj c := (Functor.const Two.{v, u}).obj (neg c.unop)
  map {c d} f :=
    { app := fun _ => homMk (not_le_not (le_of_hom f.unop))
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  map_id _ := by ext; exact Subsingleton.elim _ _
  map_comp _ _ := by ext; exact Subsingleton.elim _ _

/-- The wedge of `F` with apex `0`. -/
def wedge : Wedge F.{v, u} :=
  Wedge.mk (F := F.{v, u}) (Two.mk false) (fun _ => homMk (Bool.false_le _))
    (fun _ _ _ => Subsingleton.elim _ _)

/-- The wedge with apex `0` is a limit wedge, that is, `0` is an end of `F`: the apex of any
wedge maps to `F (1, 1) = 0`. -/
def wedgeIsLimit : IsLimit wedge.{v, u} :=
  Multifork.IsLimit.mk _
    (fun E => homMk (le_of_hom (E.ι (Two.mk true : Two.{v, u}))))
    (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- The end of `F` exists. -/
instance : HasEnd F.{v, u} := ⟨⟨⟨wedge, wedgeIsLimit⟩⟩⟩

/-- No object `E` of `Two` that maps to `F (1, 1)` receives a morphism from `F (E, E)`. In
particular `F (E, E)` is not isomorphic to `E` for the end `E` of `F`. -/
lemma no_hom (E : Two.{v, u}) (p : E ⟶ (F.obj (op (Two.mk true))).obj (Two.mk true))
    (q : (F.obj (op E)).obj E ⟶ E) : False := by
  have h1 := le_of_hom p
  have h2 := le_of_hom q
  revert h1 h2
  cases hE : E.val <;> simp [F, neg, hE]

end OMA.P_mo_406909

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406909.main) := by
  intro h
  obtain ⟨e⟩ := h OMA.P_mo_406909.Two OMA.P_mo_406909.F
  exact OMA.P_mo_406909.no_hom _
    (CategoryTheory.Limits.end_.π OMA.P_mo_406909.F (OMA.P_mo_406909.Two.mk true)) e.hom
