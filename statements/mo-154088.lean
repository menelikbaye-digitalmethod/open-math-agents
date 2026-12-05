import Mathlib
/-! # Two questions on the fibered category of enriched categories
https://mathoverflow.net/questions/154088

Both general assertions are tested in the cartesian symmetric monoidal category
of sets. For the second use the strong symmetric monoidal right adjoint
`A ↦ A × A`, right adjoint to `A ↦ Bool × A`. Its change of enrichment is `sq`.
-/
namespace OMA.S_mo_154088

/-- A Set-enriched category with prescribed object set. -/
structure Cat (X : Type) where
  hom : X → X → Type
  id : ∀ x, hom x x
  comp : ∀ {x y z}, hom x y → hom y z → hom x z
  lid : ∀ {x y} (a : hom x y), comp (id x) a = a
  rid : ∀ {x y} (a : hom x y), comp a (id y) = a
  assoc : ∀ {w x y z} (a : hom w x) (b : hom x y) (c : hom y z), comp (comp a b) c = comp a (comp b c)

/-- A Set-enriched functor lying over a given object function. -/
structure Map {X Y : Type} (C : Cat X) (D : Cat Y) (f : X → Y) where
  act : ∀ {x y}, C.hom x y → D.hom (f x) (f y)
  mid : ∀ x, act (C.id x) = D.id (f x)
  mcomp : ∀ {x y z} (a : C.hom x y) (b : C.hom y z), act (C.comp a b) = D.comp (act a) (act b)

/-- Reindexing, i.e. the domain of the canonical cartesian lift. -/
def res {X Y : Type} (C : Cat Y) (f : X → Y) : Cat X where
  hom x y := C.hom (f x) (f y)
  id x := C.id (f x)
  comp := C.comp
  lid := C.lid
  rid := C.rid
  assoc := C.assoc

def sq {X : Type} (C : Cat X) : Cat X where
  hom x y := C.hom x y × C.hom x y
  id x := (C.id x, C.id x)
  comp a b := (C.comp a.1 b.1, C.comp a.2 b.2)
  lid a := by simp [C.lid]
  rid a := by simp [C.rid]
  assoc a b c := by simp [C.assoc]

def Co {X Y : Type} {C : Cat X} {D : Cat Y} {f : X → Y} (u : Map C D f) : Prop :=
  ∀ (Z : Type) (E : Cat Z) (g : Y → Z) (v : Map C E (g ∘ f)), ∃! w : Map D E g, ∀ x y (a : C.hom x y), w.act (u.act a) = v.act a

/-- Existence of opcartesian lifts stable under cartesian base change. -/
def BC : Prop := ∀ (X Y : Type) (C : Cat X) (f : X → Y), ∃ (D : Cat Y) (u : Map C D f), Co u ∧ ∀ (P S : Type) (i : P → X) (p : P → S) (j : S → Y) (e : ∀ t, f (i t) = j (p t)), (∀ x s, f x = j s → ∃! t, i t = x ∧ p t = s) → ∃ v : Map (res C i) (res D j) p, Co v ∧ ∀ x y (a : C.hom (i x) (i y)), v.act a = cast (congrArg₂ D.hom (e x) (e y)) (u.act a)

/-- Universal unit over the identity for a left adjoint over Set to `sq`. -/
def Univ {X : Type} {C L : Cat X} (e : Map C (sq L) id) : Prop := ∀ (Y : Type) (D : Cat Y) (f : X → Y) (v : Map C (sq D) f), ∃! w : Map L D f, ∀ x y (a : C.hom x y), (w.act (e.act a).1, w.act (e.act a).2) = v.act a

def re {X Y : Type} {C L : Cat Y} (e : Map C (sq L) id) (j : X → Y) : Map (res C j) (sq (res L j)) id where
  act a := e.act a
  mid x := e.mid (j x)
  mcomp a b := e.mcomp a b

/-- A fibered left adjoint gives universal units over identities that remain
universal under all reindexings. -/
def Fib : Prop := ∀ (Y : Type) (C : Cat Y), ∃ (L : Cat Y) (e : Map C (sq L) id), Univ e ∧ ∀ (X : Type) (j : X → Y), Univ (re e j)

theorem main : ¬ BC ∧ ¬ Fib := by sorry
end OMA.S_mo_154088
