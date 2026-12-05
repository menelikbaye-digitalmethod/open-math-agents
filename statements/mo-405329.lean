import Mathlib

/-! # A-spaces vs generalized spaces
Source: https://mathoverflow.net/questions/405329 -/

namespace OMA.S_mo_405329

universe u

/-- A concrete site presented by its maps of points and its covering sieves.
For arbitrary predicates, `cover` means that the site arrows in the predicate
contain a covering sieve. -/
structure Site where
  Obj : Type u
  pts : Obj → Type u
  arr : ∀ U V, (pts U → pts V) → Prop
  ident : ∀ U, arr U U id
  comp : ∀ {U V W} {f : pts U → pts V} {g : pts V → pts W},
    arr U V f → arr V W g → arr U W (g ∘ f)
  point : Obj
  one : Unique (pts point)
  const : ∀ U (x : pts U), arr point U (fun _ => x)
  cover : ∀ U, (∀ V, (pts V → pts U) → Prop) → Prop
  top : ∀ U, cover U (fun V f => arr V U f)
  enlarge : ∀ {U} {S T : ∀ V, (pts V → pts U) → Prop},
    cover U S → (∀ V f, arr V U f → S V f → T V f) → cover U T
  pull : ∀ {U V} {f : pts V → pts U} {S}, arr V U f → cover U S →
    cover V (fun W g => S W (f ∘ g))
  trans : ∀ {U} {S T : ∀ V, (pts V → pts U) → Prop}, cover U S →
    (∀ V f, arr V U f → S V f → cover V (fun W g => T W (f ∘ g))) → cover U T
  jointly : ∀ {U} {S : ∀ V, (pts V → pts U) → Prop}, cover U S →
    ∀ x : pts U, ∃ V f, arr V U f ∧ S V f ∧ ∃ y : pts V, f y = x

variable (D : Site.{u})
abbrev Charts (X : Type u) := ∀ U : D.Obj, (D.pts U → X) → Prop

/-- The plots locally factoring through the charts. -/
def generated {X : Type u} (A : Charts D X) : Charts D X := fun U p =>
  D.cover U (fun V f => ∃ W g q, D.arr V W g ∧ A W q ∧ p ∘ f = q ∘ g)

/-- The underlying set of the space is the colimit of the chart domains,
with the arrows of the full chart category. -/
def atlas {X : Type u} (A : Charts D X) : Prop :=
  ∀ (Y : Type u) (c : ∀ U p, A U p → D.pts U → Y),
    (∀ U V p q (hp : A U p) (hq : A V q) f, D.arr U V f → p = q ∘ f →
      c U p hp = c V q hq ∘ f) →
    ∃! k : X → Y, ∀ U p (hp : A U p), k ∘ p = c U p hp

/-- Concrete sheaves in their plot presentation: point plots, restriction,
and the local test for membership in a subsheaf of the functions to X. -/
def plots {X : Type u} (P : Charts D X) : Prop :=
  (∀ x : X, P D.point (fun _ => x)) ∧
  (∀ U V p (f : D.pts V → D.pts U), P U p → D.arr V U f → P V (p ∘ f)) ∧
  (∀ U p S, D.cover U S → (∀ V f, D.arr V U f → S V f → P V (p ∘ f)) → P U p)

def preserves {X Y : Type u} (A : Charts D X) (B : Charts D Y) (h : X → Y) : Prop :=
  ∀ U p, A U p → B U (h ∘ p)

theorem main :
    (∀ (X : Type u) (P : Charts D X), plots D P → atlas D P ∧ generated D P = P) ∧
    (∀ (X : Type u) (A : Charts D X), atlas D A →
      plots D (generated D A) ∧ atlas D (generated D A) ∧
      generated D (generated D A) = generated D A) ∧
    (∀ (X Y : Type u) (A : Charts D X) (B : Charts D Y) (h : X → Y),
      preserves D A (generated D B) h ↔
        preserves D (generated D A) (generated D B) h) := by sorry

end OMA.S_mo_405329
