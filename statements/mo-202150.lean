import Mathlib
/-! # Pro-p topology on free group
https://mathoverflow.net/questions/202150 -/
namespace OMA.S_mo_202150
abbrev Word (A : Type) := List (A × Bool)
def val {A : Type} (w : Word A) : FreeGroup A := (w.map (fun (a,b) => if b then FreeGroup.of a else (FreeGroup.of a)⁻¹)).prod
/-- Word action data of the pointed Stallings inverse automaton, in right-action order. -/
structure Core (A Q M : Type) [Monoid M] where
  base : Q
  read : Word A → M
  app : M → Q → Option Q
  empty : read [] = 1
  join : ∀ u v, read (u ++ v) = read u * read v
  act : ∀ m n q, app (m*n) q = (app m q).bind (app n)
  reach : ∀ q, ∃ w, app (read w) base = some q
  back : ∀ q, ∃ w, app (read w) q = some base
  inverse : ∀ a : A, read [(a,false)] * read [(a,true)] * read [(a,false)] = read [(a,false)]
  onto : Function.Surjective read
  faithful : Function.Injective app
/-- Relational morphisms represented by their multiplicatively closed graphs. -/
def Rel {M G : Type} [Monoid M] [Group G] (R : M → G → Prop) : Prop := (∀ m, ∃ g, R m g) ∧ R 1 1 ∧ ∀ m g n h, R m g → R n h → R (m*n) (g*h)
def kernel (p : ℕ) {M : Type} [Monoid M] (m : M) : Prop := ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → ∀ R : M → G → Prop, Rel R → R m 1
theorem main : ∀ (p : ℕ) [Fact p.Prime] (A Q M : Type) [Monoid M] [Finite M] [Finite Q] (C : Core A Q M) (H : Subgroup (FreeGroup A)), H.FG → (∀ x, x ∈ H ↔ ∃ w, val w = x ∧ C.app (C.read w) C.base = some C.base) → (∀ (G : Type) [Group G] [Finite G], IsPGroup p G → ∀ f : FreeGroup A →* G, H.map f = (⊤ : Subgroup (FreeGroup A)).map f) → ∀ i j : Q, ∃ m : M, kernel p m ∧ C.app m i = some j := by sorry
end OMA.S_mo_202150
