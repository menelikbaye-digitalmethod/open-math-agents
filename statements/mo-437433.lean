import Mathlib
/-! # Is there a canonical product on the category of monads on Set?
https://mathoverflow.net/questions/437433

Object-level necessary condition: the value of the partial product at a composable pair must be isomorphic to the composite for each supplied law. We use the pointwise presentation of monads on types.
-/
namespace OMA.S_mo_437433
structure M where
  F : Type → Type
  pure : {X : Type} → X → F X
  bind : {X Y : Type} → F X → (X → F Y) → F Y
  left : ∀ {X Y} (x : X) (f : X → F Y), bind (pure x) f = f x
  right : ∀ {X} (x : F X), bind x pure = x
  assoc : ∀ {X Y Z} (x : F X) (f : X → F Y) (g : Y → F Z), bind (bind x f) g = bind x (fun a => bind (f a) g)
def M.map (S : M) {X Y} (f : X → Y) (x : S.F X) := S.bind x (fun a => S.pure (f a))
def M.join (S : M) {X} (x : S.F (S.F X)) := S.bind x id
structure Law (S T : M) where
  d : {X : Type} → S.F (T.F X) → T.F (S.F X)
  natural : ∀ {X Y} (f : X → Y) (x), d (S.map (T.map f) x) = T.map (S.map f) (d x)
  unitS : ∀ {X} (x : T.F X), d (S.pure x) = T.map S.pure x
  unitT : ∀ {X} (x : S.F X), d (S.map T.pure x) = T.pure x
  mulS : ∀ {X} (x : S.F (S.F (T.F X))), d (S.join x) = T.map S.join (d (S.map d x))
  mulT : ∀ {X} (x : S.F (T.F (T.F X))), d (S.map T.join x) = T.join (T.map d (d x))
def Law.seq {S T} (l : Law S T) {X Y} (x : T.F (S.F X)) (f : X → T.F (S.F Y)) := T.bind x (fun s => T.map S.join (l.d (S.map f s)))
structure Represents (P S T : M) (l : Law S T) where
  e : (X : Type) → T.F (S.F X) ≃ P.F X
  pure : ∀ {X} (x : X), e X (T.pure (S.pure x)) = P.pure x
  bind : ∀ {X Y} (x : T.F (S.F X)) (f : X → T.F (S.F Y)), e Y (l.seq x f) = P.bind (e X x) (fun a => e Y (f a))
theorem main : ∃ tensor : M → M → Option M, ∀ (S T : M) (l : Law S T), ∃ P, tensor S T = some P ∧ Nonempty (Represents P S T l) := by sorry
end OMA.S_mo_437433
