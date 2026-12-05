import Mathlib

/-! # Categorifying Hyperoperations
https://mathoverflow.net/questions/313441

A Set-valued tetrate for a base set and a natural height (thus also for a finite
height object, via its cardinality). At successor heights the evaluation map
represents the indicated product-to-base maps, not just their cardinalities.
-/
namespace OMA.S_mo_313441
universe u

def tower (κ : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => 1
  | n+1 => κ ^ tower κ n

structure Tetrate where
  obj : ℕ → Type u → Type u
  map : ∀ n {X Y : Type u}, (X ≃ Y) → (obj n X ≃ obj n Y)
  identity : ∀ n (X : Type u), map n (Equiv.refl X) = Equiv.refl _
  composition : ∀ n {X Y Z : Type u} (e : X ≃ Y) (d : Y ≃ Z),
    map n (e.trans d) = (map n e).trans (map n d)
  terminal : ∀ (X S : Type u), ∃! _f : S → obj 0 X, True
  ev : ∀ n (X : Type u), obj (n+1) X × obj n X → X
  exponential : ∀ n (X S : Type u) (f : S × obj n X → X),
    ∃! g : S → obj (n+1) X, ∀ s a, ev n X (g s, a) = f (s, a)
  natural_ev : ∀ n {X Y : Type u} (e : X ≃ Y) (b : obj (n+1) X) (a : obj n X),
    ev n Y (map (n+1) e b, map n e a) = e (ev n X (b,a))
  cardinality : ∀ n (X : Type u), Cardinal.mk (obj n X) = tower (Cardinal.mk X) n

theorem main : Nonempty Tetrate.{u} := by sorry
end OMA.S_mo_313441
