import Mathlib

namespace OMA.S_mo_381972

def D (X : Type) := Nat × X

def dmap {X Y : Type} (f : X → Y) : D X → D Y := Prod.map id f

/-- Differential rig categories.
Source: https://mathoverflow.net/questions/381972

A counterexample in the rig category of types: `D = Nat × -` is an endofunctor
with natural coproduct and Leibniz equivalences, but its value on the tensor
unit is not initial. Naturality is stated elementwise for arbitrary maps in
both variables. Initiality means a unique map to every type.
-/
theorem main :
    (∀ (X : Type) (x : D X), dmap (id : X → X) x = x) ∧
    (∀ (X Y Z : Type) (f : X → Y) (g : Y → Z) (x : D X),
      dmap (g ∘ f) x = dmap g (dmap f x)) ∧
    (∃ s : ∀ X Y : Type, D (X ⊕ Y) ≃ (D X ⊕ D Y),
      ∀ (X Y X' Y' : Type) (f : X → X') (g : Y → Y') (x : D (X ⊕ Y)),
      s X' Y' (dmap (Sum.map f g) x) = Sum.map (dmap f) (dmap g) (s X Y x)) ∧
    (∃ p : ∀ X Y : Type, D (X × Y) ≃ ((D X × Y) ⊕ (X × D Y)),
      ∀ (X Y X' Y' : Type) (f : X → X') (g : Y → Y') (x : D (X × Y)),
      p X' Y' (dmap (Prod.map f g) x) =
        Sum.map (Prod.map (dmap f) g) (Prod.map f (dmap g)) (p X Y x)) ∧
    ¬ (∀ X : Type, ∃! f : D PUnit → X, True) := by
  sorry

end OMA.S_mo_381972
