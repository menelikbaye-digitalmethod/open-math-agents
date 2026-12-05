import Mathlib

/-! # Homotopy pullback preserving functor
https://mathoverflow.net/questions/207508

Two counterexamples on sets, using the same endofunctor and square. In the discrete model structure all maps are fibrations, weak equivalences are bijections, and homotopy cartesian means cartesian. In the model structure with all maps weak equivalences, injections as cofibrations and surjections as fibrations (the injection/surjection weak factorization system), use the walking inverse arrow as the Reedy category. For a transformation from `a` to `g` with components `b,f`, the relative matching maps are `f` and the comparison to the set of compatible pairs. -/
namespace OMA.S_mo_207508

structure Endofunctor where
  obj : Type → Type
  map : {X Y : Type} → (X → Y) → obj X → obj Y
  map_id : ∀ {X} (x : obj X), map id x = x
  map_comp : ∀ {X Y Z} (f : X → Y) (g : Y → Z) (x : obj X), map (g ∘ f) x = map g (map f x)

def Cartesian {P X Y Z : Type} (a : P → X) (b : P → Y) (f : X → Z) (g : Y → Z) : Prop :=
  (∀ p, f (a p) = g (b p)) ∧ ∀ x y, f x = g y → ∃! p, a p = x ∧ b p = y

def ReedyFibration {P X Y Z : Type} (a : P → X) (b : P → Y) (f : X → Z) (g : Y → Z) : Prop :=
  (∀ p, f (a p) = g (b p)) ∧ Function.Surjective f ∧ ∀ x y, f x = g y → ∃ p, a p = x ∧ b p = y

theorem main : ∃ F : Endofunctor,
    (∀ {X Y} (f : X → Y), Function.Bijective f → Function.Bijective (F.map f)) ∧
    (∀ {X Y} (f : X → Y), Function.Surjective f → Function.Surjective (F.map f)) ∧
    ∃ (P X Y Z : Type) (a : P → X) (b : P → Y) (f : X → Z) (g : Y → Z),
      Cartesian a b f g ∧ ¬ Cartesian (F.map a) (F.map b) (F.map f) (F.map g) ∧
      ReedyFibration a b f g ∧ ¬ ReedyFibration (F.map a) (F.map b) (F.map f) (F.map g) := by sorry

end OMA.S_mo_207508
