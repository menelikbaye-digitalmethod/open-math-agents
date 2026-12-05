import Mathlib
/-! # Mapping-cone homotopy
Source: https://mathoverflow.net/questions/303700
The quotient topology and the ordinary unit interval suffice; no restrictions on X or Y are needed.
-/
namespace OMA.S_mo_303700
abbrev Raw (X Y : Type*) := Unit ⊕ ((X × unitInterval) ⊕ Y)
inductive Glue {X Y : Type*} (f : X → Y) : Raw X Y → Raw X Y → Prop
| bottom (x : X) : Glue f (Sum.inl ()) (Sum.inr (Sum.inl (x, 0)))
| top (x : X) : Glue f (Sum.inr (Sum.inl (x, 1))) (Sum.inr (Sum.inr (f x)))
abbrev Cone {X Y : Type*} (f : X → Y) := Quot (Glue f)
def point {X Y : Type*} (f : X → Y) : Cone f := Quot.mk _ (Sum.inl ())
def segment {X Y : Type*} (f : X → Y) (x : X) (s : unitInterval) : Cone f := Quot.mk _ (Sum.inr (Sum.inl (x,s)))
def base {X Y : Type*} (f : X → Y) (y : Y) : Cone f := Quot.mk _ (Sum.inr (Sum.inr y))
theorem main : ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X,Y)) (g : C(Y,X)),
  ∃ H : C(Cone f × unitInterval, Cone f),
    (∀ t, H (point f,t) = point f) ∧
    (∀ x s t, H (segment f x s,t) = segment f (g (f x)) (min s t)) ∧
    (∀ y t, H (base f y,t) = segment f (g y) t) ∧
    (∀ z, H (z,0) = point f) ∧
    (∀ x s, H (segment f x s,1) = segment f (g (f x)) s) ∧
    (∀ y, H (base f y,1) = base f (f (g y))) := by sorry
end OMA.S_mo_303700
