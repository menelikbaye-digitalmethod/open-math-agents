import Mathlib

/-!
# Fixed points and universal maps for posets
Source: https://mathoverflow.net/questions/180252
Credit: @Aryan-Poonacha
Q1 asks: Given universal order-preserving f and g, is the composition universal too?
I omit Q2, about Cartesian products. There was no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
A map is universal when every order-preserving map with the same source and target
agrees with it somewhere. Q1 asks whether composition preserves this property.
-/
namespace OMA.S_mo_180252

universe u v w

def Universal {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y]
    (f : X →o Y) : Prop :=
  ∀ k : X →o Y, ∃ x : X, k x = f x

theorem main :
    ¬ (∀ (X : Type u) (Y : Type v) (Z : Type w)
        [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
        (f : X →o Y) (g : Y →o Z),
        Universal f → Universal g → Universal (g.comp f)) := by
  sorry

end OMA.S_mo_180252
