import Mathlib
/-! # For which locally ringed spaces is the structure sheaf given by LRS morphisms to the real line?
https://mathoverflow.net/questions/343614

Example for the smooth target: arbitrary spaces with the sheaf of continuous real functions.
We spell out the sheaf maps on opens. Locality on germs is the equivalence of vanishing
at corresponding points, since a continuous or smooth germ is a unit iff its value is nonzero.
-/
namespace OMA.S_mo_343614
open TopologicalSpace
open scoped ContDiff
abbrev SmoothOn (V : Opens ℝ) := {f : ℝ → ℝ // ContDiffOn ℝ ∞ f V}
/-- Pullbacks are specified on representatives of smooth functions on opens; the laws
include independence of representatives and compatibility with restriction. -/
structure MapToLine (Y : Type*) [TopologicalSpace Y] where
  base : C(Y, ℝ)
  pull (V : Opens ℝ) (f : SmoothOn V) : C({y : Y // base y ∈ V}, ℝ)
  restrict_eq (V W : Opens ℝ) (h : V ≤ W) (f : SmoothOn V) (g : SmoothOn W)
    (e : ∀ z ∈ V, f.val z = g.val z) (y : Y) (hy : base y ∈ V) :
    pull V f ⟨y,hy⟩ = pull W g ⟨y,h hy⟩
  const_eq (V : Opens ℝ) (c : ℝ) (y : {y : Y // base y ∈ V}) :
    pull V ⟨fun _ => c, contDiffOn_const⟩ y = c
  sub_eq (V : Opens ℝ) (f g : SmoothOn V) (y : {y : Y // base y ∈ V}) :
    pull V ⟨f.val - g.val, f.property.sub g.property⟩ y = pull V f y - pull V g y
  mul_eq (V : Opens ℝ) (f g : SmoothOn V) (y : {y : Y // base y ∈ V}) :
    pull V ⟨f.val * g.val, f.property.mul g.property⟩ y = pull V f y * pull V g y
  local_eq (V : Opens ℝ) (f : SmoothOn V) (y : {y : Y // base y ∈ V}) :
    pull V f y = 0 ↔ f.val (base y.val) = 0
noncomputable def coordinate {Y : Type*} [TopologicalSpace Y] (m : MapToLine Y) : C(Y, ℝ) :=
  (m.pull ⊤ ⟨id, contDiffOn_id⟩).comp ⟨fun y => ⟨y, trivial⟩, continuous_id.subtype_mk _⟩
theorem main : ∀ (X : Type*) [TopologicalSpace X] (U : Opens X),
    Function.Bijective (coordinate (Y := U)) := by sorry
end OMA.S_mo_343614
