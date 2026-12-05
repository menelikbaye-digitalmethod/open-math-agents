import Mathlib

/-!
# MathOverflow 319180: Refining monotone-light factorizations

Source: https://mathoverflow.net/questions/319180
Credit: @YevhenDiachenko0

For a continuous map `f : X → Y` let `E` be the decomposition of `X` into the connected components
of the fibres of `f`, and `π : X → X/E` the quotient map. Question: if `f` is separated and locally
universally closed (in the sense defined in the post), with compact fibres if necessary, is `π`
closed? The statement says: yes when the fibres are compact, and the compact-fibre hypothesis
cannot be dropped.

Conventions. `π` is closed exactly when the `E`-saturation of every closed set is closed, and this
is how closedness of `π` is stated. A universally closed induced map `U → V` is rendered by
Mathlib's `IsProperMap` (continuous and universally closed; `f` is continuous anyway). As in the
post, `U` and `V` are neighbourhoods, not necessarily open (this is what makes `X → 1` locally
universally closed exactly for locally compact `X`). Separated is Mathlib's `IsSeparatedMap`.
-/

namespace OMA.S_mo_319180

/-- The definition from the question: `f` is locally universally closed if for every point `x`
and every open neighbourhood `W` of `x` there are neighbourhoods `U ⊆ W` of `x` and `V` of `f x`
with `f U ⊆ V` such that the induced map `U → V` is universally closed (`IsProperMap`: continuous
and universally closed). -/
def LocallyUniversallyClosed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ (x : X) (W : Set X), IsOpen W → x ∈ W →
    ∃ (U : Set X) (V : Set Y) (h : Set.MapsTo f U V),
      U ∈ nhds x ∧ U ⊆ W ∧ V ∈ nhds (f x) ∧ IsProperMap (Set.MapsTo.restrict f U V h)

/-- The saturation of `C` for the decomposition `E` of `X` into the connected components of the
fibres of `f`: all points lying in the fibre component of some point of `C`. -/
def Sat {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (C : Set X) : Set X :=
  {x : X | ∃ c ∈ C, f c = f x ∧ x ∈ connectedComponentIn (f ⁻¹' {f c}) c}

/-- The quotient map `π : X → X/E` is closed: saturations of closed sets are closed. -/
def PiClosed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ C : Set X, IsClosed C → IsClosed (Sat f C)

theorem main :
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → IsSeparatedMap f → LocallyUniversallyClosed f →
      (∀ y : Y, IsCompact (f ⁻¹' {y})) → PiClosed f) ∧
    ¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → IsSeparatedMap f → LocallyUniversallyClosed f → PiClosed f) := by
  sorry

end OMA.S_mo_319180
