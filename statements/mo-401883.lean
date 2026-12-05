import Mathlib

/-!
# Existence of a quasi-open (a.k.a. semi-open) map into a Cantor cube

Source: https://mathoverflow.net/questions/401883 (erz, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a topological space is extremally disconnected if the closure of any open set is
open. A continuous map is quasi-open if it maps nonempty open sets onto sets with nonempty
interior. If `K` is an extremally disconnected compact Hausdorff space without isolated
points, does there exist an infinite cardinal `α` and a quasi-open continuous map
`φ : K → {0,1}^α`?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* The Cantor cube `{0,1}^α` is the type of functions `α → Bool` with the product topology, for
  an infinite index type `α`. The index type is taken in `Type`; a commenter notes that it is
  enough to consider `α = ω`.
* A point `x` is isolated when `{x}` is open.

Status, from the answers under the source (not part of the statement): two answers describe
spaces `K` for which no such map exists.
-/

namespace OMA.S_mo_401883

universe u

/-- A quasi-open map: the image of every nonempty open set has nonempty interior. -/
def QuasiOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : X → Y) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → (interior (φ '' U)).Nonempty

theorem main :
    ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      [ExtremallyDisconnected K],
      (∀ x : K, ¬ IsOpen ({x} : Set K)) →
      ∃ (α : Type) (_ : Infinite α) (φ : K → (α → Bool)), Continuous φ ∧ QuasiOpen φ := by
  sorry

end OMA.S_mo_401883
