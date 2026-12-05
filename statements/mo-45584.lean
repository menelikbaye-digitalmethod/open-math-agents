import Mathlib

/-!
# The Space of Cellular Maps

Source: https://mathoverflow.net/questions/45584

The question asks whether, for all CW complexes `X` and `Y`, the inclusion
`CW(X, Y) → map(X, Y)` of the subspace of cellular maps into the mapping space
of all continuous maps is a weak homotopy equivalence.

Conventions taken here:
* CW complexes are Hausdorff spaces equipped with Mathlib's `Topology.CWComplex`
  structure on `Set.univ`.
* `map(X, Y)` is `C(X, Y)` with the compact-open topology, and `CellularMap X Y`
  is the subtype of cellular maps equipped with the subspace topology.
* A continuous map `φ : C(A, B)` is a weak equivalence when it induces a
  bijection on `π₀` (`ZerothHomotopy`) and on `πₙ(A, a) → πₙ(B, φ a)` for
  every `n ≥ 1` and every basepoint `a : A`.
-/

namespace OMA.S_mo_45584

open scoped Topology

/-- A continuous map between CW complexes is cellular if it maps each `n`-skeleton
into the corresponding `n`-skeleton. -/
def IsCellularMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex (Set.univ : Set Y)]
    (f : C(X, Y)) : Prop :=
  ∀ n : ℕ, Set.MapsTo f
    (Topology.CWComplex.skeleton (Set.univ : Set X) n : Set X)
    (Topology.CWComplex.skeleton (Set.univ : Set Y) n : Set Y)

/-- The subspace of cellular maps inside the compact-open mapping space `C(X, Y)`. -/
abbrev CellularMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex (Set.univ : Set Y)] : Type _ :=
  {f : C(X, Y) // IsCellularMap X Y f}

/-- The continuous inclusion of the space of cellular maps into the space of all
continuous maps. -/
def incl (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex (Set.univ : Set Y)] :
    C(CellularMap X Y, C(X, Y)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The map on path components `π₀` induced by a continuous map. -/
def zerothHomotopyMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (φ : C(A, B)) : ZerothHomotopy A → ZerothHomotopy B :=
  Quotient.map' φ fun _ _ ⟨p⟩ => ⟨p.map φ.continuous⟩

/-- The map on the `n`-th homotopy group induced by a continuous map at basepoint `a`. -/
noncomputable def homotopyGroupMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (φ : C(A, B)) (n : ℕ) (a : A) : π_ n A a → π_ n B (φ a) :=
  Quotient.map'
    (fun p => ⟨φ.comp p.1, fun y hy => by simp [p.2 y hy]⟩)
    (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap φ⟩)

/-- A continuous map is a weak homotopy equivalence if it induces bijections on `π₀`
and on all homotopy groups `πₙ(A, a) → πₙ(B, φ a)` for `n ≥ 1`. -/
def IsWeakEquivalence {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (φ : C(A, B)) : Prop :=
  Function.Bijective (zerothHomotopyMap φ) ∧
    ∀ (n : ℕ) (a : A), Function.Bijective (homotopyGroupMap φ (n + 1) a)

/-- Claim: for all CW complexes `X` and `Y`, the inclusion `CellularMap X Y → C(X, Y)`
is a weak homotopy equivalence. -/
theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
      [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex (Set.univ : Set Y)],
      IsWeakEquivalence (incl X Y) := by
  sorry

end OMA.S_mo_45584
