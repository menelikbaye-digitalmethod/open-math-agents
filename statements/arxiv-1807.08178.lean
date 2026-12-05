import Mathlib

/-!
# Even-uniform hypergraphs with at most 2^(r-1) edges are 2-DP-colorable

Source: https://arxiv.org/abs/1807.08178, Theorem 1.18 (Anton Bernshteyn and Alexandr Kostochka,
"DP-colorings of hypergraphs")

A hypergraph on a set X is a family H of subsets of X. A k-fold cover of H (Definition 1.10) is a
family F of partial maps from X to k colours such that the domain of every member of F is an edge
of H and any two distinct members of F with the same domain are disjoint as sets of pairs, that is,
they disagree at every point of their common domain. A colouring f : X → k is an F-colouring
(Definition 1.9) if it contains no member of F, that is, every member of F disagrees with f
somewhere on its domain. H is k-DP-colorable (Definition 1.11) if every k-fold cover of H admits an
F-colouring.

Theorem 1.18 says that for even r ≥ 1 the least number of edges of an r-uniform hypergraph that is
not 2-DP-colorable is at least 2^(r-1) + 1. Equivalently: every r-uniform hypergraph with at most
2^(r-1) edges is 2-DP-colorable, which is what `main` states.

Modelling notes. Edges are finite sets (`Finset X`) and the hypergraph is a finite family of them;
the ground type X is arbitrary. A partial map with finite domain e is a dependent pair of e and a
function on the subtype of e, so two partial maps are equal exactly when they are equal as sets of
pairs. Colours are `Fin k`. The paper asks whether the bound can also be improved for odd r; that
question is not stated here, only the proved even case.
-/

namespace OMA.S_arxiv_1807_08178

/-- A partial map from `X` to `Fin k` with finite domain: the domain together with the values. -/
abbrev PartialMap (X : Type*) (k : ℕ) : Type _ := Σ e : Finset X, (e → Fin k)

/-- `F` is a `k`-fold cover of the hypergraph `H` (Definition 1.10): every member of `F` has its
domain in `H`, and two distinct members of `F` with the same domain take different values at every
point of that domain. -/
def IsCover {X : Type*} (k : ℕ) (H : Finset (Finset X)) (F : Set (PartialMap X k)) : Prop :=
  (∀ φ ∈ F, φ.1 ∈ H) ∧
    ∀ φ ∈ F, ∀ ψ ∈ F, φ ≠ ψ → φ.1 = ψ.1 →
      ∀ (x : X) (hx : x ∈ φ.1) (hy : x ∈ ψ.1), φ.2 ⟨x, hx⟩ ≠ ψ.2 ⟨x, hy⟩

/-- `f` is an `F`-colouring (Definition 1.9): `f` avoids every member of `F`, that is, no member of
`F` is contained in `f`. -/
def IsColoring {X : Type*} {k : ℕ} (F : Set (PartialMap X k)) (f : X → Fin k) : Prop :=
  ∀ φ ∈ F, ∃ (x : X) (hx : x ∈ φ.1), f x ≠ φ.2 ⟨x, hx⟩

/-- `H` is `k`-DP-colorable (Definition 1.11): every `k`-fold cover of `H` has a colouring. -/
def DPColorable {X : Type*} (k : ℕ) (H : Finset (Finset X)) : Prop :=
  ∀ F : Set (PartialMap X k), IsCover k H F → ∃ f : X → Fin k, IsColoring F f

theorem main : ∀ (X : Type*) (r : ℕ), Even r → 0 < r →
    ∀ H : Finset (Finset X), (∀ e ∈ H, e.card = r) → H.card ≤ 2 ^ (r - 1) →
      DPColorable 2 H := by
  sorry

end OMA.S_arxiv_1807_08178
