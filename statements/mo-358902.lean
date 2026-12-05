import Mathlib

/-!
# If all 2-faces of a polytopal complex with trivial first homology are even polygons, is the edge-graph bipartite?

Source: https://mathoverflow.net/questions/358902

A polytopal complex has an edge-graph (1-skeleton) `G` on a finite vertex set `V` and a finite
collection of 2-faces indexed by `F`, each bounded by a simple cycle `faceCycle f` in `G`.
The question asks whether, assuming the first homology group of the complex is trivial (for
example, for any convex polytope or simply connected polytopal complex), the edge-graph `G` is
bipartite if and only if every 2-face is a `2n`-gon (has an even number of edges).

Conventions:
* Alternating integral 1-chains on `G` are antisymmetric functions `c : V → V → ℤ` supported on
  edges of `G`, avoiding any arbitrary choice of edge orientation.
* The boundary operator `bdry1 : C₁(G; ℤ) → C₀(G; ℤ)` computes net inflow `∑ u, c u v` at each
  vertex `v`, so the 1-chain `walkChain w` of a walk `w` from `u` to `v` has boundary `δ_v - δ_u`.
* Trivial first integral homology `H₁(X; ℤ) = 0` is stated directly as `ker ∂₁ ⊆ im ∂₂`: every
  1-cycle is an integral linear combination of the 2-face boundary cycles `walkChain (faceCycle f)`.
* Bipartiteness of the edge-graph `G` is `G.Colorable 2`.
-/

namespace OMA.S_mo_358902

/-- An alternating integral 1-chain supported on the edges of a simple graph `G`:
`c u v = 0` whenever `u` and `v` are not adjacent, and `c u v = -c v u`. -/
def IsOneChain {V : Type} (G : SimpleGraph V) (c : V → V → ℤ) : Prop :=
  (∀ u v, ¬ G.Adj u v → c u v = 0) ∧ (∀ u v, c u v = - c v u)

/-- The boundary operator `∂₁ : C₁(G; ℤ) → C₀(G; ℤ)`, computing net inflow at each vertex. -/
def bdry1 {V : Type} [Fintype V] (c : V → V → ℤ) (v : V) : ℤ :=
  ∑ u : V, c u v

/-- The elementary alternating 1-chain of the oriented edge `(a, b)`. -/
def edgeChain {V : Type} [DecidableEq V] (a b x y : V) : ℤ :=
  (if x = a ∧ y = b then 1 else 0) - (if x = b ∧ y = a then 1 else 0)

/-- The alternating 1-chain associated to a walk in `G`. -/
def walkChain {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → V → V → ℤ
  | _, _, .nil => fun _ _ => 0
  | _, _, .cons (u := a) (v := b) _ w => fun x y => edgeChain a b x y + walkChain w x y

/-- In any finite 2-dimensional polytopal complex with trivial first integral homology, the
edge-graph is bipartite (`G.Colorable 2`) if and only if every 2-face has an even number of sides. -/
theorem main :
    ∀ (V F : Type) [Fintype V] [DecidableEq V] [Fintype F]
      (G : SimpleGraph V) (faceBase : F → V)
      (faceCycle : ∀ f : F, G.Walk (faceBase f) (faceBase f)),
      (∀ f : F, (faceCycle f).IsCycle) →
      (∀ c : V → V → ℤ, IsOneChain G c → (∀ v, bdry1 c v = 0) →
        ∃ α : F → ℤ, ∀ u v, c u v = ∑ f : F, α f * walkChain (faceCycle f) u v) →
      (G.Colorable 2 ↔ ∀ f : F, Even (faceCycle f).length) := by
  sorry

end OMA.S_mo_358902
