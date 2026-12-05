import Mathlib

/-!
# Basic properties of oddomorphisms between graphs

Source: https://arxiv.org/abs/2206.10321, Lemmas 3.14, 3.18, 4.1 and 5.1 (David E. Roberson,
"Oddomorphisms and homomorphism indistinguishability over graphs of bounded degree")

Let F and G be finite simple graphs and ψ a homomorphism from F to G. A vertex a of F is odd
(respectively even) with respect to ψ if, for every neighbour v of ψ(a) in G, the number of
neighbours of a in F that ψ sends to v is odd (respectively even). An oddomorphism from F to G
(Definition 3.9) is a homomorphism ψ such that (1) every vertex of F is odd or even with respect
to ψ, and (2) every fibre of ψ contains an odd number of odd vertices.

The theorem states four results the paper proves about this notion:

* Lemma 3.14: the identity map of a graph G is an oddomorphism from G to itself;
* Lemma 3.18: an odd covering map from F to G (a surjection that maps the neighbourhood of every
  vertex a bijectively onto the neighbourhood of ψ(a), and all of whose fibres have odd size) is
  an oddomorphism from F to G;
* Lemma 4.1 (first assertion): if ψ is an oddomorphism from F to G and a is an odd vertex, then
  the degree of a in F is at least the degree of ψ(a) in G;
* Lemma 5.1: the composition of an oddomorphism from F to G with an oddomorphism from G to H is
  an oddomorphism from F to H.

Modelling notes. Graphs are `SimpleGraph`s on finite vertex types; a map is a plain function on
vertices and being a homomorphism is part of `IsOddomorphism`. Cardinalities are `Set.ncard`.
The paper states Lemma 3.14 for connected G; connectedness is not needed and is not assumed here.
The second assertion of Lemma 4.1 (on maximum degrees and weak oddomorphisms) and the
statements involving the graphs G_0 and G_1 are not included. The conjectures listed in the
paper's introduction are not what is stated here.
-/

namespace OMA.S_arxiv_2206_10321

/-- The vertex `a` of `F` is odd with respect to `ψ`: for every neighbour `v` of `ψ a` in `G`,
the number of neighbours of `a` in the fibre of `ψ` over `v` is odd. -/
def IsOddVertex {V W : Type*} (F : SimpleGraph V) (G : SimpleGraph W) (ψ : V → W) (a : V) :
    Prop :=
  ∀ v, G.Adj (ψ a) v → Odd (F.neighborSet a ∩ ψ ⁻¹' {v}).ncard

/-- The vertex `a` of `F` is even with respect to `ψ`: for every neighbour `v` of `ψ a` in `G`,
the number of neighbours of `a` in the fibre of `ψ` over `v` is even. -/
def IsEvenVertex {V W : Type*} (F : SimpleGraph V) (G : SimpleGraph W) (ψ : V → W) (a : V) :
    Prop :=
  ∀ v, G.Adj (ψ a) v → Even (F.neighborSet a ∩ ψ ⁻¹' {v}).ncard

/-- `ψ` is an oddomorphism from `F` to `G` (Definition 3.9): a homomorphism such that every
vertex of `F` is odd or even with respect to `ψ`, and every fibre of `ψ` contains an odd number
of odd vertices. -/
def IsOddomorphism {V W : Type*} (F : SimpleGraph V) (G : SimpleGraph W) (ψ : V → W) : Prop :=
  (∀ a b, F.Adj a b → G.Adj (ψ a) (ψ b)) ∧
  (∀ a, IsOddVertex F G ψ a ∨ IsEvenVertex F G ψ a) ∧
  ∀ v, Odd {a | ψ a = v ∧ IsOddVertex F G ψ a}.ncard

/-- `ψ` is an odd covering map from `F` to `G`: a surjection that restricts to a bijection from
the neighbourhood of each vertex `a` onto the neighbourhood of `ψ a`, with all fibres of odd
cardinality. -/
def IsOddCoveringMap {V W : Type*} (F : SimpleGraph V) (G : SimpleGraph W) (ψ : V → W) : Prop :=
  Function.Surjective ψ ∧
  (∀ a, Set.BijOn ψ (F.neighborSet a) (G.neighborSet (ψ a))) ∧
  ∀ v, Odd (ψ ⁻¹' {v}).ncard

theorem main : ∀ {V W X : Type*} [Finite V] [Finite W] [Finite X]
    (F : SimpleGraph V) (G : SimpleGraph W) (H : SimpleGraph X),
    IsOddomorphism G G id ∧
    (∀ ψ : V → W, IsOddCoveringMap F G ψ → IsOddomorphism F G ψ) ∧
    (∀ (ψ : V → W) (a : V), IsOddomorphism F G ψ → IsOddVertex F G ψ a →
      (G.neighborSet (ψ a)).ncard ≤ (F.neighborSet a).ncard) ∧
    (∀ (ψ₁ : V → W) (ψ₂ : W → X), IsOddomorphism F G ψ₁ → IsOddomorphism G H ψ₂ →
      IsOddomorphism F H (ψ₂ ∘ ψ₁)) := by
  sorry

end OMA.S_arxiv_2206_10321
