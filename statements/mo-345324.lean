import Mathlib

/-!
# Exponential-size bounded-degree expanders inside the hypercube

Source: https://mathoverflow.net/questions/345324
Credit: @MBMMurad

The question: "Does the n dimensional hypercube graph contain large bounded degree expanders as
subgraphs? For example, of exponential size in n?" We state the positive answer to the explicit
example: there are a degree bound D, an expansion constant h > 0 and c > 1 such that for every
large n the n-cube has a subgraph with at least cⁿ vertices, maximum degree at most D and edge
expansion at least h. (The relaxed follow-up question, with D and h growing with n, is not
formalized.) A comment points to a lemma in arXiv:1502.00409 bounding the edge expansion of
bounded-degree subgraphs of the hypercube.

Conventions: vertices are `Fin n → Bool`; a subgraph is a vertex set V with a symmetric set of
cube edges inside V (not necessarily induced). The edge expansion is the minimum over nonempty
S ⊆ V with |S| ≤ |V|/2 of the number of edges from S to V \ S divided by |S|. Rational h and c
lose nothing (decrease them).
-/

namespace OMA.S_mo_345324

/-- The vertices of the `n`-cube. -/
abbrev Vertex (n : ℕ) := Fin n → Bool

/-- The number of coordinates in which `x` and `y` differ. -/
def hammingDist {n : ℕ} (x y : Vertex n) : ℕ := (Finset.univ.filter fun i => x i ≠ y i).card

/-- `E` is a symmetric set of cube edges between vertices of `V`. -/
def IsCubeSubgraph {n : ℕ} (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool) : Prop :=
  (∀ x y, E x y = E y x) ∧ ∀ x y, E x y = true → x ∈ V ∧ y ∈ V ∧ hammingDist x y = 1

/-- The degree of `x` in the subgraph. -/
def degree {n : ℕ} (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool) (x : Vertex n) : ℕ :=
  (V.filter fun y => E x y = true).card

/-- The number of edges between `S` and `V \ S`. -/
def boundary {n : ℕ} (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool)
    (S : Finset (Vertex n)) : ℕ :=
  ∑ x ∈ S, ((V \ S).filter fun y => E x y = true).card

/-- Edge expansion at least `h`: every nonempty `S ⊆ V` with `|S| ≤ |V|/2` has at least `h |S|`
edges leaving it. -/
def Expands {n : ℕ} (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool) (h : ℚ) : Prop :=
  ∀ S ∈ V.powerset, 0 < S.card → 2 * S.card ≤ V.card → h * (S.card : ℚ) ≤ (boundary V E S : ℚ)

/-- Bounded-degree expanders of exponential size exist in all large hypercubes. -/
theorem main : ∃ (D : ℕ) (h c : ℚ), 0 < h ∧ 1 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool),
      IsCubeSubgraph V E ∧ c ^ n ≤ (V.card : ℚ) ∧ (∀ x ∈ V, degree V E x ≤ D) ∧ Expands V E h := by
  sorry

end OMA.S_mo_345324
