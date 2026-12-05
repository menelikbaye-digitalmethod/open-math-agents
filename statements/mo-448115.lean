import Mathlib

/-!
# Subdividing every edge twice keeps the number of perfect matchings

Source: https://mathoverflow.net/questions/448115, comment on the question by Brendan McKay:
"Alternatively, subdivide each edge of G with two new vertices. Now the number of perfect
matchings is the same as for G."

The claim: for a finite simple graph `G`, let `G''` be the graph obtained by replacing every
edge `uv` with a path `u - a - b - v` through two new vertices. Then `G''` and `G` have the same
number of perfect matchings.

Conventions: the two new vertices on the edge `uv` are the two darts (oriented edges) `(u, v)`
and `(v, u)` of `G`; the dart `(u, v)` is joined to `u` and to the reversed dart `(v, u)`, so
the vertex type of `G''` is `V ⊕ G.Dart`. A perfect matching is recorded by its partner map
`m`, with `m w` adjacent to `w` and `m (m w) = w` for every vertex `w`; this is a bijection
with the perfect matchings of the graph (the edges `{w, m w}`). Numbers are `Nat.card`.

Credit: @yhay81

Not stated: the question itself (whether counting perfect matchings stays #P-complete after
subdividing each edge once), and the comments' linear-time algorithm for that case.
-/

namespace OMA.S_mo_448115

/-- Adjacency of the double subdivision on `V ⊕ G.Dart`. -/
def SubAdj {V : Type} (G : SimpleGraph V) : V ⊕ G.Dart → V ⊕ G.Dart → Prop
  | Sum.inl u, Sum.inr d => d.fst = u
  | Sum.inr d, Sum.inl u => d.fst = u
  | Sum.inr d, Sum.inr e => e = d.symm
  | Sum.inl _, Sum.inl _ => False

/-- The graph `G''`: every edge `uv` of `G` replaced by the path `u - (u,v) - (v,u) - v`. -/
def doubleSubdivision {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.Dart) where
  Adj := SubAdj G
  symm := ⟨by
    rintro (u | d) (v | e) h <;> simp only [SubAdj] at h ⊢
    · exact h
    · exact h
    · rw [h, SimpleGraph.Dart.symm_symm]⟩
  loopless := ⟨by
    rintro (u | d) h <;> simp only [SubAdj] at h
    exact d.symm_ne h.symm⟩

/-- Perfect matchings of `H`, as partner maps. -/
def PerfectMatchings {W : Type} (H : SimpleGraph W) : Type :=
  {m : W → W // ∀ w, H.Adj w (m w) ∧ m (m w) = w}

theorem main : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    Nat.card (PerfectMatchings (doubleSubdivision G)) = Nat.card (PerfectMatchings G) := by
  sorry

end OMA.S_mo_448115
