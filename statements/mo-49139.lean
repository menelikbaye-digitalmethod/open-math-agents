import Mathlib

/-!
# MathOverflow 49139: Monotonic properties of harmonic functions on graphs

Source: https://mathoverflow.net/questions/49139
Credit: @YevhenDiachenko0

The question considers a finite connected graph with weights `p i j > 0` on ordered pairs of
adjacent vertices, normalised by `∑_{j ~ i} p i j = 1` at every vertex `i` (in general
`p i j ≠ p j i`), a source set `V₁⁺` and a sink set `V₁⁻`, and a function `f` with `f = 1` on the
source, `f = 0` on the sink and `f i = ∑_{j ~ i} p i j * f j` at every other vertex. It asks when
`f i > f j` holds for adjacent non-boundary `i, j` with `dist(i, V₁⁺) < dist(j, V₁⁺)` (graph
distance, weights ignored). Its concrete closing question, stated here, is whether this holds for
the triangle `Δ_N = {(x, y) ∈ ℤ² : x, y ≥ 0, x + y ≤ N - 1}` with its natural (nearest neighbour)
edges, source `(0, 0)` and sink `{x + y = N - 1}`, for general positive weights.

Conventions: the graph lives on `ℤ × ℤ`, points outside `Δ_N` being isolated; sums over the
neighbours of `i` are `finsum`s over `neighborSet i`; the distance is `SimpleGraph.dist`;
`N ≥ 2` so that source and sink are disjoint; the statement is for every `f` satisfying the
boundary conditions and the harmonic equations.
-/

namespace OMA.S_mo_49139

/-- The triangle `Δ_N = {(x, y) ∈ ℤ² : x ≥ 0, y ≥ 0, x + y ≤ N - 1}`. -/
def Tri (N : ℕ) : Set (ℤ × ℤ) :=
  {v | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 + v.2 ≤ (N : ℤ) - 1}

/-- The graph on `Δ_N` with the natural edges: two points of `Δ_N` are joined when they are
nearest neighbours in `ℤ²`. Points of `ℤ²` outside `Δ_N` are isolated. -/
def G (N : ℕ) : SimpleGraph (ℤ × ℤ) where
  Adj u v := u ∈ Tri N ∧ v ∈ Tri N ∧ |u.1 - v.1| + |u.2 - v.2| = 1
  symm := ⟨by
    intro u v h
    refine ⟨h.2.1, h.1, ?_⟩
    rw [abs_sub_comm v.1 u.1, abs_sub_comm v.2 u.2]
    exact h.2.2⟩
  loopless := ⟨by
    intro u h
    simp at h⟩

/-- `v` is a point of `Δ_N` that is neither the source `(0, 0)` nor on the sink `x + y = N - 1`. -/
def Interior (N : ℕ) (v : ℤ × ℤ) : Prop :=
  v ∈ Tri N ∧ v ≠ (0, 0) ∧ v.1 + v.2 ≠ (N : ℤ) - 1

theorem main :
    ∀ (N : ℕ), 2 ≤ N → ∀ (p : ℤ × ℤ → ℤ × ℤ → ℝ),
      (∀ i j, (G N).Adj i j → 0 < p i j) →
      (∀ i ∈ Tri N, ∑ᶠ j ∈ (G N).neighborSet i, p i j = 1) →
      ∀ f : ℤ × ℤ → ℝ,
        f (0, 0) = 1 →
        (∀ v ∈ Tri N, v.1 + v.2 = (N : ℤ) - 1 → f v = 0) →
        (∀ i, Interior N i → f i = ∑ᶠ j ∈ (G N).neighborSet i, p i j * f j) →
        ∀ i j, Interior N i → Interior N j → (G N).Adj i j →
          (G N).dist i (0, 0) < (G N).dist j (0, 0) → f j < f i := by
  sorry

end OMA.S_mo_49139
