import Mathlib

namespace OMA.S_arxiv_2611_12951

/-- A finite strict digraph (no loops, no multiple arcs) on vertex type `V`. -/
structure StrictDigraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v, ¬ adj v v

/-- Existence of a directed walk of exact length `m` from `u` to `v` in `D`. -/
def WalkLen {V : Type*} (D : StrictDigraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | m + 1, u, v => ∃ w, WalkLen D m u w ∧ D.adj w v

/-- A digraph is strongly connected if every ordered pair of vertices is joined by a directed walk. -/
def IsStrong {V : Type*} (D : StrictDigraph V) : Prop :=
  ∀ u v, ∃ m, WalkLen D m u v

/-- Out-degree of a vertex `v` in `D`. -/
noncomputable def outDeg {V : Type*} [Fintype V] (D : StrictDigraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => D.adj v w).card

/-- In-degree of a vertex `v` in `D`. -/
noncomputable def inDeg {V : Type*} [Fintype V] (D : StrictDigraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => D.adj w v).card

/-- A digraph is Eulerian if it is strong and every vertex has equal out-degree and in-degree. -/
def IsEulerian {V : Type*} [Fintype V] (D : StrictDigraph V) : Prop :=
  IsStrong D ∧ ∀ v, outDeg D v = inDeg D v

/-- Every vertex of `D` has out-degree and in-degree at least `δ`. -/
def HasMinDeg {V : Type*} [Fintype V] (D : StrictDigraph V) (δ : ℕ) : Prop :=
  ∀ v, δ ≤ outDeg D v ∧ δ ≤ inDeg D v

/-- A digraph is bipartite if its vertices admit a 2-coloring with no monochromatic arcs. -/
def IsBipartite {V : Type*} (D : StrictDigraph V) : Prop :=
  ∃ col : V → Bool, ∀ u v, D.adj u v → col u ≠ col v

/-- Directed distance from `u` to `v` in a strong digraph `D`. -/
noncomputable def dist {V : Type*} (D : StrictDigraph V) (h : IsStrong D) (u v : V) : ℕ := by
  classical
  exact Nat.find (h u v)

/-- Directed eccentricity `ecc(v) = max_x d(v, x)` of a vertex `v` in a finite strong digraph. -/
noncomputable def ecc {V : Type*} [Fintype V] (D : StrictDigraph V) (h : IsStrong D) (v : V) : ℕ :=
  Finset.univ.sup (dist D h v)

/-- Directed diameter `diam(D) = max_v ecc(v)` of a finite strong digraph. -/
noncomputable def diam {V : Type*} [Fintype V] (D : StrictDigraph V) (h : IsStrong D) : ℕ :=
  Finset.univ.sup (ecc D h)

/-- Average eccentricity `avec(D) = (1 / |V|) ∑_v ecc(v)` of a finite strong digraph. -/
noncomputable def avec {V : Type*} [Fintype V] (D : StrictDigraph V) (h : IsStrong D) : ℚ :=
  (∑ v : V, (ecc D h v : ℚ)) / (Fintype.card V : ℚ)

/-- Main theorems of F. J. Osaye (arXiv:2611.12951):
1. Theorem 1: Every Eulerian digraph of order `n ≥ 2` and minimum degree `δ` satisfies
   `avec(D) < 3n / (δ + 1)`.
2. Propositions 4.1–4.2 (Sharpness of Theorem 1): For all `δ ≥ 2` and `k ≥ 2`, there exists an
   Eulerian digraph of order `n = k(δ + 2)` and minimum degree `δ` with `diam = 3k - 1` and
   `avec = 3k - 2 = 3n / (δ + 2) - 2`.
3. Theorem 2: Every bipartite Eulerian digraph of order `n ≥ 2` and minimum degree `δ ≥ 1`
   satisfies `avec(D) < 2n / δ + 2`.
4. Propositions 5.1–5.2 (Sharpness of Theorem 2): For all `δ ≥ 2` and `k ≥ 2`, there exists a
   bipartite Eulerian digraph of order `n = k(2δ + 2)` and minimum degree `δ` with `diam = 4k - 1`
   and `avec = 4k - 5/2 = 2n / (δ + 1) - 5/2`. -/
theorem main :
    (∀ (V : Type) [Fintype V] (D : StrictDigraph V) (hE : IsEulerian D) (δ : ℕ),
      2 ≤ Fintype.card V → HasMinDeg D δ →
      avec D hE.1 < 3 * (Fintype.card V : ℚ) / ((δ : ℚ) + 1)) ∧
    (∀ (δ k : ℕ), 2 ≤ δ → 2 ≤ k →
      ∃ (V : Type) (_ : Fintype V) (D : StrictDigraph V) (hE : IsEulerian D),
        Fintype.card V = k * (δ + 2) ∧ HasMinDeg D δ ∧
        diam D hE.1 = 3 * k - 1 ∧
        avec D hE.1 = 3 * (k : ℚ) - 2 ∧
        avec D hE.1 = 3 * (Fintype.card V : ℚ) / ((δ : ℚ) + 2) - 2) ∧
    (∀ (V : Type) [Fintype V] (D : StrictDigraph V) (hE : IsEulerian D) (δ : ℕ),
      2 ≤ Fintype.card V → 1 ≤ δ → IsBipartite D → HasMinDeg D δ →
      avec D hE.1 < 2 * (Fintype.card V : ℚ) / (δ : ℚ) + 2) ∧
    (∀ (δ k : ℕ), 2 ≤ δ → 2 ≤ k →
      ∃ (V : Type) (_ : Fintype V) (D : StrictDigraph V) (hE : IsEulerian D),
        Fintype.card V = k * (2 * δ + 2) ∧ IsBipartite D ∧ HasMinDeg D δ ∧
        diam D hE.1 = 4 * k - 1 ∧
        avec D hE.1 = 4 * (k : ℚ) - 5 / 2 ∧
        avec D hE.1 = 2 * (Fintype.card V : ℚ) / ((δ : ℚ) + 1) - 5 / 2) := by
  sorry

end OMA.S_arxiv_2611_12951
