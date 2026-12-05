import Mathlib

/-!
# Explicit claims about the 48 vertices of the centrally symmetric 6-polytope P_{6,48}

Source: https://arxiv.org/abs/2603.07808 (Dan Guyer, Stefan Steinerberger, Yirong Yang,
An Efficient Triangulation of ℝP⁵, Section 2.2: the theorem listing P_1, …, P_48 and the paragraphs
A Simplicial Centrally Symmetric Polytope, Facets and Symmetries, 1-skeleton that follow it)

> For α=3/7, β=4/7 and γ=5/7, the convex hull of the points P_1 = (0, γ, α, β, 0, 0), …,
> P_48 = (0, −α, γ, β, 0, 0) is a centrally symmetric simplicial 6-polytope […]
>
> Because all of these vectors lie on the Euclidean 5-sphere (of radius √(50/49)), we can conclude
> that each one of these points is a vertex of the polytope. Additionally, the points are listed in a
> way that P_i and P_{i+24} are antipodal for all i ≤ 24 […]
>
> Consider two automorphisms b = […], c = […]. Each matrix takes e_i to the i-th column of that matrix.
>
> Observe that no two vertices of P_{6,48} have disjoint supports. Moreover, because of our choice of
> α, β, γ, we can ensure that no two of these vectors have an inner product of zero. With SageMath, we
> can verify that there is an edge between vertices p and q if and only if ⟨p,q⟩>0. Consequently, the
> graph is 23-regular on 48 vertices and it satisfies Condition [disjoint stars] — the condition that every vertex
> and its antipode have disjoint sets of neighbors.
>
> We note that one may consider the graph G_t=(V,E_t) with V corresponding to the 48 vertices of
> P_{6,48} and the edge set E_t = {{i,j}: i ≠ j and ⟨p_i, p_j⟩ > t} for some parameter t ∈ ℝ. The
> choice t=19/49 leads to a 10-regular graph with 240 edges and chromatic number 4, t= 17/49 leads to
> an 11-regular graph with 264 edges and chromatic number 6, t= 15/49 leads to a 15-regular graph with
> 360 edges with chromatic number 7 and, finally, t=11/49 leads to a 23-regular graph with 552 edges
> and chromatic number 12.

What is stated: the explicit, finitely checkable claims of these paragraphs about the 48 listed
points: (1) every point has squared norm 50/49; (2) P_{i+24} = −P_i (indices mod 48); (3) no two
points have disjoint supports; (4) no two distinct points have inner product 0; (5) the graph
G_0 (edge iff ⟨p,q⟩ > 0) is 23-regular and every vertex and its antipode have no common neighbour in
it; (6) the graphs G_t for t = 19/49, 17/49, 15/49, 11/49 are 10-, 11-, 15-, 23-regular with 240, 264,
360, 552 edges; (7) the matrices b and c map the point set to itself. Not stated here: that the
convex hull is a simplicial polytope whose antipodal boundary quotient triangulates ℝP⁵, that G_0 is
the 1-skeleton of the polytope, the f-vector, the order 192 of the automorphism group, and the
chromatic numbers of the G_t.

Conventions: `P i : Fin 6 → ℚ` is the paper's P_{i+1} (so `P 0` is P_1 and `P 47` is P_48), with
coordinate `k : Fin 6` being the paper's coordinate k+1; the coordinates are rational, which is
exact here since α, β, γ ∈ ℚ. The inner product is `dotProduct` (`⬝ᵥ`), so the squared norm of
P_i is `P i ⬝ᵥ P i`. `i + 24` is addition in `Fin 48`, i.e. mod 48, so P_i and P_{i+24} are
antipodal for all i (this is the same as the paper's statement for i ≤ 24). `G t` is the simple
graph on `Fin 48` with i adjacent to j iff i ≠ j and ⟨P i, P j⟩ > t; regularity is
`SimpleGraph.IsRegularOfDegree` and the number of edges is `(G t).edgeFinset.card`. The matrices
`b`, `c` are the ones displayed in the paper (rows as displayed), acting on column vectors by
`Matrix.mulVec`, so that each takes e_i to its i-th column.
-/

namespace OMA.S_arxiv_2603_07808

/-- α = 3/7. -/
def α : ℚ := 3 / 7

/-- β = 4/7. -/
def β : ℚ := 4 / 7

/-- γ = 5/7. -/
def γ : ℚ := 5 / 7

/-- The 48 points: `P i` is the paper's P_{i+1}. -/
def P : Fin 48 → Fin 6 → ℚ := ![
  ![0, γ, α, β, 0, 0],
  ![α, 0, 0, -γ, -β, 0],
  ![β, γ, -α, 0, 0, 0],
  ![-β, γ, -α, 0, 0, 0],
  ![-γ, 0, 0, -α, -β, 0],
  ![0, 0, β, 0, α, -γ],
  ![0, 0, β, 0, -γ, -α],
  ![-γ, 0, 0, -α, β, 0],
  ![0, β, 0, 0, -α, -γ],
  ![0, -γ, -α, β, 0, 0],
  ![0, -β, 0, 0, γ, -α],
  ![0, -β, 0, 0, -γ, α],
  ![-γ, 0, 0, α, 0, β],
  ![-γ, 0, 0, α, 0, -β],
  ![0, 0, β, 0, -α, γ],
  ![α, 0, 0, γ, 0, β],
  ![0, α, -γ, β, 0, 0],
  ![α, 0, 0, -γ, β, 0],
  ![β, -α, -γ, 0, 0, 0],
  ![0, β, 0, 0, α, γ],
  ![0, 0, β, 0, γ, α],
  ![β, α, γ, 0, 0, 0],
  ![α, 0, 0, γ, 0, -β],
  ![0, α, -γ, -β, 0, 0],
  ![0, -γ, -α, -β, 0, 0],
  ![-α, 0, 0, γ, β, 0],
  ![-β, -γ, α, 0, 0, 0],
  ![β, -γ, α, 0, 0, 0],
  ![γ, 0, 0, α, β, 0],
  ![0, 0, -β, 0, -α, γ],
  ![0, 0, -β, 0, γ, α],
  ![γ, 0, 0, α, -β, 0],
  ![0, -β, 0, 0, α, γ],
  ![0, γ, α, -β, 0, 0],
  ![0, β, 0, 0, -γ, α],
  ![0, β, 0, 0, γ, -α],
  ![γ, 0, 0, -α, 0, -β],
  ![γ, 0, 0, -α, 0, β],
  ![0, 0, -β, 0, α, -γ],
  ![-α, 0, 0, -γ, 0, -β],
  ![0, -α, γ, -β, 0, 0],
  ![-α, 0, 0, γ, -β, 0],
  ![-β, α, γ, 0, 0, 0],
  ![0, -β, 0, 0, -α, -γ],
  ![0, 0, -β, 0, -γ, -α],
  ![-β, -α, -γ, 0, 0, 0],
  ![-α, 0, 0, -γ, 0, β],
  ![0, -α, γ, β, 0, 0]]

/-- The automorphism b of the paper (rows as displayed). -/
def b : Matrix (Fin 6) (Fin 6) ℚ :=
  !![-1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 1, 0]

/-- The automorphism c of the paper (rows as displayed). -/
def c : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1;
     0, -1, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0;
     -1, 0, 0, 0, 0, 0]

/-- The graph G_t: vertices `Fin 48`, edge {i, j} iff i ≠ j and ⟨P i, P j⟩ > t. -/
def G (t : ℚ) : SimpleGraph (Fin 48) where
  Adj i j := i ≠ j ∧ t < P i ⬝ᵥ P j
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [dotProduct_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance (t : ℚ) : DecidableRel (G t).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ t < P i ⬝ᵥ P j))

theorem main :
    (∀ i, P i ⬝ᵥ P i = 50 / 49) ∧
    (∀ i, P (i + 24) = -P i) ∧
    (∀ i j, ∃ k, P i k ≠ 0 ∧ P j k ≠ 0) ∧
    (∀ i j, i ≠ j → P i ⬝ᵥ P j ≠ 0) ∧
    ((G 0).IsRegularOfDegree 23 ∧ ∀ i j, ¬ ((G 0).Adj i j ∧ (G 0).Adj (i + 24) j)) ∧
    ((G (19 / 49)).IsRegularOfDegree 10 ∧ (G (19 / 49)).edgeFinset.card = 240) ∧
    ((G (17 / 49)).IsRegularOfDegree 11 ∧ (G (17 / 49)).edgeFinset.card = 264) ∧
    ((G (15 / 49)).IsRegularOfDegree 15 ∧ (G (15 / 49)).edgeFinset.card = 360) ∧
    ((G (11 / 49)).IsRegularOfDegree 23 ∧ (G (11 / 49)).edgeFinset.card = 552) ∧
    (∀ i, ∃ j, Matrix.mulVec b (P i) = P j) ∧
    (∀ i, ∃ j, Matrix.mulVec c (P i) = P j) := by
  sorry

end OMA.S_arxiv_2603_07808
