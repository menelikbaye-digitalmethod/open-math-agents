import Mathlib

/-!
# A191928: Zarankiewicz's formula and the crossing number of K_{m,n}

Source: https://oeis.org/A191928
Credit: @leyanpan

The sequence is the array `T(m,n) = floor(m/2)*floor((m-1)/2)*floor(n/2)*floor((n-1)/2)`,
`m, n ≥ 0`, read by antidiagonals. The only comment of the entry is the conjecture:
"T(m,n) is conjectured to be the crossing number of the complete bipartite graph K_{m,n}."
This is Zarankiewicz's conjecture. We state it for all `m, n : ℕ`, as the array does
(for `m = 0` or `n = 0` both sides are `0`; truncated subtraction in `(m - 1) / 2` only
matters at `m = 0`, where the factor `m / 2` is `0`).

Conventions. The crossing number is the least number of crossings of a drawing in the plane.
As in the merged statement of the same conjecture for A298368 (statements/oeis-a298368.lean),
drawings are piecewise linear: distinct points for the `m + n` vertices, a polygonal arc for
every edge joining its two ends and avoiding all vertices in its interior, and any two
distinct edges meeting in finitely many interior points. The number of crossings is the
number of pairs (unordered pair of distinct edges, common interior point). Polygonal drawings
attain the crossing number, and touching points, crossings of adjacent edges and multiple
crossings only add to the count, so the minimum is the usual crossing number.
-/

namespace OMA.S_oeis_a191928

/-- The array `T(m,n)` of A191928. -/
def T (m n : ℕ) : ℕ :=
  (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)

/-- The point set of a polygonal path given by its list of corners. -/
def polyTrace : List (ℝ × ℝ) → Set (ℝ × ℝ)
  | [] => ∅
  | [_] => ∅
  | p :: q :: rest => segment ℝ p q ∪ polyTrace (q :: rest)

/-- The interior of a polygonal arc from `u` to `v`: its points other than the two ends. -/
def arcInterior (u v : ℝ × ℝ) (pts : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  polyTrace pts \ {u, v}

/-- A piecewise-linear drawing of the complete bipartite graph `K_{m,n}` in the plane. -/
structure Drawing (m n : ℕ) where
  /-- the points of the `m` vertices of the first side -/
  posL : Fin m → ℝ × ℝ
  /-- the points of the `n` vertices of the second side -/
  posR : Fin n → ℝ × ℝ
  posL_inj : Function.Injective posL
  posR_inj : Function.Injective posR
  disjoint_parts : ∀ i j, posL i ≠ posR j
  /-- the corners of the polygonal arc drawn for the edge `i j` -/
  edge : Fin m → Fin n → List (ℝ × ℝ)
  edge_head : ∀ i j, (edge i j).head? = some (posL i)
  edge_last : ∀ i j, (edge i j).getLast? = some (posR j)
  no_vertex_in_interior :
    ∀ i j, (∀ i', posL i' ∉ arcInterior (posL i) (posR j) (edge i j)) ∧
           (∀ j', posR j' ∉ arcInterior (posL i) (posR j) (edge i j))
  finite_crossings :
    ∀ e₁ e₂ : Fin m × Fin n, e₁ ≠ e₂ →
      (arcInterior (posL e₁.1) (posR e₁.2) (edge e₁.1 e₁.2) ∩
       arcInterior (posL e₂.1) (posR e₂.2) (edge e₂.1 e₂.2)).Finite

/-- The number of crossings of a drawing: every ordered pair of distinct edges is counted
with its number of common interior points, and the total is halved. -/
noncomputable def crossingCount {m n : ℕ} (D : Drawing m n) : ℕ :=
  (∑ e₁ : Fin m × Fin n, ∑ e₂ : Fin m × Fin n,
    if e₁ = e₂ then 0
    else (arcInterior (D.posL e₁.1) (D.posR e₁.2) (D.edge e₁.1 e₁.2) ∩
          arcInterior (D.posL e₂.1) (D.posR e₂.2) (D.edge e₂.1 e₂.2)).ncard) / 2

/-- Zarankiewicz's conjecture: the crossing number of `K_{m,n}` is `T(m,n)`. -/
theorem main :
    ∀ m n : ℕ, IsLeast {c : ℕ | ∃ D : Drawing m n, crossingCount D = c} (T m n) := by
  sorry

end OMA.S_oeis_a191928
