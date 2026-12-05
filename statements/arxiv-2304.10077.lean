import Mathlib

/-!
# The number of polyiamonds is supermultiplicative

Source: https://arxiv.org/abs/2304.10077 (Vuong Bui), Theorem 1.

A polyiamond is an edge-connected finite set of cells of the triangular lattice, and two
polyiamonds are the same (fixed) polyiamond when one is a translate of the other. `T n` is the
number of polyiamonds with `n` cells (OEIS A001420: 2, 3, 6, 14, 36, ...). The number of
polyominoes is supermultiplicative by a concatenation argument, and the abstract records that it
was unknown whether the same holds for polyiamonds. Since `T 1 * T 1 = 4 > 3 = T 2`, the paper
answers this with: if `ℓ` and `m` are not both `1`, then `T (ℓ + m) ≥ T ℓ * T m`.

Model of the lattice. Cut the plane by the vertical lines `x = c` and by the two families of
lines of slope `±1/√3` through the lattice points. Each vertical strip (column `c`) is then a
stack of triangles pointing alternately left and right; cell `(c, k)` is the `k`-th triangle of
column `c`, and it points left (its vertical edge is on its right) exactly when `c + k` is odd.
Two cells share an edge when they are consecutive in a column, or when a left-pointing cell
`(c, k)` meets the right-pointing cell `(c + 1, k)` across a vertical edge. This is the
brick-wall drawing of the honeycomb graph dual to the triangular lattice. The translations of
the plane that map the lattice to itself (and so preserve the direction of every cell) act on
cells as the shifts `(c, k) ↦ (c + a, k + b)` with `a + b` even.
-/

namespace OMA.S_arxiv_2304_10077

/-- A cell of the triangular lattice: column `c` and position `k` in the column. -/
abbrev Cell := ℤ × ℤ

/-- Two cells share an edge: consecutive in a column, or a left-pointing cell `(c, k)`
(`c + k` odd) and the cell `(c + 1, k)` to its right. -/
def Adj (x y : Cell) : Prop :=
  (x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ x.2 = y.2 + 1)) ∨
    (x.2 = y.2 ∧ ((y.1 = x.1 + 1 ∧ Odd (x.1 + x.2)) ∨ (x.1 = y.1 + 1 ∧ Odd (y.1 + y.2))))

/-- A finite set of cells is edge-connected: any two of its cells are joined by a chain of
cells of the set, consecutive ones sharing an edge. -/
def IsEdgeConnected (S : Finset Cell) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Adj u v) x y

/-- Edge-connected sets of `n` cells (polyiamonds placed in the plane). -/
def Animal (n : ℕ) : Type := {S : Finset Cell // S.card = n ∧ IsEdgeConnected S}

/-- One placed polyiamond is a translate of another by a lattice translation. -/
def IsTranslate {n : ℕ} (A B : Animal n) : Prop :=
  ∃ t : Cell, Even (t.1 + t.2) ∧ B.1 = A.1.image (· + t)

/-- `T n`: the number of fixed polyiamonds with `n` cells, i.e. of edge-connected `n`-cell sets
up to translation. -/
noncomputable def T (n : ℕ) : ℕ := Nat.card (Quot (@IsTranslate n))

/-- Theorem 1 of the paper: if `ℓ, m ≥ 1` are not both `1`, then `T (ℓ + m) ≥ T ℓ * T m`. -/
theorem main : ∀ ℓ m : ℕ, 1 ≤ ℓ → 1 ≤ m → ¬ (ℓ = 1 ∧ m = 1) → T ℓ * T m ≤ T (ℓ + m) := by
  sorry

end OMA.S_arxiv_2304_10077
