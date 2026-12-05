import Mathlib

/-!
# OEIS A321729: partitions whose Young diagram splits into vertical sections of the part sizes

Source: https://oeis.org/A321729
Credit: Sudharsan Rajendiran

A321729(n) (offset 0) is the number of integer partitions of `n` whose Young diagram can be
partitioned into vertical sections of the same sizes as the parts of the original partition, where a
vertical section is a set of cells with at most one cell in each row. Gus Wiseman conjectured
(Nov 2018) that a(n) is the number of half-loop-graphical partitions of `n`: partitions that are the
multiset of vertex degrees of some graph with half-loops (edges with one vertex, contributing 1 to
the degree; at most one edge on each vertex set). We state: for every `n`, the two counts agree.

Conventions: a partition with `k` parts is listed as `y : Fin k → ℕ` (any order). Row `i` of the
Young diagram has `y i` cells and the vertical sections are indexed by the parts, section `j` having
`y j` cells; since cells of one row are interchangeable, such a partition of the diagram is the same
as a 0-1 matrix `M` (rows = diagram rows, columns = sections) with row sums `y i` and column sums
`y j`. A graph with half-loops on the vertex set `Fin k` is a symmetric 0-1 matrix `M` (`M i i` is
the half-loop at `i`, `M i j = M j i` the edge between `i ≠ j`), and the degree of `i` is the row sum.
-/

namespace OMA.S_oeis_a321729

/-- `y` lists the parts of the partition `p` (in some order). -/
def Lists {n : ℕ} (p : Nat.Partition n) (k : ℕ) (y : Fin k → ℕ) : Prop :=
  Multiset.map y Finset.univ.val = p.parts

/-- The Young diagram of `p` can be partitioned into vertical sections of the sizes of the parts. -/
def VertSplit {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ (k : ℕ) (y : Fin k → ℕ), Lists p k y ∧ ∃ M : Fin k → Fin k → Bool,
    (∀ i, (Finset.univ.filter (fun j => M i j = true)).card = y i) ∧
    (∀ j, (Finset.univ.filter (fun i => M i j = true)).card = y j)

/-- `p` is half-loop-graphical: its parts are the vertex degrees of a graph with half-loops. -/
def HalfLoopGraphical {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ (k : ℕ) (y : Fin k → ℕ), Lists p k y ∧ ∃ M : Fin k → Fin k → Bool,
    (∀ i j, M i j = M j i) ∧
    (∀ i, (Finset.univ.filter (fun j => M i j = true)).card = y i)

/-- A321729(n): the number of partitions of `n` with the vertical-section property. -/
noncomputable def a (n : ℕ) : ℕ :=
  open Classical in (Finset.univ.filter (fun p : Nat.Partition n => VertSplit p)).card

/-- The number of half-loop-graphical partitions of `n`. -/
noncomputable def h (n : ℕ) : ℕ :=
  open Classical in (Finset.univ.filter (fun p : Nat.Partition n => HalfLoopGraphical p)).card

theorem main : ∀ n : ℕ, a n = h n := by
  sorry

end OMA.S_oeis_a321729
