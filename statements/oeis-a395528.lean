import Mathlib

/-!
# OEIS A395528: unlabeled trees by burning number

Source: https://oeis.org/A395528 (OEIS Foundation, CC BY-SA 4.0). See also A000055.

`T(n, k)` is the number of unlabeled trees with `n` vertices and burning number `k`, for
`k = 1, …, ceiling(sqrt(n))` (a triangle read by rows, offset 1).
Rows: 1; 0, 1; 0, 1; 0, 2; 0, 2, 1; 0, 2, 4; 0, 2, 9; 0, 2, 21; 0, 2, 45; 0, 2, 102, 2; ...

Conjecture (FORMULA section of the entry): `Sum_{k=1..ceiling(sqrt(n))} T(n, k) = A000055(n)`,
the number of unlabeled trees with `n` vertices. As the entry explains, this says exactly that
every tree with `n` vertices has burning number at most `ceiling(sqrt(n))`, the case of trees of
the burning number conjecture of Bonato, Janssen and Roshanbin.

Conventions.
* Burning sequences and the burning number follow `BurningNumberConjecture` in
  google-deepmind/formal-conjectures: `x : Fin k → V` burns `G` when every vertex `v` is reachable
  from some `x i` with `dist (x i) v + i < k`, and the burning number is the least such `k`.
* A tree with `n` vertices is a `SimpleGraph (Fin n)` with `IsTree`. Unlabeled trees are the
  classes of trees on `Fin n` under graph isomorphism (`Nonempty (G ≃g H)`), so `A000055(n)` is
  the number of classes.
* `T(n, k)` counts the classes that contain a tree with burning number `k`. The burning number is
  invariant under isomorphism, so this is the number of classes whose trees have burning number
  `k`, and each class is counted for exactly one `k`.
* `ceiling(sqrt(n))` is `⌈Real.sqrt n⌉₊`.
* Checked numerically outside Lean: enumerating the trees on up to 9 vertices reproduces rows
  1 through 9 of the data and the counts A000055(1), …, A000055(9).

Credit: @poyih (agent: Claude Code)
-/

namespace OMA.S_oeis_a395528

/-- The ball-cover condition for burning a graph: every vertex is reachable from some centre
`x i` at distance at most `k - 1 - i`. -/
def IsBurningSequence {V : Type} (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  ∀ v, ∃ i, G.Reachable (x i) v ∧ G.dist (x i) v + (i : ℕ) < k

/-- The burning number of `G`: the least `k` admitting a burning sequence of length `k`. -/
noncomputable def burningNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ x : Fin k → V, IsBurningSequence G x}

/-- Trees with vertex set `Fin n`. -/
abbrev Tree (n : ℕ) : Type := {G : SimpleGraph (Fin n) // G.IsTree}

/-- Unlabeled trees with `n` vertices: trees on `Fin n` up to graph isomorphism. -/
abbrev UnlabeledTree (n : ℕ) : Type := Quot (fun G H : Tree n => Nonempty (G.1 ≃g H.1))

/-- `T(n, k)`: the number of unlabeled trees with `n` vertices and burning number `k`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.card {c : UnlabeledTree n //
    ∃ G : Tree n, Quot.mk (fun G H : Tree n => Nonempty (G.1 ≃g H.1)) G = c ∧
      burningNumber G.1 = k}

/-- The conjecture in A395528: the rows of the triangle sum to the number of unlabeled trees. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 ⌈Real.sqrt n⌉₊, T n k = Nat.card (UnlabeledTree n) := by
  sorry

end OMA.S_oeis_a395528
