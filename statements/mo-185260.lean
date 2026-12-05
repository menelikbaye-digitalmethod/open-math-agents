import Mathlib

/-!
# Fibonacci sequences in a group staying in one conjugacy class

Source: https://mathoverflow.net/questions/185260

Question (MathOverflow 185260). A Fibonacci sequence in a group starts with arbitrary `x, y` and continues
with each element the product of the previous two: `x, y, xy, yxy, xyyxy, …`. For which groups `G` and
starting values `x, y` do all elements of the sequence stay in the same conjugacy class? The asker is
particularly interested in `G = Alt(n)` with `x, y` generating the whole group. A commenter found no such
pair for `n ≤ 7` and asked whether such elements exist at all for larger `n`.

`main` states that they do: for some `n ≥ 5` there are `x, y ∈ Alt(n)` generating `Alt(n)` such that every
term of the Fibonacci sequence starting with `x, y` is conjugate to `x` in `Alt(n)`.

Translation choices:
* `Alt(n)` is Mathlib's `alternatingGroup (Fin n)`, used as a group in its own right, so generation and
  conjugacy are taken inside `Alt(n)`.
* `fibSeq x y` is the sequence `s 0 = x`, `s 1 = y`, `s (k + 2) = s k * s (k + 1)`, which gives
  `x, y, xy, yxy, xyyxy, …` as in the question.
* `n ≥ 5` excludes the degenerate small groups (for `n ≤ 2` the group is trivial).
-/

namespace OMA.S_mo_185260

/-- The Fibonacci sequence `x, y, xy, yxy, xyyxy, …` in a group. -/
def fibSeq {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | 1 => y
  | k + 2 => fibSeq x y k * fibSeq x y (k + 1)

/-- Some `Alt(n)`, `n ≥ 5`, has generators `x, y` whose Fibonacci sequence stays in the conjugacy class
of `x`. -/
theorem main : ∃ (n : ℕ) (x y : alternatingGroup (Fin n)), 5 ≤ n ∧
    Subgroup.closure ({x, y} : Set (alternatingGroup (Fin n))) = ⊤ ∧
    ∀ k, IsConj (fibSeq x y k) x := by
  sorry

end OMA.S_mo_185260
