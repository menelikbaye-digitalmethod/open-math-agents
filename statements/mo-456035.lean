import Mathlib

/-!
# For which set A, Alice has a winning strategy?

Source: https://mathoverflow.net/questions/456035
Credit: @lightsmite

Veronica Phan (MathOverflow, 2023-10-07): Alice and Bob take an integer `n > 1` and partition
`{1, 2, …, n}` into two non-empty subsets `A, B`; Alice takes `A`, Bob takes `B`. They write `0` on
a paper and Alice plays first. Each turn, with `x` the number on the paper, the player either
erases `x` and writes `0`, or chooses a number `y > x` from their own set, removes it from their
set, and writes `y` in place of `x`. The game ends when a player's set becomes empty, and that
player wins. The question asks for which `A` Alice has a winning strategy and how many such sets
there are; the counts for `n = 2, …, 17` are `2, 5, 9, 20, 41, 78, 162, 314, 630, 1254, 2476, …`.
The update in the question records the conjecture that the number of winning sets is
`(1 + 1/√n + O(1/n)) · 2^(n-1)`. That conjecture is stated here.

Formalization notes.
* `AliceWins A B x t` means: in the position where Alice holds `A`, Bob holds `B`, `x` is on the
  paper and it is Alice's turn (`t = true`) or Bob's turn (`t = false`), Alice can force the game
  to end with her own set becoming empty. It is the inductive (least fixed point) winning region
  of this finite reachability game, which is the set of positions from which Alice has a winning
  strategy. Plays that go on forever (for example both players always rewriting `0`) are not
  wins for Alice.
* Rewriting `0` is always allowed, also when `0` is already on the paper (as in the formal
  definition given in the question's edit). Playing `y` requires `x < y`.
* `W n` counts the sets `A ⊆ {1, …, n}` with `A` and its complement `B` both non-empty such that
  Alice wins from the start position (`A`, `B`, `0`, Alice to move).
* The `O(1/n)` is as `n → ∞`: `W n / 2^(n-1) - (1 + 1/√n) = O(1/n)`.
* Check of the reading (Python, same least-fixed-point semantics, not part of the file): it gives
  `W n = 2, 5, 9, 20, 41, 78, 162, 314, 630, 1254, 2476` for `n = 2, …, 12`, matching the data in
  the question, and for `n = 6`, `A = {1, 4, 5}` Alice wins by playing `4` or `5` but not `1`, as
  stated there.
-/

namespace OMA.S_mo_456035

/-- `AliceWins A B x t`: Alice holds `A`, Bob holds `B`, `x` is on the paper, `t = true` iff it
is Alice's turn; Alice can force a win from this position. -/
inductive AliceWins : Finset ℕ → Finset ℕ → ℕ → Bool → Prop
  /-- Alice plays her last number `y > x` and wins. -/
  | finish {A B : Finset ℕ} {x y : ℕ} :
      y ∈ A → x < y → A.erase y = ∅ → AliceWins A B x true
  /-- Alice plays a number `y > x` from her set. -/
  | play {A B : Finset ℕ} {x y : ℕ} :
      y ∈ A → x < y → AliceWins (A.erase y) B y false → AliceWins A B x true
  /-- Alice erases `x` and writes `0`. -/
  | reset {A B : Finset ℕ} {x : ℕ} :
      AliceWins A B 0 false → AliceWins A B x true
  /-- Every move of Bob leads to a winning position for Alice: no move empties Bob's set, every
  play of a number `y > x` leads to a win for Alice, and so does writing `0`. -/
  | bob {A B : Finset ℕ} {x : ℕ} :
      (∀ y ∈ B, x < y → B.erase y ≠ ∅) →
      (∀ y ∈ B, x < y → AliceWins A (B.erase y) y true) →
      AliceWins A B 0 true → AliceWins A B x false

/-- The number of sets `A ⊆ {1, …, n}`, with `A` and `B = {1, …, n} \ A` non-empty, for which
Alice has a winning strategy. -/
noncomputable def W (n : ℕ) : ℕ :=
  Set.ncard {A : Finset ℕ | A ⊆ Finset.Icc 1 n ∧ A.Nonempty ∧ (Finset.Icc 1 n \ A).Nonempty ∧
    AliceWins A (Finset.Icc 1 n \ A) 0 true}

theorem main :
    (fun n : ℕ => (W n : ℝ) / (2 : ℝ) ^ (n - 1) - (1 + 1 / Real.sqrt n)) =O[Filter.atTop]
      (fun n : ℕ => (1 : ℝ) / n) := by
  sorry

end OMA.S_mo_456035
