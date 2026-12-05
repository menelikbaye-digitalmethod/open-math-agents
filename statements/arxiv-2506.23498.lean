import Mathlib

/-!
# Few large terms of a summable sequence

Source: https://arxiv.org/abs/2506.23498, Lemma (label `lem:warmup2`) (Dan Cristofaro-Gardiner,
Nicki Magill and Dusa McDuff, "Curvy points, the perimeter, and the complexity of convex toric
domains")

Let `b_j` be any sequence of positive numbers with `∑ b_j < ∞`, and for each integer `m > 0`
define `S_m := {j | b_j > 1/(2m)}`. Then, for any `ε > 0`, there are only finitely many integers
`m` such that `|S_m| ≥ m ε`.

Conventions: the sequence is indexed by `ℕ`, `∑ b_j < ∞` is `Summable b`, and `|S_m|` is
`Set.ncard` (each `S_m` is finite, since `b_j → 0`).

Credit: @yhay81

Not stated: the paper's results on ECH capacities and convex toric domains.
-/

namespace OMA.S_arxiv_2506_23498

theorem main : ∀ b : ℕ → ℝ, (∀ j, 0 < b j) → Summable b → ∀ ε : ℝ, 0 < ε →
    {m : ℕ | 0 < m ∧ (m : ℝ) * ε ≤ ({j | 1 / (2 * (m : ℝ)) < b j} : Set ℕ).ncard}.Finite := by
  sorry

end OMA.S_arxiv_2506_23498
