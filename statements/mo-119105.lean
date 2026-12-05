import Mathlib

/-!
# Generalizations of Cauchy-Davenport Theorem

Source: https://mathoverflow.net/questions/119105
Credit: @JeremyDevs

Question (MathOverflow 119105). Let `A_1, …, A_k` be subsets of `ℤ_p`, `p` prime. Cauchy-Davenport
gives `|∑ A_i| ≥ min(p, ∑ |A_i| - k + 1)`. In the case `∑ |A_i| - k + 1 ≥ p`, let `N_min` and
`N_max` be the minimum and the maximum number of ways an element `a` can be written as
`a = ∑ a_i` with `a_i ∈ A_i`. Can we bound the ratio `N_max / N_min`?

`main` formalizes the answer given on MathOverflow: no, the ratio is not bounded by any absolute
constant under the hypothesis `∑ |A_i| - k + 1 ≥ p` (example: `A_i = {0, 1}`, `k = p - 1`, where
`0` has one representation and `1` has `p - 1`). The asker's further vague conjecture, that the
ratio is bounded when `∑ |A_i| - k + 1` is much larger than `p`, is not addressed.

Conventions:
* `reps p k A a` is the number of tuples `(a_1, …, a_k)` with `a_i ∈ A_i` and `∑ a_i = a`.
* The sets are nonempty, and the hypothesis `∑ |A_i| - k + 1 ≥ p` is written without natural
  subtraction as `p + k ≤ ∑ |A_i| + 1`.
* "The ratio `N_max / N_min` is bounded by `C`" is written as `reps a ≤ C * reps b` for all
  `a, b ∈ ℤ_p` (under the hypothesis every element has a representation, by Cauchy-Davenport);
  a real bound can be replaced by its ceiling, so `C` ranges over `ℕ`.
-/

namespace OMA.S_mo_119105

/-- The number of ways to write `a` as `∑ a_i` with `a_i ∈ A i`. -/
def reps (p k : ℕ) (A : Fin k → Finset (ZMod p)) (a : ZMod p) : ℕ :=
  ((Fintype.piFinset A).filter (fun v => ∑ i, v i = a)).card

/-- There is no absolute constant bounding `N_max / N_min` when `∑ |A_i| - k + 1 ≥ p`. -/
theorem main : ¬ ∃ C : ℕ, ∀ p : ℕ, p.Prime → ∀ (k : ℕ) (A : Fin k → Finset (ZMod p)),
    (∀ i, (A i).Nonempty) → p + k ≤ (∑ i, (A i).card) + 1 →
    ∀ a b : ZMod p, reps p k A a ≤ C * reps p k A b := by
  sorry

end OMA.S_mo_119105
