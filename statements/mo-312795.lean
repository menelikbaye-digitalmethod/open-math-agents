import Mathlib

/-!
# Two congruences for central binomial sums

Source: https://mathoverflow.net/questions/312795
Author: NJUER10-19

Both sums are computed in ZMod p. The exceptional index is removed
from the first sum. The rational Bernoulli-polynomial value in the
second congruence is reduced using its numerator and denominator.
-/

namespace OMA.S_mo_312795

open Finset

def reduceRat (p : ℕ) [Fact p.Prime] (q : ℚ) : ZMod p :=
  (q.num : ZMod p) / (q.den : ZMod p)

theorem main :
    (∀ (p : ℕ) [Fact p.Prime], p % 3 = 1 →
      (∑ k ∈ (range ((p - 1) / 2 + 1)).erase ((p - 1) / 3),
        ((2 * k).choose k : ZMod p) / ((3 * k + 1 : ℕ) : ZMod p)) = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime], 3 < p →
      (∑ k ∈ Icc 1 ((p - 1) / 2),
        (∑ j ∈ Icc 1 k, ((2 * j).choose j : ZMod p) / (j : ZMod p)) /
          ((k * (2 * k).choose k : ℕ) : ZMod p)) =
        reduceRat p (((Polynomial.bernoulli (p - 2)).eval (1 / 3)) / 3)) := by
  sorry

end OMA.S_mo_312795
