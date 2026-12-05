import Mathlib

/-!
# OEIS A391791: optimal first coin in the two-basket game

Source: https://oeis.org/A391791

Credit: @max-otc

Claim: for n > 9, placing coin floor((n+3)/2) in the first basket on the first turn is an optimal move.
Game: coins 1..n; each of n turns a basket is chosen uniformly at random and the player puts one unused coin in it; at the end the player takes the basket with the larger sum.
Conventions: the value is scaled by 2^(number of remaining turns) so it is a natural number. By symmetry the first basket is the one chosen at turn 1. Optimal means the value of that first move equals the maximum over all first coins (not necessarily uniquely).
-/

namespace OMA.S_oeis_a391791

/-- `U k S x y`: expected final win times 2^k, with k turns left, unused coins S, basket sums x and y,
the player optimally choosing a coin after the random basket is revealed. -/
def U : ℕ → Finset ℕ → ℕ → ℕ → ℕ
  | 0, _, x, y => max x y
  | k + 1, S, x, y =>
      S.sup (fun c => U k (S.erase c) (x + c) y) + S.sup (fun c => U k (S.erase c) x (y + c))

theorem main : ∀ n : ℕ, 9 < n → ∀ c ∈ Finset.Icc 1 n,
    U (n - 1) ((Finset.Icc 1 n).erase c) c 0 ≤
      U (n - 1) ((Finset.Icc 1 n).erase ((n + 3) / 2)) ((n + 3) / 2) 0 := by
  sorry

end OMA.S_oeis_a391791
