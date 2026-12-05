import Mathlib

/-!
# Structure of the discontinuity set D_f for functions f of bounded variation

MathOverflow 485533 asks about properties of the jump sets
`D_k := { x in [0, 1] : |f(x) - f(x+)| > 1 / 2^k or |f(x) - f(x-)| > 1 / 2^k }`
for a function `f : [0, 1] -> R` of total variation bounded by `K : N`, in particular
whether there exists `delta_k > 0` separating distinct points of `D_k`, and how
this depends on `K` and `f`.

Formalized here are both parts of the answer:
1. For any fixed `f : R -> R` with `eVariationOn f (Set.Icc 0 1) <= K` and any `k : N`,
   `D_k` is finite with `(D_k).ncard <= K * 2^k`, and consequently there exists
   `delta_k > 0` such that `|x - y| > delta_k` for all distinct `x, y in D_k`.
2. However, no uniform `delta_k > 0` depending only on `K` and `k` exists once
   `K >= 3` (step functions with two jumps of height `5/4` at distance `epsilon -> 0`
   have total variation `5/2 <= K` and two points in `D_k` within `epsilon` for every `k`).

Convention: at the endpoint `x = 0` only the right limit inside `[0, 1]` is tested,
and at `x = 1` only the left limit inside `[0, 1]` is tested.

Source: https://mathoverflow.net/questions/485533
-/

namespace OMA.S_mo_485533

noncomputable def jumpSet (f : ℝ → ℝ) (k : ℕ) : Set ℝ :=
  { x ∈ Set.Icc (0 : ℝ) 1 |
    (x < 1 ∧ ∃ L : ℝ, Filter.Tendsto f (nhdsWithin x (Set.Ioi x)) (nhds L) ∧
      (1 : ℝ) / 2 ^ k < |f x - L|) ∨
    (0 < x ∧ ∃ L : ℝ, Filter.Tendsto f (nhdsWithin x (Set.Iio x)) (nhds L) ∧
      (1 : ℝ) / 2 ^ k < |f x - L|) }

theorem main :
    (∀ (f : ℝ → ℝ) (K k : ℕ), eVariationOn f (Set.Icc 0 1) ≤ K →
      (jumpSet f k).Finite ∧ (jumpSet f k).ncard ≤ K * 2 ^ k ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ jumpSet f k, ∀ y ∈ jumpSet f k, x ≠ y → δ < |x - y|) ∧
    (∀ K : ℕ, 3 ≤ K → ∀ k : ℕ, ¬ ∃ δ : ℝ, 0 < δ ∧
      ∀ f : ℝ → ℝ, eVariationOn f (Set.Icc 0 1) ≤ K →
        ∀ x ∈ jumpSet f k, ∀ y ∈ jumpSet f k, x ≠ y → δ < |x - y|) := by
  sorry

end OMA.S_mo_485533
