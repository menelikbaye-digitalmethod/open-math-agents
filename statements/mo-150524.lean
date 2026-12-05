import Mathlib

/-!
# Probability that a random subset-sum instance has no solution

Source: https://mathoverflow.net/questions/150524

Choose distinct integers `a_1, ..., a_n` uniformly at random from the open interval
`(-2^n, 2^n)`, i.e. a uniformly random `n`-element subset of the `2^(n+1) - 1` integers in that
interval. Fix a target `b` with `|b| < 2^n`. The question asks whether the probability that no
nonempty subset of the `a_i` sums to `b` tends to `1/2`, to `0`, or to `1`.

The answer is that it tends to `1`, uniformly in `b`. We state: for every `ε > 0` there is `N`
such that for all `n ≥ N` and all `b` with `|b| < 2^n` the probability is greater than `1 - ε`.
-/

namespace OMA.S_mo_150524

/-- The integers in the open interval `(-2^n, 2^n)`. -/
noncomputable def box (n : ℕ) : Finset ℤ := Finset.Ioo (-(2 ^ n : ℤ)) (2 ^ n)

/-- The finite set `S` has a nonempty subset whose elements sum to `b`. -/
def HasSubsetSum (S : Finset ℤ) (b : ℤ) : Prop :=
  ∃ T ∈ S.powerset, T.Nonempty ∧ T.sum id = b

instance (S : Finset ℤ) (b : ℤ) : Decidable (HasSubsetSum S b) := by
  unfold HasSubsetSum; infer_instance

/-- The probability that a uniformly random `n`-element subset of `box n` has no nonempty subset
summing to `b`. -/
noncomputable def probNoSubsetSum (n : ℕ) (b : ℤ) : ℝ :=
  ((((box n).powersetCard n).filter (fun S => ¬ HasSubsetSum S b)).card : ℝ) /
    ((box n).powersetCard n).card

theorem main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ b : ℤ, |b| < 2 ^ n →
    1 - ε < probNoSubsetSum n b := by
  sorry

end OMA.S_mo_150524
