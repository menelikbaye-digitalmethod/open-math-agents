import Mathlib

namespace OMA.S_mo_485555

open scoped BigOperators

/-- The generator acts on functions, with rates indexed by source and then target. -/
def generator {ι : Type*} [Fintype ι] (rate : ι → ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, rate i j * (f j - f i)

/-- The mean first passage time to a target is zero at that target and satisfies
the backward equations at all other states. -/
def HittingTimes {ι : Type*} [Fintype ι] (rate : ι → ι → ℝ) (t : ι → ι → ℝ) : Prop :=
  ∀ target, t target target = 0 ∧ (∀ i, 0 ≤ t target i) ∧
    ∀ i ≠ target, generator rate (t target) i = -1

/-- Each of the two directed traffic rates times the mean round-trip time is at most one. -/
theorem main :
    ∀ (ι : Type*) [Fintype ι] (rate : ι → ι → ℝ) (π : ι → ℝ) (t : ι → ι → ℝ),
      (∀ i j, i ≠ j → 0 ≤ rate i j) →
      (∀ i j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < rate i j) i j) →
      (∀ i, 0 < π i) → (∑ i, π i) = 1 →
      (∀ f : ι → ℝ, (∑ i, π i * generator rate f i) = 0) →
      HittingTimes rate t →
      ∀ m n, m ≠ n →
        π m * rate m n * (t n m + t m n) ≤ 1 ∧
        π n * rate n m * (t n m + t m n) ≤ 1 := by
  sorry

end OMA.S_mo_485555
