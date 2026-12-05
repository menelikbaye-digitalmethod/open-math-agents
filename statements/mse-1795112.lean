import Mathlib

/-!
# Countable tagged partitions for Riemann integration

Source: https://math.stackexchange.com/questions/1795112

Use the countable partition proposed in the question, an increasing sequence
of endpoints starting at l and converging to r, with a tag in each successive
interval. Allow repeated endpoints so that zero-width intervals may be omitted
or inserted. For bounded f the resulting series is absolutely convergent.
The limit test as the mesh tends to zero gives exactly the same integral
values as the usual finite tagged-partition test.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_mse_1795112

def contribution (f : ℝ → ℝ) (a t : ℕ → ℝ) (i : ℕ) : ℝ :=
  f (t i) * (a (i + 1) - a i)

def countablePartition (l r : ℝ) (a t : ℕ → ℝ) : Prop :=
  a 0 = l ∧ Monotone a ∧ Tendsto a atTop (𝓝 r) ∧
    ∀ i, t i ∈ Set.Icc (a i) (a (i + 1))

def finiteCriterion (f : ℝ → ℝ) (l r I : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (N : ℕ) (a t : ℕ → ℝ), a 0 = l → a N = r →
      (∀ i < N, t i ∈ Set.Icc (a i) (a (i + 1)) ∧ a (i + 1) - a i < δ) →
      |(∑ i ∈ Finset.range N, contribution f a t i) - I| ≤ ε

def countableCriterion (f : ℝ → ℝ) (l r I : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a t : ℕ → ℝ, countablePartition l r a t → (∀ i, a (i + 1) - a i < δ) →
      |(∑' i, contribution f a t i) - I| ≤ ε

theorem main :
    ∀ (f : ℝ → ℝ) (l r I B : ℝ), 0 ≤ B → (∀ x ∈ Set.Icc l r, |f x| ≤ B) →
      (∀ a t, countablePartition l r a t → Summable (fun i => |contribution f a t i|)) ∧
        (finiteCriterion f l r I ↔ countableCriterion f l r I) := by
  sorry

end OMA.S_mse_1795112
