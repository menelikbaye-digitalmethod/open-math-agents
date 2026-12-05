import Mathlib

namespace OMA.S_mo_495886

/-- `A` is a basis of finite order: for some `k`, every sufficiently large natural number is a
sum of at most `k` elements of `A`. -/
def IsBasisFiniteOrder (A : Set ℕ) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in Filter.atTop, ∃ s : Multiset ℕ, (∀ x ∈ s, x ∈ A) ∧ s.card ≤ k ∧ s.sum = n

/-- Growth conditions that prevent a set from being a basis of finite order (MathOverflow
question 495886). The asker proposes: if `A = {1, a_1, a_2, ...}` with `a_i ≥ h(i)` for a
rapidly growing `h`, then `A` is not a basis of finite order. The statement asserts this for
every superpolynomially growing `h` (for each `k`, eventually `i^k ≤ h(i)`), the sufficient
condition given in the comments. -/
theorem main : ∀ (a h : ℕ → ℕ), (∀ i, h i ≤ a i) →
    (∀ k : ℕ, ∀ᶠ i in Filter.atTop, i ^ k ≤ h i) →
    ¬ IsBasisFiniteOrder (insert 1 (Set.range a)) := by
  sorry

end OMA.S_mo_495886
