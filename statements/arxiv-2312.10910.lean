import Mathlib

/-!
# A lower bound for the elements of greedy `B_h`-sets

arXiv 2312.10910 (Bounds for Greedy `B_h`-sets) calls a set `A` of nonnegative integers a
`B_h`-set if every solution of `a₁ + ⋯ + a_h = b₁ + ⋯ + b_h` with all `aᵢ, bᵢ ∈ A` has
`{a₁, …, a_h} = {b₁, …, b_h}` as multisets. Writing `γ_k(h)` for the `k`-th positive element
of the greedy `B_h`-set (which starts `0 = γ_0(h) < γ_1(h) < ⋯`), the paper conjectures
`γ_5(h) = h⁴/3 + O(h³)`, and proves for every `k ≥ 1` the lower bound
`γ_k(h) ≥ h^(k-1)/k! + O(h^(k-2))`.

This file states that lower bound in the following exact form, valid for every `B_h`-set
containing `0` and hence for the greedy one: if `0 = a 0 < a 1 < ⋯ < a k` all lie in a
`B_h`-set, with `h, k ≥ 1`, then `h^(k-1) ≤ k! · a k`.
-/

namespace OMA.S_arxiv_2312_10910

/-- `A ⊆ ℕ` is a `B_h`-set: two multisets of `h` elements of `A` with equal sums are equal. -/
def IsBhSet (h : ℕ) (A : Set ℕ) : Prop :=
  ∀ s t : Multiset ℕ, Multiset.card s = h → Multiset.card t = h →
    (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → s.sum = t.sum → s = t

/-- If `0 = a 0 < a 1 < ⋯ < a k` lie in a `B_h`-set (`h, k ≥ 1`), then
`a k ≥ h^(k-1) / k!` (arXiv 2312.10910, lower bound for `γ_k(h)`). -/
theorem main : ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → ∀ A : Set ℕ, IsBhSet h A →
    ∀ a : ℕ → ℕ, StrictMono a → a 0 = 0 → (∀ i ≤ k, a i ∈ A) →
    h ^ (k - 1) ≤ k.factorial * a k := by sorry

end OMA.S_arxiv_2312_10910
