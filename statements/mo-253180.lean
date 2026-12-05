import Mathlib

/-!
# Smallest group with a large independent set

Source: https://mathoverflow.net/questions/253180
Credit: @petepp2

Call `S = {s₁, …, s_k}` in a group independent if there are no `i` and `t ∈ {1, …, k}` with
`s_i^t = b₁ b₂ ⋯ b_t`, where `b₁, …, b_t ∈ S` are not all equal to `s_i`. There is a finite
group of order `O(k⁵)` containing such a set of size `k`. Can the bound be improved to `O(k)` or
`O(k²)`?

We state the positive answer for the bound `O(k²)`: for every `k ≥ 1` there is a finite group of
order at most `C k²` containing an independent set of `k` distinct elements.
-/

namespace OMA.S_mo_253180

/-- The `k` distinct elements `s 0, …, s (k-1)` form an independent set. -/
def Indep {G : Type} [Group G] {k : ℕ} (s : Fin k → G) : Prop :=
  Function.Injective s ∧ ∀ (i : Fin k) (t : ℕ), 1 ≤ t → t ≤ k → ∀ b : Fin t → Fin k,
    (∃ j, b j ≠ i) → s i ^ t ≠ (List.ofFn fun j => s (b j)).prod

/-- MathOverflow 253180: independent sets of size `k` exist in groups of order `O(k²)`. -/
theorem main : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ (G : Type) (_ : Group G) (_ : Fintype G)
    (s : Fin k → G), Indep s ∧ (Fintype.card G : ℝ) ≤ C * (k : ℝ) ^ 2 := by
  sorry

end OMA.S_mo_253180
