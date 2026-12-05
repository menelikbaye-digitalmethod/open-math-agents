import Mathlib

/-!
# Left endpoints for sums of reciprocal ceilings

Source: https://math.stackexchange.com/questions/4361332

For positive pile sizes p and a budget h at least the number of piles,
take the minimum over positive integer allocations q of at most h units.
Each allocation costs the maximum p(i)/q(i). This minimum is the first
positive x with sum_i ceil(p(i)/x) ≤ h. In particular it is the left
endpoint for height h if that height is attained. The max and min here
are over finite nonempty sets, and Fin (h+1) bounds each allocation.
-/

namespace OMA.S_mse_4361332

noncomputable def cost {n h : ℕ} (p : Fin (n+1) → ℝ)
    (q : Fin (n+1) → Fin (h+1)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => p i / ((q i).val : ℝ))

def costs {n : ℕ} (p : Fin (n+1) → ℝ) (h : ℕ) : Set ℝ :=
  {t | ∃ q : Fin (n+1) → Fin (h+1), (∀ i, 0 < (q i).val) ∧
    (∑ i, (q i).val) ≤ h ∧ cost p q = t}

theorem main : ∀ (n h : ℕ) (p : Fin (n+1) → ℝ),
    (∀ i, 0 < p i) → n+1 ≤ h →
    ∃ t : ℝ, IsLeast (costs p h) t ∧ 0 < t ∧
      ∀ x : ℝ, 0 < x → ((∑ i, ⌈p i / x⌉₊) ≤ h ↔ t ≤ x) := by
  sorry

end OMA.S_mse_4361332
