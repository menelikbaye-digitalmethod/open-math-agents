import Mathlib

/-!
# Large isosceles-free subsets of the grid

Source: https://mathoverflow.net/questions/325127
Credit: @petepp2

Call `S ⊆ [N]²` isosceles-free if there are no three distinct points `p, q, r ∈ S` with
`|p - q| = |p - r|` (degenerate collinear triples included). Distances from a fixed point are
distinct sums of two squares, which gives the upper bound `O(N² / √(log N))`. Is it true that for
every `ε > 0` and all large `N` there is an isosceles-free `S ⊆ [N]²` with `|S| ≥ N^{2 - ε}`?

Distances are compared through squared distances, which are integers. We state the positive form.
-/

namespace OMA.S_mo_325127

/-- Squared Euclidean distance between lattice points. -/
def d2 (p q : ℤ × ℤ) : ℤ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- `S` contains no isosceles triple. -/
def IsoscelesFree (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → d2 p q ≠ d2 p r

/-- MathOverflow 325127: isosceles-free subsets of `[N]²` of size `N^{2-ε}` exist for large `N`. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N) ∧ IsoscelesFree S ∧
    (N : ℝ) ^ (2 - ε) ≤ S.card := by
  sorry

end OMA.S_mo_325127
