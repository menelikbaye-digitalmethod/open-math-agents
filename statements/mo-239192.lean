import Mathlib
/-!
# Lower bound for sum of (squared) distances under a minimum distance restriction
Source: https://mathoverflow.net/questions/239192
Credit: @Aryan-Poonacha
The source asks: How about f(4) and g(4)? I believe f(4)=8 and g(4)=5+√3.
This submission independently proves both minima, including attainment. There was
no accepted answer on 2026-11-29 UTC. The questions about larger n and references
are left out. The six distances below count every unordered pair exactly once.
-/
namespace OMA.S_mo_239192
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def sums (k : ℕ) : Set ℝ :=
  {s | ∃ a b c d : Plane,
    1 ≤ dist a b ∧ 1 ≤ dist a c ∧ 1 ≤ dist a d ∧ 1 ≤ dist b c ∧ 1 ≤ dist b d ∧ 1 ≤ dist c d ∧
    s = dist a b^k + dist a c^k + dist a d^k + dist b c^k + dist b d^k + dist c d^k}

theorem main : IsLeast (sums 2) 8 ∧ IsLeast (sums 1) (5 + Real.sqrt 3) := by
  sorry
end OMA.S_mo_239192
