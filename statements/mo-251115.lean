import Mathlib

/-!
# Minimising |<w, x>| over nonnegative unit vectors

Source: https://mathoverflow.net/questions/251115
Credit: @t1c1

The question asks for a closed form of a minimiser of max_j |<w, x_j>| over unit vectors w, and
after an edit asks for the special case of a single vector x with w constrained to w >= 0:
a closed form for argmin over unit w >= 0 of |<w, x>|. This file states that special case:
(1) if x has a coordinate <= 0 and a coordinate >= 0, the minimum value is 0 (so the minimisers
are the feasible w orthogonal to x); (2) if all coordinates of x are positive, or all negative,
the minimisers are exactly the basis vectors e_i at the indices i where |x i| is smallest.

Conventions: vectors are `Fin n → ℝ`, the norm is Euclidean (sum of squares equal to 1), and
`Pi.single i 1` is the basis vector e_i. The two cases cover every x.
-/

namespace OMA.S_mo_251115

/-- `w` is a unit vector (Euclidean norm `1`) with nonnegative coordinates. -/
def Feasible {n : ℕ} (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i ^ 2 = 1

/-- The objective `|⟨w, x⟩|`. -/
def obj {n : ℕ} (x w : Fin n → ℝ) : ℝ :=
  |∑ i, w i * x i|

theorem main : ∀ {n : ℕ} (x : Fin n → ℝ),
    ((∃ i, x i ≤ 0) → (∃ j, 0 ≤ x j) → IsLeast (obj x '' {w | Feasible w}) 0) ∧
    ((∀ i, 0 < x i) ∨ (∀ i, x i < 0) → ∀ w, Feasible w →
      ((∀ v, Feasible v → obj x w ≤ obj x v) ↔
        ∃ i, w = Pi.single i 1 ∧ ∀ j, |x i| ≤ |x j|)) := by
  sorry

end OMA.S_mo_251115
