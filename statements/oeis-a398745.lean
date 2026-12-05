import Mathlib

/-!
# OEIS A398745: least prime on which the map K_n collapses GF(p) into {-1, 0, 1}

Source: https://oeis.org/A398745
Credit: Sudharsan Rajendiran

A398745(n) is the least prime p >= 5 with p > n + 1 for which the iteration of
K_n(u) = (u^3 - (n^2 + n + 1) u) / (n (n + 1)) on GF(p) collapses every element into {-1, 0, 1},
or 0 if no such prime exists. The entry conjectures that a(n) = 0 for all n in A001652 with
n > 3, i.e. for all n > 3 such that n^2 + (n + 1)^2 is a perfect square. We state exactly this.

Conventions: the offset is 1. GF(p) is `ZMod p`, and the division by n (n + 1) is multiplication by
its inverse (nonzero since p > n + 1). Collapsing means every x in `ZMod p` reaches -1, 0 or 1
after finitely many iterations of K_n. Membership of n in A001652 is `IsSquare (n^2 + (n+1)^2)`.
-/

namespace OMA.S_oeis_a398745

/-- The map K_n(u) = (u^3 - (n^2 + n + 1) u) / (n (n + 1)) on `ZMod p`. -/
def K (n p : ℕ) (u : ZMod p) : ZMod p :=
  (u ^ 3 - ((n ^ 2 + n + 1 : ℕ) : ZMod p) * u) * ((n * (n + 1) : ℕ) : ZMod p)⁻¹

/-- The prime p qualifies for n: p >= 5, p > n + 1, and iterating K_n sends every element of
GF(p) into {-1, 0, 1}. -/
def Good (n p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ n + 1 < p ∧
    ∀ x : ZMod p, ∃ j : ℕ, (K n p)^[j] x = -1 ∨ (K n p)^[j] x = 0 ∨ (K n p)^[j] x = 1

/-- A398745(n): the least qualifying prime, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ p, Good n p then Nat.find h else 0

theorem main : ∀ n : ℕ, 3 < n → IsSquare (n ^ 2 + (n + 1) ^ 2) → a n = 0 := by
  sorry

end OMA.S_oeis_a398745
