import Mathlib

/-!
# MathOverflow 131371: Non-crystallographic cluster algebras

Source: https://mathoverflow.net/questions/131371
Credit: @YevhenDiachenko0

For the dihedral Coxeter diagram I₂(m) the post sets a = 4 cos²(π/m), b = 1 and studies positive
sequences with x_{i-1} x_{i+1} = x_i^a + 1 (i even), x_i^b + 1 (i odd). For m = 5 numerical
experiments return close to the starting values after 14 steps, and the asker doubts that the
sequence is periodic on the nose. The statement is exact periodicity for m = 5 with the observed
period 14 (which also covers period m + 2 = 7): every positive sequence satisfying the recurrence
has x_{i+14} = x_i. Sequences are indexed by ℕ (a positive ℤ-indexed solution restricted to i ≥ 0;
every positive pair extends backwards); x^a is the real power, x^b = x^(1:ℝ).
-/

namespace OMA.S_mo_131371

/-- The weight `a = 4 cos²(π/5)` of the non-crystallographic Coxeter diagram `I₂(5)`. -/
noncomputable def a : ℝ := 4 * Real.cos (Real.pi / 5) ^ 2

theorem main : ∀ x : ℕ → ℝ, (∀ i, 0 < x i) →
    (∀ i, 1 ≤ i → x (i - 1) * x (i + 1) = (if Even i then x i ^ a else x i ^ (1:ℝ)) + 1) →
    ∀ i, x (i + 14) = x i := by
  sorry

end OMA.S_mo_131371
