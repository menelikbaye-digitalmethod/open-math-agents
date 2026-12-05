import Mathlib

/-!
# OEIS A329075: closed walks with steps in a 16-element set

Source: https://oeis.org/A329075
Credit: @max-otc

a(n) is the constant term of (A_2(x) A_2(y) - A_1(x) A_1(y))^n, where A_m(t) = sum_{k=-m..m} t^k.
That polynomial has coefficient 1 exactly on the steps (i,j) with max(|i|,|j|) = 2, which is
the 5x5 box minus the 3x3 box (16 steps). So a(n) is the number of n-step walks with these steps
that return to the origin. Offset 0, so a(0) = 1.
Claim (Kotesovec's conjecture): a(n) ~ 2 * 16^n / (11 * Pi * n) as n tends to infinity.
-/

namespace OMA.S_oeis_a329075

/-- The step set: the 5x5 box minus the 3x3 box in ℤ × ℤ. -/
noncomputable def steps : Finset (ℤ × ℤ) :=
  (Finset.Icc (-2:ℤ) 2 ×ˢ Finset.Icc (-2:ℤ) 2) \ (Finset.Icc (-1:ℤ) 1 ×ˢ Finset.Icc (-1:ℤ) 1)

/-- Number of n-step closed walks from the origin to the origin using steps in `steps`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {f : Fin n → ℤ × ℤ // (∀ i, f i ∈ steps) ∧ ∑ i, f i = 0}

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => 2 * (16:ℝ)^n / (11 * Real.pi * n)) := by
  sorry

end OMA.S_oeis_a329075
