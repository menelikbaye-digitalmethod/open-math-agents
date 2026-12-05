import Mathlib

/-!
# OEIS A087792: indices n such that S^n(1) is an integer, S(x) = 4/3 * ceiling(x)

Source: https://oeis.org/A087792
Credit: @max-otc

Claim: the n-th term a(n) (offset 0) of the increasing list of indices k with S^k(1) an integer
satisfies a(n) = 3n + O(sqrt n) as n → ∞.
Conventions: S is computed over ℚ; a n = Nat.nth P n, with a 0 = 0 since S^0(1) = 1.
-/

namespace OMA.S_oeis_a087792

/-- The map S(x) = 4/3 * ceiling(x) on the rationals. -/
def S (x : ℚ) : ℚ := (4 / 3 : ℚ) * (⌈x⌉ : ℚ)

/-- k is an index such that S^k(1) is an integer. -/
def P (k : ℕ) : Prop := (S^[k] 1).den = 1

instance : DecidablePred P := fun k => by unfold P; infer_instance

/-- The sequence of such indices in increasing order, offset 0. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P n

theorem main : Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ => (a n : ℝ) - 3 * (n : ℝ)) (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  sorry

end OMA.S_oeis_a087792
