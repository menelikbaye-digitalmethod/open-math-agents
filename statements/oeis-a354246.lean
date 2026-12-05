import Mathlib

/-!
# OEIS A354246: sign changes of A354245, limit of a(n)/n^2

Source: https://oeis.org/A354246
Credit: @max-otc

Claim: lim_{n to infinity} a(n)/n^2 = Pi^2/8, where a lists the k (offset 1) at which the sign of A354245(k) differs from that of A354245(k-1), starting with k = 1.
Conventions: A354245(k) = (2k-1)! [x^(2k-1)] of the integral of exp(-x tan x)/cos x, which equals the (2k-2)-th derivative at 0 of f(x) = exp(-x tan x)/cos x (k ≥ 1). The index 1 is always in the list; for k ≥ 2 it is in the list iff the signs of A354245(k) and A354245(k-1) differ. a(n) is the n-th term (n ≥ 1).
-/

namespace OMA.S_oeis_a354246

/-- The function exp(-x tan x)/cos x. -/
noncomputable def f (x : ℝ) : ℝ := Real.exp (-(x * Real.tan x)) / Real.cos x

/-- A354245(k) for k ≥ 1: the (2k-2)-th derivative of f at 0. -/
noncomputable def A (k : ℕ) : ℝ := iteratedDeriv (2 * k - 2) f 0

/-- Membership predicate for A354246: k = 1, or k ≥ 2 and the sign of A k differs from that of A (k-1). -/
noncomputable def P (k : ℕ) : Prop := k = 1 ∨ (2 ≤ k ∧ SignType.sign (A k) ≠ SignType.sign (A (k - 1)))

open Classical in
/-- A354246(n), n ≥ 1: the n-th element of the list of k satisfying P. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) Filter.atTop
    (nhds (Real.pi ^ 2 / 8)) := by
  sorry

end OMA.S_oeis_a354246
