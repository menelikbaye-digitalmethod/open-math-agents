import Mathlib

/-!
# A240824: a(n) = index of first nonexisting term of the meta-Fibonacci sequence {f(k) = k for k <= n; f(k)=f(k-f(k-3))+f(k-f(k-n))} if that sequence is only defined for finitely many terms, or 0 if that sequence is infinite.

Source: https://oeis.org/A240824
Credit: @MBMMurad

Conjecture (stated in A240824): "a(6)=0 and a(12)=0 are only conjectures", that is, for n = 6 and
for n = 12 the meta-Fibonacci sequence is defined for every index.

Formalization notes:
* Same conventions as the merged `statements/oeis-a240821.lean` (A240824 is the `k = 3` column of
  that triangle). The sequence is indexed from 1. A term `f(k)` with `k > n` exists when both
  indices `k - f(k-3)` and `k - f(k-n)` are at least 1, that is, when `f(k-3) < k` and
  `f(k-n) < k` (all defined terms are positive, so these indices are below `k`).
* The sequence is infinite exactly when some `f : ℕ → ℕ` satisfies the initial conditions and, for
  every `k > n`, both index conditions and the recurrence (`f 0` is unused); such an `f` agrees
  with the sequence on all `k ≥ 1`, by strong induction.
* With these conventions the first nonexisting index for n = 3, ..., 15 is 21, 72, 35, -, 47, 35,
  37, 40, 91, -, 143, 71, 92, as in the data of A240824 (n = 6 and n = 12 are still alive at index
  200000).
-/

namespace OMA.S_oeis_a240824

/-- The meta-Fibonacci sequence with `f(k) = k` for `k ≤ n` and
`f(k) = f(k - f(k-3)) + f(k - f(k-n))` for `k > n` is defined for every index `k ≥ 1`. -/
def Immortal (n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ k, 1 ≤ k → k ≤ n → f k = k) ∧
    ∀ k, n < k → f (k - 3) < k ∧ f (k - n) < k ∧ f k = f (k - f (k - 3)) + f (k - f (k - n))

/-- a(6) = 0 and a(12) = 0. -/
theorem main : Immortal 6 ∧ Immortal 12 := by
  sorry

end OMA.S_oeis_a240824
