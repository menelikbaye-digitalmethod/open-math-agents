import Mathlib

/-!
# A240823: a(n) = index of first nonexisting term of the meta-Fibonacci sequence {f(k) = k for k <= n; f(k)=f(k-f(k-2))+f(k-f(k-n))} if that sequence is only defined for finitely many terms, or 0 if that sequence is infinite.

Source: https://oeis.org/A240823
Credit: @MBMMurad

Conjecture (stated in A240823): "a(4)=0 and a(8)=0 are only conjectures", that is, for n = 4 and
for n = 8 the meta-Fibonacci sequence is defined for every index.

Formalization notes:
* Same conventions as the merged `statements/oeis-a240821.lean` (A240823 is the `k = 2` column of
  that triangle). The sequence is indexed from 1. A term `f(k)` with `k > n` exists when both
  indices `k - f(k-2)` and `k - f(k-n)` are at least 1, that is, when `f(k-2) < k` and
  `f(k-n) < k` (all defined terms are positive, so these indices are below `k`).
* The sequence is infinite exactly when some `f : ℕ → ℕ` satisfies the initial conditions and, for
  every `k > n`, both index conditions and the recurrence (`f 0` is unused); such an `f` agrees
  with the sequence on all `k ≥ 1`, by strong induction.
* With these conventions the first nonexisting index for n = 2, ..., 15 is 14, 30, -, 30, 25, 51,
  -, 333, 57, 849, 2937, 141, 371, 606, as in the data of A240823 (n = 4 and n = 8 are still alive
  at index 200000).
-/

namespace OMA.S_oeis_a240823

/-- The meta-Fibonacci sequence with `f(k) = k` for `k ≤ n` and
`f(k) = f(k - f(k-2)) + f(k - f(k-n))` for `k > n` is defined for every index `k ≥ 1`. -/
def Immortal (n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ k, 1 ≤ k → k ≤ n → f k = k) ∧
    ∀ k, n < k → f (k - 2) < k ∧ f (k - n) < k ∧ f k = f (k - f (k - 2)) + f (k - f (k - n))

/-- a(4) = 0 and a(8) = 0. -/
theorem main : Immortal 4 ∧ Immortal 8 := by
  sorry

end OMA.S_oeis_a240823
