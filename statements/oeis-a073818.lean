import Mathlib

/-!
# A073818: max(prime(i) * (n + 1 - i)) via iterative prime-sorting operator

Source: https://oeis.org/A073818
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

a(n) = max(prime(i) * (n + 1 - i) | 1 <= i <= n).
Conjecture: Define an operator P(n) which leaves s(1),...,s(n) fixed and sorts every
n consecutive terms thereafter in descending order if n is prime, or ascending order if
n is not prime. Starting from 1,2,3,..., apply P(2), P(3), P(4), ... successively to
obtain the limit sequence b(k). Let c(n) = b(prime(n) + 1). Then a(n) = c(n - 1) for all
n > 1 with a single exception at n = 5.
-/

namespace OMA.S_oeis_a073818

open scoped Classical

/-- `a(n) = max_{1 ≤ i ≤ n} prime(i) * (n + 1 - i)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sup (fun i => Nat.nth Nat.Prime (i - 1) * (n + 1 - i))

/-- Operator `P(n)` on 0-indexed sequences `s : ℕ → ℕ`: fixes `s 0, ..., s (n - 1)` and
sorts each subsequent block of length `n` descending if `n` is prime, ascending otherwise. -/
noncomputable def applyP (n : ℕ) (s : ℕ → ℕ) : ℕ → ℕ := fun k =>
  if k < n ∨ n = 0 then s k
  else
    let q := k / n
    let r := k % n
    let block := (List.range n).map (fun j => s (q * n + j))
    let sorted :=
      if Nat.Prime n then block.mergeSort (fun x y => decide (y ≤ x))
      else block.mergeSort (fun x y => decide (x ≤ y))
    sorted.getD r 0

/-- Sequence `PS(n)` obtained by applying `P(2), ..., P(n)` to `1, 2, 3, ...` (0-indexed). -/
noncomputable def PS : ℕ → ℕ → ℕ
  | 0 => fun k => k + 1
  | 1 => fun k => k + 1
  | n + 1 => applyP (n + 1) (PS n)

/-- Limit sequence `b(m)` (1-indexed: `b m = PS m (m - 1)` since `P(k)` fixes the first `k` terms). -/
noncomputable def b (m : ℕ) : ℕ :=
  PS m (m - 1)

/-- `c(n) = b(prime(n) + 1)` (1-indexed). -/
noncomputable def c (n : ℕ) : ℕ :=
  b (Nat.nth Nat.Prime (n - 1) + 1)

theorem main :
    a 5 ≠ c 4 ∧ ∀ n : ℕ, 1 < n → n ≠ 5 → a n = c (n - 1) := by
  sorry

end OMA.S_oeis_a073818
