import Mathlib

namespace OMA.S_oeis_a383016

/-!
# OEIS A383016

Numbers k such that A382883(k) = 1.

Here A382883 is defined by A382883(1) = 1 and, for n >= 2,
A382883(n) = -Sum_{d|n, d<n} V(n, d) * A382883(d),
where V(n, d) = 1 if d = 1 and otherwise V(n, d) is the valuation of n at d
(the largest integer e such that d^e divides n).
A053810 is the increasing sequence of numbers of the form p^e where both p and e are prime.

OEIS Formula Conjecture:
  Conjecture: A053810 is a subsequence.
-/

/-- The multiplicity of `d` in `n` for `d >= 2` (largest `e` such that `d^e ∣ n`),
and `1` when `d = 1`. -/
def valCount (n d : ℕ) : ℕ :=
  if d ≤ 1 then 1
  else if h : d ∣ n ∧ 0 < n then
    1 + valCount (n / d) d
  else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2 (by omega)

/-- OEIS A382883: `a(1) = 1`, and for `n >= 2`,
`a(n) = -Sum_{d | n, d < n} V(n, d) * a(d)`. -/
def a382883 (n : ℕ) : ℤ :=
  if n ≤ 1 then (n : ℤ)
  else -∑ d ∈ n.properDivisors.attach, (valCount n d.1 : ℤ) * a382883 d.1
termination_by n
decreasing_by
  exact (Nat.mem_properDivisors.mp d.2).2

/-- Set of terms of OEIS A383016: positive integers `k` with `A382883(k) = 1`. -/
def IsA383016 (k : ℕ) : Prop :=
  1 ≤ k ∧ a382883 k = 1

/-- Set of terms of OEIS A053810: numbers of the form `p^e` with `p` and `e` both prime. -/
def IsA053810 (k : ℕ) : Prop :=
  ∃ p e : ℕ, Nat.Prime p ∧ Nat.Prime e ∧ k = p ^ e

/-- OEIS A383016 (1-indexed; `0` at `n = 0`). -/
noncomputable def a383016 (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth IsA383016 (n - 1)

/-- OEIS A053810 (1-indexed; `0` at `n = 0`). -/
noncomputable def a053810 (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth IsA053810 (n - 1)

/-- Conjecture (OEIS A383016): A053810 is a subsequence of A383016. -/
theorem main :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n : ℕ, 1 ≤ n → 1 ≤ f n ∧ a383016 (f n) = a053810 n := by
  sorry

end OMA.S_oeis_a383016
