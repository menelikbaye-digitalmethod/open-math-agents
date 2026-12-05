import Mathlib

/-!
# A323111: compositions of 2n with largest minus smallest part equal to n

Source: https://oeis.org/A323111
-- Credit: @julianibarz

Statement:
a(n) is the number of compositions of 2n where the difference between the
largest and smallest parts equals n. Conjecture (Vaclav Kotesovec, Jan 07 2019):
a(n) ~ n * 2^(n-3).

Conventions:
- Offset 1 (a(1) = 0, a(2) = 2, a(3) = 3, a(4) = 12, a(5) = 23, ...); the
  function is also defined at n = 0, which does not affect an asymptotic claim.
- A composition of m is an ordered list of positive integers summing to m.
  `compositions m` enumerates exactly these lists (each once): its first part
  i + 1 ranges over 1..m and the rest is a composition of the remainder.
  The fuel argument k = m suffices since a composition of m has at most m parts.
- `spreadIs l d` says the list l has a maximum part a and a minimum part b
  with a = b + d (so largest minus smallest equals d, no truncated subtraction).
- a(n) ~ n * 2^(n-3) is read as asymptotic equivalence over the reals,
  with n * 2^(n-3) written as n * 2^n / 8 to avoid natural-number subtraction.
-/

namespace OMA.S_oeis_a323111

open Filter Asymptotics

/-- `compsAux k m`: compositions of `m` into at most `k` positive parts. -/
def compsAux : ℕ → ℕ → List (List ℕ)
  | 0, m => if m = 0 then [[]] else []
  | k + 1, m =>
    if m = 0 then [[]] else
      (List.range m).flatMap (fun i => (compsAux k (m - (i + 1))).map (fun l => (i + 1) :: l))

/-- All compositions of `m` (ordered lists of positive integers with sum `m`). -/
def compositions (m : ℕ) : List (List ℕ) := compsAux m m

/-- The largest part of `l` minus the smallest part of `l` equals `d`. -/
def spreadIs (l : List ℕ) (d : ℕ) : Prop :=
  ∃ a ∈ l, ∃ b ∈ l, a = b + d ∧ ∀ x ∈ l, b ≤ x ∧ x ≤ a

instance (l : List ℕ) (d : ℕ) : Decidable (spreadIs l d) := by
  unfold spreadIs; infer_instance

/-- A323111(n): number of compositions of `2n` whose largest and smallest parts differ by `n`. -/
def a (n : ℕ) : ℕ :=
  ((compositions (2 * n)).filter (fun l => decide (spreadIs l n))).length

/-- Kotesovec's conjecture: a(n) ~ n * 2^(n-3). -/
theorem main :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ) * 2 ^ n / 8) := by
  sorry

end OMA.S_oeis_a323111
