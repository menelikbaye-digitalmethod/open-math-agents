import Mathlib

/-!
# A336095: a(n) = a(f(n)) + a(n-f(n)) with a(1) = a(2) = 1 (f = A000006).

Source: https://oeis.org/A336095
Credit: @sobrien032

Definition (Altug Alkan, 2020; revision 12; offset 1). The n-th prime is counted from
p(1) = 2. Thus p(n) is `Nat.nth Nat.Prime (n - 1)` for n ≥ 1. The split index f(n)
is A000006(n), the integer part of the square root of p(n). The sequence has
a(1) = a(2) = 1, and for n ≥ 3 the PARI formula gives a(n) = a(f(n)) + a(n - f(n)).
Both child indices are positive and smaller than n. The recursion checks that bound
for termination and uses 0 in the unreachable fallback branch. The value a(0) = 0
only extends the definition to all naturals. Index 0 is outside both OEIS sequences.

Conjecture:
"If Legendre's conjecture is true, then this sequence hits every positive integer."

Legendre's conjecture says that for each integer k ≥ 1 there is a prime strictly
between k² and (k + 1)². A hit for a positive integer m is an index n ≥ 1 with
a(n) = m. The entry separately asks whether the limit of a(n)/n exists and what
its value would be. That question is outside this claim.
-/

namespace OMA.S_oeis_a336095

/-- The n-th prime, with the first prime at index 1. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A000006(n), the natural square root of the n-th prime. -/
noncomputable def f (n : ℕ) : ℕ := Nat.sqrt (prime n)

/-- A336095(n), on the source domain n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n ≤ 2 then 1
  else if _h : 0 < f n ∧ f n < n then
    a (f n) + a (n - f n)
  else 0
termination_by n
decreasing_by
  · exact _h.2
  · omega

/-- The standard statement that each open interval between consecutive squares contains a prime. -/
def legendre : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

/-- Under Legendre's conjecture, every positive integer occurs at a positive index. -/
theorem main : legendre → ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a336095
