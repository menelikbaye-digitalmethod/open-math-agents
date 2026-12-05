import Mathlib

/-!
# A370092: a(0) = 1, a(n) = (-1)^n + (1/2) Sum_{j=1..n} (1 - (-1)^j - (-2)^j) binomial(n,j) a(n-j)

Source: https://oeis.org/A370092
Credit: @marcusbuffett

Conjecture (Peter Bala, from the entry): for every integer k > 2, the sequence a(n) reduced
modulo k is eventually periodic, with a period dividing phi(k).

Formalization notes:
* The definitions follow the Formal Conjectures file
  FormalConjectures/OEIS/Auto/370092_862cfcda.lean (Copyright 2026 The Formal Conjectures
  Authors, Apache License 2.0), with the names moved into this namespace.
* a(n) is defined in the rationals by the recurrence of the entry; its terms are integers, so the
  reduction modulo k is taken of the numerator of a(n).
* Controls: a(0..6) = 1, 1, 3, 16, 105, 856, 8433, and modulo 10 the sequence is
  1, 1, 3, 6, 5, 6, 3, 6, 5, ... as in the entry.
-/

namespace OMA.S_oeis_a370092

/-- A370092, defined in the rationals by its recurrence. -/
noncomputable def a (n : ℕ) : ℚ :=
  match n with
  | 0 => 1
  | m + 1 =>
    (-1 : ℚ) ^ (m + 1) + (1 / 2) * ∑ k ∈ Finset.range (m + 1),
      ((m + 1).choose (k + 1) : ℚ) * (1 - (-1 : ℚ) ^ (k + 1) - (-2 : ℚ) ^ (k + 1)) *
        a (m + 1 - (k + 1))

/-- `f` is eventually periodic with period `P`. -/
def EventuallyPeriodic {α : Type*} (f : ℕ → α) (P : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (n + P) = f n

/-- The reduction of `a n` modulo `k`, through its numerator. -/
noncomputable def aModK (k : ℕ) (n : ℕ) : ZMod k :=
  Int.cast (a n).num

/-- Bala's conjecture: modulo every `k > 2` the sequence is eventually periodic, with a period
dividing `φ(k)`. -/
theorem main : ∀ k : ℕ, 2 < k → ∃ P : ℕ, P ∣ Nat.totient k ∧ EventuallyPeriodic (aModK k) P := by
  sorry

end OMA.S_oeis_a370092
