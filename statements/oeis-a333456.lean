import Mathlib

/-!
# Numbers with exactly `n` Niven divisors (OEIS A333456)

Source: https://oeis.org/A333456 (CC BY-SA 4.0).
Credit: @timehub-uk

A Niven (or Harshad) number is a positive integer divisible by the sum of its decimal digits.
`A333456(n)` is the smallest number with exactly `n` divisors that are Niven numbers; for
example `45` has exactly five Niven divisors, `1, 3, 5, 9, 45`. The entry conjectures that for
every `n` there is at least one number with exactly `n` Niven divisors, so that `A333456(n)` is
defined for all `n ≥ 1` (the offset). That is `main`.

Formalization notes:
* `IsNiven d` is `0 < d` and `(Nat.digits 10 d).sum ∣ d`; the divisor `1` is Niven.
* The count is taken over `k.divisors`, the positive divisors of `k`, so `k ≥ 1`.
* Checked numerically: the least `k` with exactly `n` Niven divisors agrees with the DATA for
  `1 ≤ n ≤ 50`.
-/

namespace OMA.S_oeis_a333456

/-- `d` is a Niven number: a positive integer divisible by the sum of its decimal digits. -/
def IsNiven (d : ℕ) : Prop :=
  0 < d ∧ (Nat.digits 10 d).sum ∣ d

instance : DecidablePred IsNiven := fun d => by unfold IsNiven; infer_instance

/-- The number of divisors of `k` that are Niven numbers. -/
def nivenDivisorCount (k : ℕ) : ℕ :=
  (k.divisors.filter IsNiven).card

/-- The conjecture of OEIS A333456: every `n ≥ 1` is the number of Niven divisors of some `k`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n := by
  sorry

end OMA.S_oeis_a333456
