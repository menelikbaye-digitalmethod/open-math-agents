import Mathlib

/-!
# `k τ(k) / (k + τ(k))` is an integer only for seven `k` (OEIS A146567)

Source: https://oeis.org/A146567 (CC BY-SA 4.0).
Credit: @timehub-uk

`A146567` lists the numbers `k` such that `k τ(k) / (k + τ(k))` is an integer, where `τ(k)` is
the number of divisors of `k`. The entry lists `2, 12, 24, 56, 60, 132, 1260` and marks the list
complete. C. O. Zizka conjectured that there is no solution above `1260`; G. Resta observed that
finiteness follows as for A152491, since `τ(k)^2 < k` for `k > 1260` (A034884). `main` states that
the solutions are exactly these seven numbers.

Formalization notes:
* `τ(k)` is `k.divisors.card`.
* The quotient is an integer exactly when `k + τ(k)` divides `k τ(k)`.
* `k = 0` is excluded: there the quotient is `0 / 0`.
* Checked numerically: up to `2 * 10^6` the solutions are exactly the seven listed numbers.
-/

namespace OMA.S_oeis_a146567

/-- `k > 0` and `k τ(k) / (k + τ(k))` is an integer. -/
def IsTerm (k : ℕ) : Prop :=
  0 < k ∧ (k + k.divisors.card) ∣ k * k.divisors.card

/-- OEIS A146567 is finite with exactly the terms `2, 12, 24, 56, 60, 132, 1260`. -/
theorem main : {k : ℕ | IsTerm k} = {2, 12, 24, 56, 60, 132, 1260} := by
  sorry

end OMA.S_oeis_a146567
