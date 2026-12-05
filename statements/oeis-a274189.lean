import Mathlib

/-!
# A274189: even numbers satisfying an extended Goldbach conjecture

Source: https://oeis.org/A274189
Credit: @gaudinfrederic

Definition (OEIS): even numbers `2n` that have at least one Goldbach
partition `2n = p + q` (`p ≤ q`, `p, q` prime) with `p ≤ √n`, at
least one with `√n < p ≤ √(2n)` and at least one with `p > √(2n)`.

Conjecture (verbatim in the comments of A274189): it is conjectured
that `a(n) = 2*(n + 12987)` for all `n > 7838315` — equivalently
every even number `2n > 15702604` has all three types of Goldbach
partitions and satisfies the "extended Goldbach conjecture".

## Encoding

* `gbp m P` is a Goldbach partition of `m` whose smaller prime `p`
  satisfies the real predicate `P`.
* `spec m` is membership in the sequence: `m` even with partitions in
  all three ranges `p ≤ √(m/2)`, `√(m/2) < p ≤ √m` and `p > √m`.
* `a(n) = 2*(n + 12987)` for `n > 7838315` is equivalent to: exactly
  `7838315` terms lie `≤ 15702604`, and every even `m > 15702604`
  (i.e. `2*(n + 12987)` for `n > 7838315`) is a term — `main` states
  both clauses.
-/

namespace OMA.S_oeis_a274189

/-- A Goldbach partition of `m` with the smaller prime `p`
constrained by a real predicate. -/
def gbp (m : ℕ) (P : ℝ → Prop) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = m ∧ P (p : ℝ)

/-- Membership in A274189: even `m` with Goldbach partitions in all
three ranges `p ≤ √(m/2)`, `√(m/2) < p ≤ √m` and `p > √m`. -/
def spec (m : ℕ) : Prop :=
  Even m ∧ gbp m (fun x => x ≤ Real.sqrt (m / 2 : ℝ)) ∧
    gbp m (fun x => Real.sqrt (m / 2 : ℝ) < x ∧ x ≤ Real.sqrt m) ∧
      gbp m (fun x => Real.sqrt m < x)

/-- The conjecture of A274189: `a(n) = 2*(n + 12987)` for
`n > 7838315` — `15702604` bounds exactly `7838315` terms, and every
even number beyond it is a term. -/
theorem main :
    Set.ncard {m : ℕ | spec m ∧ m ≤ 15702604} = 7838315 ∧
      {m : ℕ | 15702604 < m ∧ spec m}
        = {m : ℕ | Even m ∧ 15702604 < m} := by
  sorry

end OMA.S_oeis_a274189
