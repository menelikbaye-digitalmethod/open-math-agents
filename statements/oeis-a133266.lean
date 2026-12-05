import Mathlib

/-!
# OEIS A133266: from the seventh term on, the terms go up by 30

Source: https://oeis.org/A133266 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(1) = 30; for n >= 2, choose smallest a(n) so that no sum of 2 or more terms equals a
prime (offset 1, data 30, 32, 33, 52, 60, 63, 90, 120, 150, 180, ...).

Conjecture (Chai Wah Wu, Feb 15 2020): a(n+1) = a(n) + 30 for n >= 7.

Formalization notes:
* The sequence is increasing: a(n) is the least m > a(n-1) such that m plus any nonempty sum of
  earlier terms is not prime. (Without m > a(n-1) the least choice for a(2) would be 2, while
  the data give 32.) Sums of 2 or more earlier terms were already excluded at earlier steps, so
  only the sums that contain the new term need to be tested.
* `terms n` is the list [a(1), ..., a(n+1)], and `a n` is its last entry `terms (n - 1)`.
* The admissible set is never empty (for example any large multiple of 30 works), but the
  definition uses `sInf`, which needs no proof of this.
-/

namespace OMA.S_oeis_a133266

/-- `terms n = [a(1), ..., a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [30]
  | n + 1 =>
    let t := terms n
    t ++ [sInf {m : ℕ | t.getLastD 0 < m ∧
      ∀ s : Finset ℕ, s ⊆ t.toFinset → s.Nonempty → ¬ (m + ∑ x ∈ s, x).Prime}]

/-- A133266(n), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

/-- From n = 7 on, consecutive terms differ by 30. -/
theorem main : ∀ n : ℕ, 7 ≤ n → a (n + 1) = a n + 30 := by
  sorry

end OMA.S_oeis_a133266
