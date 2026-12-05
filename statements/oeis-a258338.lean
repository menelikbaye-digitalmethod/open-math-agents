import Mathlib

/-!
# Ternary ménage problem: growth conjecture (OEIS A258338)

Source: https://oeis.org/A258338
Credit: @max-otc

Claim: (a(n)/n!^2)^(1/n) ~ (3+sqrt 5)/2, where a(n) counts seatings of n couples
at a circular table with 2n labeled seats, no spouses adjacent, and no three
cyclically consecutive seats occupied by people of the same sex.
Conventions: offset 1, a(n) counts bijections from seats Fin (2n) to people
(couple, sex) in Fin n × Bool. The asymptotic is stated as IsEquivalent at atTop of real sequences.
-/

namespace OMA.S_oeis_a258338

/-- Seating `p` (seat ↦ person = (couple, sex)) on `2n` circular seats is valid:
no two cyclically adjacent seats hold spouses, and no three cyclically consecutive
seats hold people of the same sex. -/
def Valid (n : ℕ) (p : Fin (2 * n) → Fin n × Bool) : Prop :=
  (∀ i j : Fin (2 * n), j.val = (i.val + 1) % (2 * n) → (p i).1 ≠ (p j).1) ∧
  (∀ i j k : Fin (2 * n), j.val = (i.val + 1) % (2 * n) → k.val = (j.val + 1) % (2 * n) →
    ¬ ((p i).2 = (p j).2 ∧ (p j).2 = (p k).2))

/-- A258338: number of valid seatings of `n` couples on `2n` labeled seats. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : Fin (2 * n) ≃ Fin n × Bool // Valid n p}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ((a n : ℝ) / ((Nat.factorial n : ℝ) ^ 2)) ^ ((1 : ℝ) / (n : ℝ)))
      (fun _ : ℕ => (3 + Real.sqrt 5) / 2) := by
  sorry

end OMA.S_oeis_a258338
