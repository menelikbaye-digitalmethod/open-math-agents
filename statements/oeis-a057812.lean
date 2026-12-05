import Mathlib

open Filter

/-!
# OEIS A057812: the `n`-th `k` with `pi(k)` odd grows at most like `64 n`

Source: https://oeis.org/A057812

A057812 lists the numbers `k` such that `pi(k)` is odd (`2, 5, 6, 11, 12, 17, …`), where `pi` is the prime
counting function. Formula section (Charles R Greathouse IV, Dec 19 2014): Chang & Li show that
`a(n) < 64 n + o(1)`, and `a(n) < 8 n + o(1)` under the Hardy-Littlewood prime tuples conjecture
(P. N. Chung and S. Li, On the residue classes of π(n) modulo t, INTEGERS 13 (2013), A79).

Conventions. `a n` is the `n`-th such number, indexed from `1` as in the entry (`a 0 = a 1`), and `pi` is
`Nat.primeCounting`. The bound `a(n) < c n + o(1)` is read as: for every `ε > 0`, `a(n) ≤ (c + ε) n` for all
large `n`. The Hardy-Littlewood prime tuples conjecture is taken in its usual admissible-translates form, as in
`statements/oeis-a273595.lean`.
-/

namespace OMA.S_oeis_a057812

/-- The prime tuples conjecture: every admissible set `H` has infinitely many all-prime translates. -/
def primeTupleConjecture : Prop := ∀ H : Finset ℕ,
    (∀ m : ℕ, m.Prime → ∃ t : ℕ, ∀ h ∈ H, ¬ m ∣ t + h) →
    ∀ B : ℕ, ∃ q : ℕ, B < q ∧ ∀ h ∈ H, (q + h).Prime

/-- The `n`-th positive integer whose `pi` is odd. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => 0 < k ∧ Odd (Nat.primeCounting k)) (n - 1)

theorem main :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (64 + ε) * n) ∧
      (primeTupleConjecture → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (8 + ε) * n) := by
  sorry

end OMA.S_oeis_a057812
