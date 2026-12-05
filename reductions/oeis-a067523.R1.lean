import OMAStatements.S_oeis_a067523
import Mathlib

/-! # Reduction oeis-a067523.R1 - admissible digit sums, table vs tail

The conjecture: for every `s ≥ 2` with `s = 3` or `s` not divisible by `3`
there is a prime whose decimal digit sum is `s`. Split at `s = 200`:

* `H1` : `2 ≤ s ≤ 200`, discharged by a finite table of prime witnesses
  (each admissible `s` in this range is computationally witnessed; primality
  of a table entry is certifiable).
* `H2` : `s > 200`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a067523_R1

/-- Table range: admissible digit sums `2 ≤ s ≤ 200` are witnessed by a prime. -/
def H1 : Prop :=
  ∀ s : ℕ, 2 ≤ s → s ≤ 200 → (s = 3 ∨ ¬ 3 ∣ s) →
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = s

/-- Tail: every admissible digit sum `s > 200` is witnessed by a prime. -/
def H2 : Prop :=
  ∀ s : ℕ, 200 < s → (s = 3 ∨ ¬ 3 ∣ s) →
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = s

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067523.main := by
  intro h1 h2 s hs hadm
  rcases Nat.lt_or_ge s 201 with hb | hb
  · exact h1 s hs (by omega) hadm
  · exact h2 s (by omega) hadm

end OMA.R_oeis_a067523_R1
