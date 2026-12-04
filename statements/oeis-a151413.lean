import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The prime indices in the greedy sequence A160256

Source: https://oeis.org/A151413
Related entries: https://oeis.org/A160218 and https://oeis.org/A160256

A151413 records the position of a given value. A160218's program records the
positions at which primes are encountered, in order of encounter. The conjecture
identifies its nth entry with the position of the nth prime in increasing order.
Both indices start at 1 and use -1 if the requested occurrence is missing.
-/

-- Credit: @menelikbaye-digitalmethod

namespace OMA.S_oeis_a151413

/-- The first k+2 terms of A160256, newest first. The greedy rule and the
initial pair follow the conventions of the upstream A160218 statement. -/
noncomputable def history : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 =>
    let l := history k
    let m := sInf {v : ℕ | 0 < v ∧ v ∉ l ∧ l.getD 1 0 ∣ v * l.getD 0 0}
    m :: l

/-- A160256, with its OEIS index starting at 1. -/
noncomputable def term (j : ℕ) : ℕ := (history j).reverse.getD (j - 1) 0

/-- The first positive index satisfying P, or -1 when no such index exists. -/
noncomputable def position (P : ℕ → Prop) : ℤ := by
  classical
  exact if h : ∃ i, 0 < i ∧ P i then (Nat.find h : ℤ) else -1

/-- The index of the nth prime encountered in A160256. -/
noncomputable def primeEncounter (n : ℕ) : ℤ :=
  position fun i => (term i).Prime ∧
    ((Finset.Icc 1 i).filter fun j => (term j).Prime).card = n

theorem main : ∀ n : ℕ, 1 ≤ n →
    primeEncounter n = position (fun i => term i = Nat.nth Nat.Prime (n - 1)) := by
  sorry

end OMA.S_oeis_a151413
