import Mathlib

/-!
# A245340: smallest m with A125717(m) = n, or -1 if n never appears

Source: https://oeis.org/A245340
Credit: @PieLord757

Name: Smallest m such that A125717(m) = n, or -1 if n never appears. Offset 0.
A125717: a(0) = 0; thereafter a(n) = the smallest nonnegative integer not already in the sequence
such that a(n-1) is congruent to a(n) (mod n).

Conjecture (in the comments of A245340): a(n) is never -1.

Conventions:
* `pre n` is the list A125717(0), ..., A125717(n); the next term is the least v not in that
  list with v ≡ A125717(n) (mod n + 1). Such v exist (infinitely many v are congruent, finitely
  many are excluded), so `sInf` is the least one.
* A245340(n) is an integer: `Nat.find` of the first index if n occurs in A125717, else -1.
-/

namespace OMA.S_oeis_a245340

/-- The first n + 1 terms of A125717. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let p := pre n
    p ++ [sInf {v : ℕ | v ∉ p ∧ v ≡ p.getLastD 0 [MOD n + 1]}]

/-- A125717(n). -/
noncomputable def A125717 (n : ℕ) : ℕ := (pre n).getLastD 0

open Classical in
/-- A245340(n). -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ m : ℕ, A125717 m = n then (Nat.find h : ℤ) else -1

/-- The conjecture: a(n) is never -1. -/
theorem main : ∀ n : ℕ, a n ≠ -1 := by
  sorry

end OMA.S_oeis_a245340
