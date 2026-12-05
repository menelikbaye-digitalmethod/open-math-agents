import Mathlib

/-!
# OEIS A246786: record values of A182134

Source: https://oeis.org/A246786
Credit: Sudharsan Rajendiran

A182134(n) (n ≥ 1) is the number of primes p with prime(n) < p < prime(n)^(1 + 1/n), and
A246786 lists its record values. A246810(n) is the smallest m with A182134(m) = n.
M. F. Hasler (Oct 14 2014) conjectured that the positive integers missing from A246786
(9, 16, 20, 22, 24, 31, 34, ...) are exactly the indices n for which A246810(n+1) < A246810(n).

Conventions: prime(n) is `Nat.nth Nat.Prime (n - 1)`; a record value is a value
A182134(m) (m ≥ 1) exceeding all earlier values A182134(j), 1 ≤ j < m (so the first term counts).
A246810(n) is `sInf {m | 1 ≤ m ∧ A182134 m = n}`. Since the conjecture compares A246810(n+1)
with A246810(n), we assume both exist (that n and n+1 occur as values of A182134); the entry
conjectures separately (in A246810) that they always do.
-/

namespace OMA.S_oeis_a246786

/-- A182134(n): the number of primes p with prime(n) < p < prime(n)^(1 + 1/n). -/
noncomputable def A182134 (n : ℕ) : ℕ :=
  ((Finset.Ioo (Nat.nth Nat.Prime (n - 1)) ((Nat.nth Nat.Prime (n - 1)) ^ 2)).filter
    (fun p : ℕ => p.Prime ∧
      (p : ℝ) < ((Nat.nth Nat.Prime (n - 1) : ℕ) : ℝ) ^ (1 + 1 / (n : ℝ)))).card

/-- A246810(n): the smallest m ≥ 1 with A182134(m) = n. -/
noncomputable def A246810 (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ A182134 m = n}

/-- The set of terms of A246786: the record values of A182134. -/
def records : Set ℕ :=
  {v | ∃ m : ℕ, 1 ≤ m ∧ A182134 m = v ∧ ∀ j : ℕ, 1 ≤ j → j < m → A182134 j < v}

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ m : ℕ, 1 ≤ m ∧ A182134 m = n) → (∃ m : ℕ, 1 ≤ m ∧ A182134 m = n + 1) →
    (n ∉ records ↔ A246810 (n + 1) < A246810 n) := by
  sorry

end OMA.S_oeis_a246786
