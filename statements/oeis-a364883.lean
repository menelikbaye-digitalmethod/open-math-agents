import Mathlib

/-!
# A364883: least k such that the Fermat quotients of base n are divisible by n^2 - 1 from prime(k) on

Source: https://oeis.org/A364883

%N: "Consider the Fermat quotient for base n: Fq(n,k) = (n^(p - 1) - 1)/p, where p = prime(k),
for k >= 1. a(n) is the least k >= 1 such that Fq(n,j) is divisible by n^2 - 1 for all j >= k."

Conjecture (from the entry): "Conjecture: numbers appear in the sequence only a finite number
of times. Terms appear in runs of length 1, 2, or 3, never more. The first time a term k
appears is when the index is even. The terms appear for the first time in their natural
order."

Formalization notes.
* Offset 2: the sequence is a(2), a(3), ... = 3, 3, 4, 4, 5, 5, 5, 4, 6, 6, ...
* prime(k) is `Nat.nth Nat.Prime (k - 1)` (so prime(1) = 2). The Fermat quotient is computed
  in ℚ, since it need not be an integer, and "Fq(n,j) is divisible by n^2 - 1" means
  Fq(n,j) = (n^2 - 1) * z for an integer z.
* `a n` is the least k >= 1 with that property for all j >= k (`sInf`).
* The four claims, for indices n >= 2:
  (1) every value is taken only at finitely many indices;
  (2) no run of equal consecutive terms is longer than 3: there is no n with
      a(n) = a(n+1) = a(n+2) = a(n+3);
  (3) if n is the first index at which its value a(n) occurs, then n is even;
  (4) first occurrences come in increasing order of the values: if m < n are both first
      occurrences of their values, then a(m) < a(n).
-/

namespace OMA.S_oeis_a364883

/-- The Fermat quotient Fq(n,k) = (n^(p-1) - 1)/p with p = prime(k), as a rational number. -/
noncomputable def Fq (n k : ℕ) : ℚ :=
  ((n : ℚ) ^ (Nat.nth Nat.Prime (k - 1) - 1) - 1) / (Nat.nth Nat.Prime (k - 1) : ℚ)

/-- Fq(n,j) is divisible by n^2 - 1 for every j >= k. -/
def Good (n k : ℕ) : Prop :=
  ∀ j : ℕ, k ≤ j → ∃ z : ℤ, Fq n j = ((n : ℚ) ^ 2 - 1) * z

/-- A364883(n). -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ Good n k}

/-- n is the first index (from 2 on) at which the value a(n) occurs. -/
def FirstOcc (n : ℕ) : Prop := ∀ m : ℕ, 2 ≤ m → m < n → a m ≠ a n

theorem main :
    (∀ v : ℕ, {n : ℕ | 2 ≤ n ∧ a n = v}.Finite) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ (a n = a (n + 1) ∧ a (n + 1) = a (n + 2) ∧ a (n + 2) = a (n + 3))) ∧
    (∀ n : ℕ, 2 ≤ n → FirstOcc n → Even n) ∧
    (∀ m n : ℕ, 2 ≤ m → m < n → FirstOcc m → FirstOcc n → a m < a n) := by
  sorry

end OMA.S_oeis_a364883
