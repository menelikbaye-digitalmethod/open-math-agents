import Mathlib

namespace OMA.S_oeis_a270264

def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime n

noncomputable def gap (i : ℕ) : ℕ := primeAt (i + 1) - primeAt i

/-- The running digit sum at one-based index n is prime(n).
In zero-based indexing this means digit sum 2 at the start and the
successive prime gaps thereafter. The least unused admissible value is taken. -/
def IsA270264 (a : ℕ → ℕ) : Prop :=
  a 0 = 2 ∧ a 1 = 1 ∧
  ∀ i, IsLeast
    {m | 0 < m ∧ digitSum m = (if i = 0 then 2 else gap (i - 1)) ∧
      ∀ j < i, a j ≠ m} (a i)

def Polignac : Prop :=
  ∀ d : ℕ, 0 < d → Even d → ∀ B : ℕ, ∃ i ≥ B, gap i = d

/-- A270264 has exactly the positive even-digit-sum integers of A054683
together with 1 if and only if Polignac's conjecture holds. -/
theorem main :
    ∀ a : ℕ → ℕ, IsA270264 a →
      (Set.range a = insert 1 {m : ℕ | 0 < m ∧ Even (digitSum m)} ↔ Polignac) := by
  sorry

end OMA.S_oeis_a270264
