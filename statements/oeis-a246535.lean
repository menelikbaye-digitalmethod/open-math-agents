import Mathlib

/-!
# A finite digit test for A246535

Source: https://oeis.org/A246535

A base b with b^n greater than m needs at most n digits to write m,
so it cannot violate the distinct-digit condition. This gives a
finite test for each candidate. The reported candidate and its
successor illustrate why the specific bases 7 and 37 proposed
in the source do not detect the expected numbers of distinct digits.
-/

namespace OMA.S_oeis_a246535

def distinct (b m : ℕ) : ℕ := (Nat.digits b m).toFinset.card

def Good (n m : ℕ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → distinct b m ≤ n

theorem main :
    (∀ n m : ℕ, 0 < n →
      (Good n m ↔ ∀ b : ℕ, 2 ≤ b → b ^ n ≤ m → distinct b m ≤ n)) ∧
    Good 6 2610787117 ∧ ¬ Good 6 2610787118 ∧
    distinct 7 2610787117 = 5 ∧ distinct 37 2610787118 = 5 := by
  sorry

end OMA.S_oeis_a246535
