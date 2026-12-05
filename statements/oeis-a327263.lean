import Mathlib

namespace OMA.S_oeis_a327263

/-- A319929 on positive inputs. -/
def offset (a b : ℕ) : ℕ :=
  if a % 2 = 0 then (if b % 2 = 0 then 0 else a)
  else if b % 2 = 0 then b else a + b - 1

/-- The multiplication table in the definition of row i. -/
def U (i a b : ℕ) : ℕ := 2*i*(a/2)*(b/2) + offset a b

def Row (i x : ℕ) : Prop :=
  1 < x ∧ ¬ ∃ a b, 1 < a ∧ 1 < b ∧ U i a b = x

/-- The even entries of row 3, after 2, are exactly A112774:
semiprimes congruent to 4 modulo 6. -/
theorem main : ∀ x : ℕ, 2 < x → x % 2 = 0 →
  (Row 3 x ↔ x % 6 = 4 ∧ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ x = p*q) := by
  sorry

end OMA.S_oeis_a327263
