import Mathlib

/-!
# A069601: Exact-digit-multiset conjecture for smallest triangular numbers with digits of 1..n

Source: https://oeis.org/A069601
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Title: A069601: Smallest triangular number containing all the digits of numbers from 1 to n.

Statement:
Conjecture: except for a(4), the digits of a(n) are exactly all the digits of numbers
from 1 to n.

Conventions:
- "containing all the digits of numbers from 1 to n" is interpreted as multiset inclusion
  of base-10 digits: `targetDigits n ≤ (Nat.digits 10 t : Multiset ℕ)`.
- "exactly all the digits" means multiset equality `targetDigits n = (Nat.digits 10 t : Multiset ℕ)`.
-/

namespace OMA.S_oeis_a069601

/-- Multiset of all base-10 digits of the integers `1, 2, ..., n`. -/
noncomputable def targetDigits (n : ℕ) : Multiset ℕ :=
  ((Finset.Icc 1 n).toList.flatMap (Nat.digits 10) : Multiset ℕ)

/-- `t` is a triangular number `k*(k+1)/2`. -/
def IsTriangular (t : ℕ) : Prop :=
  ∃ k : ℕ, t = k * (k + 1) / 2

/-- `A069601(n)`: smallest triangular number whose base-10 digit multiset contains `targetDigits n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {t : ℕ | IsTriangular t ∧ targetDigits n ≤ (Nat.digits 10 t : Multiset ℕ)}

theorem main :
    ∀ n : ℕ, 1 ≤ n → n ≠ 4 →
      (Nat.digits 10 (a n) : Multiset ℕ) = targetDigits n := by
  sorry

end OMA.S_oeis_a069601
