import Mathlib

/-!
# Small primes attract large primes

Source: https://mathoverflow.net/questions/78626
Credit: @zarnab222-dev

The asker observes: all of the first 10 prime numbers, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
appear within the factorizations of only seven consecutive integers 1100, ..., 1106 (and within
only six of them, 1103 being prime), and the next prime, 31, has its nearest multiples at
1085 and 1116. This states exactly that observation: every prime below 31 divides one of the
six numbers 1100, 1101, 1102, 1104, 1105, 1106; 1103 is prime; 31 divides 1085 and 1116 and no
integer strictly between them.
-/

namespace OMA.S_mo_78626

theorem main :
    (∀ p < 31, Nat.Prime p → ∃ n ∈ Finset.Icc 1100 1106, n ≠ 1103 ∧ p ∣ n) ∧
    Nat.Prime 1103 ∧
    (31 ∣ 1085 ∧ 31 ∣ 1116 ∧ ∀ n ∈ Finset.Ioo 1085 1116, ¬ 31 ∣ n) := by
  sorry

end OMA.S_mo_78626
