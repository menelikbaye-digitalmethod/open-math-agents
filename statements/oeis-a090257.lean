import Mathlib

/-!
# OEIS A090257: least square such that every partial concatenation is prime

Source: https://oeis.org/A090257

Credit: @max-otc

Claim: a(n) ≡ 0 (mod 9) for all n > 1, and the sequence is infinite, i.e. at every step a suitable next square exists.
Conventions: offset 0, with a(0) = a(1) = 1 as in the listed data (11 is the first concatenation, which is prime). For n ≥ 2, a(n) is the least positive square m such that the decimal concatenation of a(0), ..., a(n-1), m is prime.
The infinitude is stated as: for every n ≥ 1, some positive square extends the concatenation of a(0..n) to a prime.
-/

namespace OMA.S_oeis_a090257

/-- State: pair (concatenation of terms a(0..n) as a number, a(n)). -/
noncomputable def s : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | 1 => (11, 1)
  | (n + 2) =>
    let c := (s (n + 1)).1
    let k := sInf {m : ℕ | 0 < m ∧ IsSquare m ∧
      (c * 10 ^ (Nat.digits 10 m).length + m).Prime}
    (c * 10 ^ (Nat.digits 10 k).length + k, k)

/-- The sequence a(n), offset 0. -/
noncomputable def a (n : ℕ) : ℕ := (s n).2

/-- Divisibility by 9 for n > 1, and existence of a next term at every step. -/
theorem main : (∀ n : ℕ, 1 < n → 9 ∣ a n) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 0 < m ∧ IsSquare m ∧
      ((s n).1 * 10 ^ (Nat.digits 10 m).length + m).Prime) := by
  sorry

end OMA.S_oeis_a090257
