import Mathlib

/-!
# Sun's conjectures on a permanent of tangents (OEIS A346162)

Source: https://oeis.org/A346162 (CC BY-SA 4.0); Z.-W. Sun, Arithmetic properties of some
permanents, arXiv:2108.07723.
Credit: @timehub-uk

`A346162(n) = (-1)^n per[tan(π (j + k) / (2n + 1))]_{1 ≤ j, k ≤ 2n}`. Sun proved that it is always
an integer. The entry records two conjectures of his, and `main` states both:
1. `A346162(n) / (2n + 1)` is a positive integer congruent to `1` modulo `4`;
2. `(n + 1) A346162(n) ≡ 0 (mod (2n + 1)!!)` for all `n > 0`.

Formalization notes:
* `a n` is the real number `(-1)^n` times `Matrix.permanent` of the `2n × 2n` matrix with entries
  `tan(π (j + k) / (2n + 1))`, where `j, k` run over `1, …, 2n` (`Fin (2 * n)` shifted by one).
* Conjecture 1 is `a n = (2n + 1) m` for a natural number `m` with `m % 4 = 1`, so `m` is positive.
* Conjecture 2 is stated for the integer that `a n` equals; that it is an integer is Sun's theorem
  and is included, so the statement does not rest on it. `(2n + 1)!!` is `Nat.doubleFactorial`.
* Checked numerically for `1 ≤ n ≤ 7` with 60-digit arithmetic: `a n` agrees with the DATA and
  both conjectures hold.
-/

namespace OMA.S_oeis_a346162

open Real

/-- `A346162(n)`: `(-1)^n` times the permanent of `[tan(π (j + k) / (2n + 1))]_{1 ≤ j, k ≤ 2n}`. -/
noncomputable def a (n : ℕ) : ℝ :=
  (-1) ^ n * Matrix.permanent (Matrix.of fun j k : Fin (2 * n) =>
    tan (π * (((j : ℕ) + 1 : ℝ) + ((k : ℕ) + 1 : ℝ)) / (2 * n + 1)))

/-- Sun's Conjectures 1 and 2 of OEIS A346162. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, m % 4 = 1 ∧ a n = (2 * n + 1 : ℝ) * m) ∧
      (∀ n : ℕ, 1 ≤ n → ∃ A : ℤ, a n = A ∧
        ((Nat.doubleFactorial (2 * n + 1) : ℕ) : ℤ) ∣ (n + 1 : ℤ) * A) := by
  sorry

end OMA.S_oeis_a346162
