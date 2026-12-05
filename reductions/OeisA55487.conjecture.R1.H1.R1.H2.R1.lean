import OMAReductions.R_OeisA55487_conjecture_R1_H1_R1

-- Reduction OeisA55487.conjecture.R1.H1.R1.H2.R1 of step OeisA55487.conjecture.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Single-Parameter Even-Divisor Normalization for Factorial Totient Splits (`OeisA55487`)

In `OMA.R_OeisA55487_conjecture_R1_H1_R1.H2`, any split `n! = x * y` with `x + 1` and `y + 1`
prime for a non-factorial-prime `n > 240` cannot have `x = 1` or `y = 1`, so `x + 1, y + 1 ≥ 3`
are odd primes and both `x, y` are even. Ordering `x ≤ y`, writing `x = 2 * a` (`1 ≤ a`,
`4 * a ^ 2 ≤ n!`), and eliminating `y = n! / (2 * a)` reduces the step to a single even-divisor
witness `a`.
-/

namespace OMA.R_OeisA55487_conjecture_R1_H1_R1_H2_R1

open OeisA55487

def H1 : Prop :=
  (∀ n : ℕ, 241 ≤ n → ¬ (n.factorial + 1).Prime →
    ∃ a : ℕ, 1 ≤ a ∧ 2 * a ∣ n.factorial ∧ 4 * a ^ 2 ≤ n.factorial ∧
      (2 * a + 1).Prime ∧ (n.factorial / (2 * a) + 1).Prime) →
  (∀ n : ℕ, 240 < n → ¬ isFactorialPrime n →
    ∃ x y : ℕ, n.factorial = x*y ∧ (x+1).Prime ∧ (y+1).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 241 ≤ n → ¬ (n.factorial + 1).Prime →
    ∃ a : ℕ, 1 ≤ a ∧ 2 * a ∣ n.factorial ∧ 4 * a ^ 2 ≤ n.factorial ∧
      (2 * a + 1).Prime ∧ (n.factorial / (2 * a) + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA55487_conjecture_R1_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA55487_conjecture_R1_H1_R1_H2_R1
