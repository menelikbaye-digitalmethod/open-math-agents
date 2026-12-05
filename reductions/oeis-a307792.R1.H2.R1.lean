import OMAReductions.R_oeis_a307792_R1
import Mathlib
/-!
# A307792, step `oeis-a307792.R1.H2`: the last digits of the triangular number
Here `n = 2^i 3^u 5^(v+1) 7^w` with `i ≤ 1`, so `5 ∣ n` and `4 ∤ n`. If the digit product of
`T = n(n+1)/2` equals `n`, then no digit of `T` is `0` and none is `4` or `8` (else `4 ∣ n`).
The last `k` digits of `T` depend only on `n mod 2·10^k`.
* `H1`: `n ≡ 0, 15 (mod 20)`: the last digit of `T` is `0`;
* `H2`: 6 classes modulo `200` where the tens digit of `T` is `0`, `4` or `8`;
* `H3`: 40 classes modulo `2000` where the hundreds digit of `T` is `0`, `4` or `8`;
* `H4`: all other `n` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a307792_R1_H2_R1

/-- Last digit `0`. -/
def H1 : Prop := ∀ (i : Fin 2) (u v w : ℕ), let n := 2^i.val * 3^u * 5^(v+1) * 7^w
    n % 20 = 0 ∨ n % 20 = 15 →
    (Nat.digits 10 (n*(n+1)/2)).prod = n → n = 5

/-- Tens digit `0`, `4` or `8`. -/
def H2 : Prop := ∀ (i : Fin 2) (u v w : ℕ), let n := 2^i.val * 3^u * 5^(v+1) * 7^w
    n % 200 ∈ ([65, 70, 110, 145, 185, 190] : List ℕ) →
    (Nat.digits 10 (n*(n+1)/2)).prod = n → n = 5

/-- Hundreds digit `0`, `4` or `8`. -/
def H3 : Prop := ∀ (i : Fin 2) (u v w : ℕ), let n := 2^i.val * 3^u * 5^(v+1) * 7^w
    n % 2000 ∈ ([30, 45, 90, 125, 225, 350, 450, 485, 525, 565, 705, 730, 770, 805, 810, 830, 845, 885, 890, 965, 1025, 1105, 1130, 1150, 1170, 1230, 1250, 1325, 1425, 1550, 1605, 1610, 1645, 1650, 1685, 1690, 1765, 1905, 1930, 1970] : List ℕ) →
    (Nat.digits 10 (n*(n+1)/2)).prod = n → n = 5

/-- The remaining classes. -/
def H4 : Prop := ∀ (i : Fin 2) (u v w : ℕ), let n := 2^i.val * 3^u * 5^(v+1) * 7^w
    n % 20 ≠ 0 → n % 20 ≠ 15 → n % 200 ∉ ([65, 70, 110, 145, 185, 190] : List ℕ) →
    n % 2000 ∉ ([30, 45, 90, 125, 225, 350, 450, 485, 525, 565, 705, 730, 770, 805, 810, 830, 845, 885, 890, 965, 1025, 1105, 1130, 1150, 1170, 1230, 1250, 1325, 1425, 1550, 1605, 1610, 1645, 1650, 1685, 1690, 1765, 1905, 1930, 1970] : List ℕ) →
    (Nat.digits 10 (n*(n+1)/2)).prod = n → n = 5

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a307792_R1.H2 := by
  intro h1 h2 h3 h4 i u v w
  by_cases c1 : (2^i.val * 3^u * 5^(v+1) * 7^w) % 20 = 0 ∨ (2^i.val * 3^u * 5^(v+1) * 7^w) % 20 = 15
  · exact h1 i u v w c1
  by_cases c2 : (2^i.val * 3^u * 5^(v+1) * 7^w) % 200 ∈ ([65, 70, 110, 145, 185, 190] : List ℕ)
  · exact h2 i u v w c2
  by_cases c3 : (2^i.val * 3^u * 5^(v+1) * 7^w) % 2000 ∈ ([30, 45, 90, 125, 225, 350, 450, 485, 525, 565, 705, 730, 770, 805, 810, 830, 845, 885, 890, 965, 1025, 1105, 1130, 1150, 1170, 1230, 1250, 1325, 1425, 1550, 1605, 1610, 1645, 1650, 1685, 1690, 1765, 1905, 1930, 1970] : List ℕ)
  · exact h3 i u v w c3
  push_neg at c1
  exact h4 i u v w c1.1 c1.2 c2 c3

end OMA.R_oeis_a307792_R1_H2_R1
