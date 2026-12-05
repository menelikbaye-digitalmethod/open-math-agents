import OMAReductions.R_Catalan_pillais_conjecture_R1_H2_R1

-- Reduction Catalan.pillais_conjecture.R1.H2.R1.H1.R1 of step Catalan.pillais_conjecture.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Subtraction-Free Coprime-Exponent Classification for Pillai's Conjecture (`Catalan`)

Eliminates the truncated natural-number subtraction `x ^ n - y ^ m = c` (valid since `0 < c`
forces `y ^ m < x ^ n`) in favor of `x ^ n = y ^ m + c`, simplifies the height bound
`x ^ n + y ^ m ≤ B` to `y ^ m ≤ B` (via `x ^ n + y ^ m = 2 * y ^ m + c`), and discharges the
impossible coprime exponent pairs `(m, n) = (4, 4)` and `m = n`, splitting cleanly into the three
odd-prime / quartic exponent regimes.
-/

namespace OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1

def H1 : Prop :=
  (∀ c : ℕ, 0 < c → ∃ B : ℕ, ∀ x y m n : ℕ,
    2 ≤ x → 2 ≤ y →
    ((m = 4 ∧ n.Prime ∧ Odd n) ∨ (n = 4 ∧ m.Prime ∧ Odd m) ∨
      (m.Prime ∧ n.Prime ∧ Odd m ∧ Odd n ∧ m ≠ n)) →
    ¬ x ^ n ∣ y ^ m → ¬ y ^ m ∣ x ^ n → x ^ n = y ^ m + c → y ^ m ≤ B) →
  (∀ c : ℕ, 0 < c → ∃ B : ℕ, ∀ x y m n : ℕ,
    1 < x → 1 < y → 2 < m → 2 < n → (m.Prime ∨ m = 4) → (n.Prime ∨ n = 4) →
    m.Coprime n → ¬ x^n ∣ y^m → ¬ y^m ∣ x^n → x^n - y^m = c → x^n+y^m ≤ B)

def H2 : Prop :=
  ∀ c : ℕ, 0 < c → ∃ B : ℕ, ∀ x y m n : ℕ,
    2 ≤ x → 2 ≤ y →
    ((m = 4 ∧ n.Prime ∧ Odd n) ∨ (n = 4 ∧ m.Prime ∧ Odd m) ∨
      (m.Prime ∧ n.Prime ∧ Odd m ∧ Odd n ∧ m ≠ n)) →
    ¬ x ^ n ∣ y ^ m → ¬ y ^ m ∣ x ^ n → x ^ n = y ^ m + c → y ^ m ≤ B

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1
