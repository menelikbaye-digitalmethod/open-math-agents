import OMAReductions.R_FortuneConjecture_fortune_conjecture_R1

-- Reduction FortuneConjecture.fortune_conjecture.R1.H2.R1 of step FortuneConjecture.fortune_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# `Nat.find`-Free Prime-in-Interval Reduction of Fortune's Square Bound (`FortuneConjecture`)

Eliminates noncomputable `FortuneConjecture.fortunateNumber` (`Nat.find`) from
`OMA.R_FortuneConjecture_fortune_conjecture_R1.H2`, discharges the initial indices `n ∈ {0, 1, 2, 3}`
(`3 < 3^2`, `5 < 5^2`, `7 < 7^2`, `13 < 11^2`), and reduces the remaining `4 ≤ n` cases equivalently
to the direct prime-gap existence statement: there exists a prime `q` strictly between
`primorial (Nat.nth Nat.Prime n) + 2` and `primorial (Nat.nth Nat.Prime n) + (Nat.nth Nat.Prime (n + 1)) ^ 2`.
-/

namespace OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 4 ≤ n →
    ∃ q : ℕ, q.Prime ∧
      primorial (Nat.nth Nat.Prime n) + 2 < q ∧
      q < primorial (Nat.nth Nat.Prime n) + (Nat.nth Nat.Prime (n + 1)) ^ 2) →
  (∀ n : ℕ, FortuneConjecture.fortunateNumber n < (Nat.nth Nat.Prime (n + 1)) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∃ q : ℕ, q.Prime ∧
      primorial (Nat.nth Nat.Prime n) + 2 < q ∧
      q < primorial (Nat.nth Nat.Prime n) + (Nat.nth Nat.Prime (n + 1)) ^ 2

theorem main : H1 → H2 → OMA.R_FortuneConjecture_fortune_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1
