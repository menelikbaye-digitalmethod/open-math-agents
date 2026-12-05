import OMAReductions.R_Grimm_grimm_conjecture_weak_R1

-- Reduction Grimm.grimm_conjecture_weak.R1.H2.R1 of step Grimm.grimm_conjecture_weak.R1.H2
-- Credit: @Oceanswave

/-!
# Maximal Consecutive-Prime-Gap Reduction of Weak Grimm's Gap Bound (`Grimm`)

Eliminates the two-variable composite-run quantification `(n, k)`, `Fin k`, and `Nat.Composite`
from `OMA.R_Grimm_grimm_conjecture_weak_R1.H2`: brackets any run of `k ≥ 8` consecutive composite
integers `[n, n + k)` between consecutive primes `p_j < n < n + k ≤ p_{j + 1}` with
`j = Nat.count Nat.Prime n - 1`, reducing the bound equivalently to the single-variable consecutive
prime-gap inequality `(p_{j + 1} - p_j - 1) ^ 2 ≤ (Nat.log 2 (p_j + 1)) ^ 5` whenever
`9 ≤ p_{j + 1} - p_j`.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1

def H1 : Prop :=
  (∀ j : ℕ, 9 ≤ Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j →
    (Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1) ^ 2 ≤
      (Nat.log 2 (Nat.nth Nat.Prime j + 1)) ^ 5) →
  (∀ n k : ℕ, 8 ≤ k → (∀ i : Fin k, (n + i).Composite) →
    k ^ 2 ≤ (Nat.log 2 n) ^ 5)

def H2 : Prop :=
  ∀ j : ℕ, 9 ≤ Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j →
    (Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1) ^ 2 ≤
      (Nat.log 2 (Nat.nth Nat.Prime j + 1)) ^ 5

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1
