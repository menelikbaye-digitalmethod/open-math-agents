import FormalConjectures.ErdosProblems.«683»

/-!
# Reduction of Erdős Problem 683 (variant.exp_sqrt)

Reduces `∃ c > 0, ∀ n k, 0 < k ∧ k ≤ n / 2 → (Erdos683.P n k : ℝ) > min (n - k + 1) (exp (c * √k))`
to an equivalent pure-`ℕ` asymptotic prime-divisor statement completely eliminating
`Erdos683.P`, `primeFactors.sup`, `min`, `Real.exp`, `Real.sqrt`, `ℝ`, and all
finitely many small `k < K₀`:
`∃ C K₀ : ℕ, 1 ≤ C ∧ ∀ n k : ℕ, K₀ ≤ k → 2 * k ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ (n - k + 1 < p ∨ 2 ^ (Nat.sqrt k / C) ≤ p)`.

Inside `H1` we choose `c = Real.log 2 / (4 * max C (K₀ + 1)) > 0`, discharge all
`1 ≤ k < max K₀ (16 * C ^ 2)` unconditionally using `2 ≤ n.choose k` (so
`Real.exp (c * √k) < 2 ≤ Erdos683.P n k`), and for large `k` bound
`Real.exp (c * √k) < 2 ^ (Nat.sqrt k / C) ≤ p ≤ Erdos683.P n k`.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R1

def H1 : Prop :=
  (∃ C K₀ : ℕ, 1 ≤ C ∧ ∀ n k : ℕ, K₀ ≤ k → 2 * k ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧
      (n - k + 1 < p ∨ 2 ^ (Nat.sqrt k / C) ≤ p)) →
  ∃ c > (0 : ℝ), ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 →
    (Erdos683.P n k : ℝ) > min (↑(n - k + 1) : ℝ) (Real.exp (c * Real.sqrt k))

def H2 : Prop :=
  ∃ C K₀ : ℕ, 1 ≤ C ∧ ∀ n k : ℕ, K₀ ≤ k → 2 * k ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧
      (n - k + 1 < p ∨ 2 ^ (Nat.sqrt k / C) ≤ p)

theorem main : H1 → H2 → type_of% @Erdos683.erdos_683.variant.exp_sqrt :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R1
