import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2

-- Reduction Erdos950.erdos_950.variants.sum_primes.R2.H2.R1 of step Erdos950.erdos_950.variants.sum_primes.R2.H2
-- Credit: @Oceanswave

/-!
# Prime-Rank & Rational-Precision Reduction of Erdős Problem 950 (`R2.H2.R1`)

Reduces `OMA.R_Erdos950_erdos_950_variants_sum_primes_R2.H2` completely out of `x.primesBelow`,
`π' x`, real `ε > 0`, and `Filter.atTop`: via `sum_primes_by_rank` and
`Nat.tendsto_primeCounting'`, it suffices that for every integer `k ≥ 1`, all sufficiently large
prime ranks `M` satisfy `(k : ℝ) * ∑ i ∈ range M, f (Nat.nth Nat.Prime i) ≤ ((k + 1 : ℕ) : ℝ) * M`.
-/

namespace OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1

open Filter Finset Erdos950
open scoped Topology Asymptotics Nat.Prime BigOperators

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    (k : ℝ) * (∑ i ∈ range M, f (Nat.nth Nat.Prime i)) ≤ ((k + 1 : ℕ) : ℝ) * (M : ℝ)) →
  (
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (∑ p ∈ x.primesBelow, f p) ≤ (1+ε)*(π' x)
  )

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    (k : ℝ) * (∑ i ∈ range M, f (Nat.nth Nat.Prime i)) ≤ ((k + 1 : ℕ) : ℝ) * (M : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_sum_primes_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1
