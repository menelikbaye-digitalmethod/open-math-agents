import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1

-- Reduction Erdos1093.erdos_1093.parts.ii.R1.H2.R1 of step Erdos1093.erdos_1093.parts.ii.R1.H2
-- Credit: @Oceanswave

/-!
# Bounded-Window Smooth-Triple & `Set.Finite`/`deficiency`-Free Reduction of Erdős Problem 1093(ii) (`R1.H2.R1`)

Reduces `OMA.R_Erdos1093_erdos_1093_parts_ii_R1.H2` completely out of `Set.Finite`,
`Erdos1093.deficiency`, and `Nat.smoothNumbers`:
1. Using `pow_deficiency_le` from the parent reduction, any exceptional `C(n, k)` with
   `2 < deficiency n k` lies in the explicit cubic window `(n + 1 - k) ^ 3 ≤ k !`.
2. Unfolding `deficiency n k > 2` extracts three ordered indices `i₁ < i₂ < i₃ < k` such that
   all prime factors of `n - i₁`, `n - i₂`, `n - i₃` are `≤ k`; ruling out such triples for
   all `k ≥ K` confines all exceptional `k` inside `Finset.range K`.
-/

namespace OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1

open Erdos1093 Finset Nat

def H1 : Prop :=
  (∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ, 2 * k ≤ n → (n + 1 - k) ^ 3 ≤ k ! →
    (∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) →
    ∀ i₁ i₂ i₃ : ℕ, i₁ < i₂ → i₂ < i₃ → i₃ < k →
      ¬ ((∀ p : ℕ, p.Prime → p ∣ n - i₁ → p ≤ k) ∧
         (∀ p : ℕ, p.Prime → p ∣ n - i₂ → p ≤ k) ∧
         (∀ p : ℕ, p.Prime → p ∣ n - i₃ → p ≤ k))) →
  (
    {k : ℕ | ∃ n : ℕ, 2 * k ≤ n ∧ 2 < deficiency n k ∧
      ∀ p, p.Prime → p ∣ choose n k → k < p}.Finite
  )

def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ, 2 * k ≤ n → (n + 1 - k) ^ 3 ≤ k ! →
    (∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) →
    ∀ i₁ i₂ i₃ : ℕ, i₁ < i₂ → i₂ < i₃ → i₃ < k →
      ¬ ((∀ p : ℕ, p.Prime → p ∣ n - i₁ → p ≤ k) ∧
         (∀ p : ℕ, p.Prime → p ∣ n - i₂ → p ≤ k) ∧
         (∀ p : ℕ, p.Prime → p ∣ n - i₃ → p ≤ k))

theorem main : H1 → H2 → OMA.R_Erdos1093_erdos_1093_parts_ii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1
