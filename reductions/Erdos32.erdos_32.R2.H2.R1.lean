import OMAReductions.R_Erdos32_erdos_32_R2

namespace OMA.R_Erdos32_erdos_32_R2_H2_R1

open scoped Classical

open Filter Asymptotics

/--
Reduces the Sparse Dyadic Covering Shells step `OMA.R_Erdos32_erdos_32_R2.H2` (`d=69`) by
eliminating `Filter.atTop`, `Asymptotics.IsLittleO`, `ℝ`, `Finset.Ico`, and the prime case `n = p`
into a purely natural-number formulation: dyadic shells `B k ⊆ [2^k, 2^(k+1))` covering every
sufficiently large non-prime `n ∈ [2^k, 2^(k+1))` as `p + a` (`p` prime, `a ∈ B j`, `j ≤ k`)
with `∀ M ≥ 1, ∃ K, ∀ k ≥ K, M * ∑_{j ≤ k} |B j| ≤ k ^ 2`.
-/
def H1 : Prop :=
  (∃ B : ℕ → Finset ℕ,
    (∀ k : ℕ, ∀ a ∈ B k, 2 ^ k ≤ a ∧ a < 2 ^ (k + 1)) ∧
    (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ n : ℕ, 2 ^ k ≤ n → n < 2 ^ (k + 1) → ¬ n.Prime →
      ∃ p : ℕ, p.Prime ∧ ∃ j ≤ k, ∃ a ∈ B j, n = p + a) ∧
    (∀ M : ℕ, 1 ≤ M → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      M * (∑ j ∈ Finset.range (k + 1), (B j).card) ≤ k ^ 2)) →
  (
    ∃ B : ℕ → Finset ℕ,
      (∀ k : ℕ, B k ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1))) ∧
      (∀ᶠ k : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        ∃ p : ℕ, p.Prime ∧ (n = p ∨ ∃ j ≤ k, ∃ a ∈ B j, n = p + a)) ∧
      (fun k : ℕ => ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ)) =o[atTop]
        (fun k : ℕ => (k : ℝ) ^ 2)
  )

def H2 : Prop :=
  ∃ B : ℕ → Finset ℕ,
    (∀ k : ℕ, ∀ a ∈ B k, 2 ^ k ≤ a ∧ a < 2 ^ (k + 1)) ∧
    (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ n : ℕ, 2 ^ k ≤ n → n < 2 ^ (k + 1) → ¬ n.Prime →
      ∃ p : ℕ, p.Prime ∧ ∃ j ≤ k, ∃ a ∈ B j, n = p + a) ∧
    (∀ M : ℕ, 1 ≤ M → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      M * (∑ j ∈ Finset.range (k + 1), (B j).card) ≤ k ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos32_erdos_32_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos32_erdos_32_R2_H2_R1
