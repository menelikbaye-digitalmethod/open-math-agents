import OMAReductions.R_Erdos940_erdos_940_variants_large_integers_R1

-- Reduction Erdos940.erdos_940.variants.large_integers.R1.H3.R1 of step Erdos940.erdos_940.variants.large_integers.R1.H3
-- Credit: @Oceanswave

/-!
# `Multiset`-Free Fixed-Tuple Cofinality Reduction of Erdős Problem 940 (`R1.H3.R1`)

Reduces `OMA.R_Erdos940_erdos_940_variants_large_integers_R1.H3` completely out of
`¬ ∀ᶠ n in atTop`, `Multiset ℕ`, and `S.card ≤ r`: since `0` is `r`-full (`Nat.Full.zero_right`),
any multiset of at most `r` `r`-full summands pads to an `r`-tuple `v : Fin r → ℕ` of `r`-full
numbers with the same sum; hence cofinally many `n` avoiding all `r`-tuple sums of `r`-full
numbers refute eventual representability.
-/

namespace OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1

open Filter

def H1 : Prop :=
  (∀ r : ℕ, 5 ≤ r → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ v : Fin r → ℕ, (∀ i, r.Full (v i)) → ∑ i, v i ≠ n) →
  (
    ∀ r ≥ 5, ¬ ∀ᶠ n : ℕ in atTop, ∃ S : Multiset ℕ, S.card ≤ r ∧
      (∀ x ∈ S, r.Full x) ∧ n = S.sum
  )

def H2 : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ v : Fin r → ℕ, (∀ i, r.Full (v i)) → ∑ i, v i ≠ n

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_variants_large_integers_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1
