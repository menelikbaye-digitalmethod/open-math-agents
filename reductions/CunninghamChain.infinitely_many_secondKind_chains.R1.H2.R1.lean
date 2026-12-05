import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1

-- Reduction CunninghamChain.infinitely_many_secondKind_chains.R1.H2.R1 of step CunninghamChain.infinitely_many_secondKind_chains.R1.H2
-- Credit: @Oceanswave

/-!
# Closed-Form Mod-6 Admissible Normalization for Second-Kind Cunningham Chains (`CunninghamChain`)

Every prime `p > 3` starting a second-kind Cunningham chain (`q ↦ 2 * q - 1`) of length `k ≥ 2`
must be odd and satisfy `p ≡ 1 (mod 3)` (else `3 ∣ 2 * p - 1`), so `p = 6 * m + 1`. Along this
residue class the truncated-subtraction recurrence `secondKindTerm (6 * m + 1) i` collapses to the
exact closed form `6 * 2 ^ i * m + 1`, and `Set.Infinite` unpacks into unbounded `m ≥ B`.
-/

namespace OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1

def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    (∀ i < k, (6 * 2 ^ i * m + 1).Prime) ∧ ¬ (6 * 2 ^ k * m + 1).Prime) →
  (∀ k : ℕ, 2 ≤ k → Set.Infinite {p : ℕ | CunninghamChain.IsSecondKindChainOfLength p k})

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    (∀ i < k, (6 * 2 ^ i * m + 1).Prime) ∧ ¬ (6 * 2 ^ k * m + 1).Prime

theorem main : H1 → H2 → OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1
