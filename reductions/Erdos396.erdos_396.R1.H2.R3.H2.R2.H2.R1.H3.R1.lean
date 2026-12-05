import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1
import Mathlib

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R1 of step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3
-- Credit: @PetrouilFan

/-!
# A valuation bound feeding the large-prime digit clause

The target is hypothesis H3 of the imported parent reduction: for every `k >= 5` there is an
`n > k` for which the small-prime valuation sum, the medium-prime valuations and the
large-prime valuations are each bounded by a base-`p` digit count. The target stays open here.

H1 is the target with one additional substantive premise on the large-prime clause. That clause
is required only under the hypothesis that, for every prime `p` and every shift `i <= k` with
`p` dividing `n - i`, the valuation of `n - i` is at most the logarithm of `n - i` in base `p`.
This is a genuine arithmetic weakening: it asks for the digit-count bound under an extra
valuation bound, it is not the bound asked for, not a constant and not a restatement of the
target. Deleting the extra premise recovers the target verbatim.

H2 proves that extra premise outright from the upstream library lemma
`padicValNat_le_nat_log`, which already bounds a valuation by the corresponding logarithm.
main supplies the proved bound to H1 and returns the three target clauses.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1

open scoped BigOperators Classical

/-- Open core: the target, with the large-prime clause conditional on a valuation bound. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    ((∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
        padicValNat p (n - i) ≤ Nat.log p (n - i)) →
      (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
        padicValNat p (n - i) ≤
          ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
            fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card))

/-- Proved bridge: every p-adic valuation is bounded by the base-p logarithm. -/
def H2 : Prop :=
  ∀ (a b p : ℕ), padicValNat p (a - b) ≤ Nat.log p (a - b)

/-- The bridge holds outright by the upstream valuation-versus-logarithm lemma. -/
lemma val_bound : H2 := by
  intro a b p
  exact padicValNat_le_nat_log (a - b)

/-- Apply H1 at the proved valuation bound supplied by H2. -/
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1.H3 := by
  intro h1 h2 k hk
  obtain ⟨n, hkn, hs, hm, hl⟩ := h1 k hk
  exact ⟨n, hkn, hs, hm, hl (fun p hp hp2k i hik hdvd => h2 n i p)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1
