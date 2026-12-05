import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# Bounded-Valuation and Squarefree-Supplier Split (`R2`) for `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H2.R2.H2`

Splits the `6 <= n.factorization 2` shared-exponent bound into three regimes:
1. `H1`: bounded 2-adic window (`6 <= n.factorization 2 <= 19`) with no square-power `q`-supplier
   in `S` (`forall p in S, p + 1 < q ^ 2`), provable via `S.card <= n.factorization 2 + 1 <= 20`
   and `(p + 1).factorization q <= 1`.
2. `H2`: bounded 2-adic window (`6 <= n.factorization 2 <= 19`) with at least one supplier `p in S`
   satisfying `q ^ 2 <= p + 1`.
3. `H3`: asymptotic 2-adic regime (`20 <= n.factorization 2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2_H2_R2

/-- Bounded 2-adic window (`6 <= v_2(n) <= 19`) where every `p in S` satisfies `p + 1 < q ^ 2`. -/
def H1 : Prop :=
  ∃ E1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    6 ≤ n.factorization 2 → n.factorization 2 ≤ 19 → 4 ≤ S.card → ∀ q ∈ R, 2 ≤ n.factorization q →
      1 ≤ ∑ p ∈ S, (p + 1).factorization q →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ∣
        Nat.gcd n (∏ p ∈ S, (p + 1)) →
      (∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1) →
      (∀ p ∈ S, p + 1 < q ^ 2) →
      min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ E1

/-- Bounded 2-adic window (`6 <= v_2(n) <= 19`) with a large supplier `q ^ 2 <= p + 1` in `S`. -/
def H2 : Prop :=
  ∃ E2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    6 ≤ n.factorization 2 → n.factorization 2 ≤ 19 → 4 ≤ S.card → ∀ q ∈ R, 2 ≤ n.factorization q →
      1 ≤ ∑ p ∈ S, (p + 1).factorization q →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ∣
        Nat.gcd n (∏ p ∈ S, (p + 1)) →
      (∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1) →
      (∃ p ∈ S, q ^ 2 ≤ p + 1) →
      min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ E2

/-- Asymptotic 2-adic regime (`20 <= v_2(n)`). -/
def H3 : Prop :=
  ∃ E3 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    20 ≤ n.factorization 2 → 4 ≤ S.card → ∀ q ∈ R, 2 ≤ n.factorization q →
      1 ≤ ∑ p ∈ S, (p + 1).factorization q →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ∣
        Nat.gcd n (∏ p ∈ S, (p + 1)) →
      (∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1) →
      min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ E3

/-- Combines the bounded-window and asymptotic cases into the parent exponent bound. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2.H2 := by
  rintro ⟨E1, hE1⟩ ⟨E2, hE2⟩ ⟨E3, hE3⟩
  refine ⟨max E1 (max E2 E3), fun n hn => ?_⟩
  dsimp only
  intro h6 hS4 q hqR hqfac hsum_pos hdvd_gcd hex
  by_cases h19 : n.factorization 2 ≤ 19
  · by_cases hlt : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p + 1 < q ^ 2
    · exact (hE1 n hn h6 h19 hS4 q hqR hqfac hsum_pos hdvd_gcd hex hlt).trans (le_max_left E1 _)
    · have hex2 : ∃ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), q ^ 2 ≤ p + 1 := by
        by_contra hno
        apply hlt
        intro p hp
        by_contra hge
        exact hno ⟨p, hp, Nat.le_of_not_lt hge⟩
      exact (hE2 n hn h6 h19 hS4 q hqR hqfac hsum_pos hdvd_gcd hex hex2).trans
        ((le_max_left E2 E3).trans (le_max_right E1 _))
  · have h20 : 20 ≤ n.factorization 2 := by omega
    exact (hE3 n hn h20 hS4 q hqR hqfac hsum_pos hdvd_gcd hex).trans
      ((le_max_right E2 E3).trans (le_max_right E1 _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2_H2_R2
