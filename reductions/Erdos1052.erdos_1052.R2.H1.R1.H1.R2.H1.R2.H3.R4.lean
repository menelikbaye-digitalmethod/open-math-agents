import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2
import Mathlib

/-!
# Fermat-divisor Euler order rigidity, `¬ 3 ∣ F`, and mod-3 valuation bound

Reduction of `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H3` (bounding `Nat.gcd c (2 ^ (2 ^ a.factorization 2) + 1)`).

- `H1`: establishes `5 ≤ a`, `F ∣ n / 2 ^ a`, and `(n.primeFactors.erase 2).card ≤ a + 1`.
- `H2`: proves Euler's congruence `2 ^ (s + 1) ∣ p - 1` and `p ∈ n.primeFactors.erase 2` for every
  prime `p ∣ F`.
- `H3`: proves `¬ 3 ∣ 2 ^ (2 ^ s) + 1` (for `1 ≤ s`) together with the exact mod-3 cardinality bound
  `(n.primeFactors.filter (p%3=2 ∧ Odd e)).card ≤ n.factorization 3`.
- `H4`: reduces the target to the structurally enriched regime with all derived invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let a := n.factorization 2
    5 ≤ a ∧ 2 ^ (2 ^ a.factorization 2) + 1 ∣ n / 2 ^ a ∧ (n.primeFactors.erase 2).card ≤ a + 1

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.factorization 2 →
    let a := n.factorization 2
    let s := a.factorization 2
    ∀ p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ s) + 1 →
      2 ^ (s + 1) ∣ p - 1 ∧ p ∈ n.primeFactors.erase 2

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ (n.factorization 2).factorization 2 →
    ¬ 3 ∣ 2 ^ (2 ^ (n.factorization 2).factorization 2) + 1 ∧
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 ≤ a.factorization 2 → a + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 → (2 ^ (2 ^ a.factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2 → 5 ≤ 2 ^ (2 ^ a.factorization 2) + 1 →
    5 ≤ a → 2 ^ (2 ^ a.factorization 2) + 1 ∣ n / 2 ^ a →
    (n.primeFactors.erase 2).card ≤ a + 1 →
    ¬ 3 ∣ 2 ^ (2 ^ a.factorization 2) + 1 →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ a.factorization 2) + 1 →
      2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ p ∈ n.primeFactors.erase 2) →
    Nat.gcd c (2 ^ (2 ^ a.factorization 2) + 1) ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, ?_⟩
  intro n hn
  dsimp only
  intro hS hR ha4 hs1 hv2 hFpf h5F
  obtain ⟨ha5, hFdvd, hcard⟩ := h1 n hn hS
  have heul := h2 n hn ha5
  obtain ⟨hn3F, hmod3⟩ := h3 n hn hs1
  exact hA n hn hS hR ha4 hs1 hv2 hFpf h5F ha5 hFdvd hcard hn3F hmod3 heul

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4
