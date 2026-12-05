import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3
import Mathlib

/-!
# Fermat Seed Capture and Subbarao–Warren Cross-Divisibility for `Erdos1052.R1.H2.R3.H2`

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H2` via two unconditional multiplicative
divisibility transfer laws across the odd prime support `P = n.primeFactors.erase 2`:

1. `H1` (Fermat seed capture): since `1 + 2^a` is coprime to `2^{a+1}`, `1 + 2^a`
   divides `∏_{p ∈ P} p^{e_p}` and every prime factor of `1 + 2^a` belongs to `P`.
2. `H2` (Subbarao–Warren cross-divisibility): for every `p ∈ P`, coprimality of
   `1 + p^{e_p}` and `p^{e_p}` forces `1 + p^{e_p} ∣ 2^{a+1} ∏_{q ∈ P.erase p} q^{e_q}`.
3. `H3`: boundedness of `|n.primeFactors.erase 2|` under Fermat seed capture and
   cross-divisibility transfer.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3

open Finset
open scoped BigOperators

/-- Fermat factor `1 + 2^a` divides the odd part and embeds its prime support into `P`. -/
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),
    1 ≤ a → (∀ p ∈ P, p.Prime) →
    (1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p →
    1 + 2 ^ a ∣ ∏ p ∈ P, p ^ e p ∧
      ∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ a → q ∈ P

/-- Each unitary factor `1 + p^{e_p}` divides `2^{a+1}` times the remaining odd prime powers. -/
def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),
    (1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p →
    ∀ p ∈ P, 1 + p ^ e p ∣ 2 ^ (a + 1) * ∏ q ∈ P.erase p, q ^ e q

/-- Odd-prime count bound equipped with Fermat seed capture and cross-divisibility transfer. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    1 + 2 ^ padicValNat 2 n ∣ ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ padicValNat 2 n → q ∈ n.primeFactors.erase 2) →
    (∀ p ∈ n.primeFactors.erase 2,
      1 + p ^ n.factorization p ∣
        2 ^ (padicValNat 2 n + 1) * ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ n.factorization q) →
    (n.primeFactors.erase 2).card ≤ K

lemma prime_of_mem_erase_two {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h3
  refine ⟨K, fun n hn ha hrep hbal => ?_⟩
  obtain ⟨hdvd_seed, hmem_seed⟩ := h1 (padicValNat 2 n) (n.primeFactors.erase 2) n.factorization ha
    (fun p hp => prime_of_mem_erase_two hp) hbal
  have hcross := h2 (padicValNat 2 n) (n.primeFactors.erase 2) n.factorization hbal
  exact hK n hn ha hrep hbal hdvd_seed hmem_seed hcross

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3
